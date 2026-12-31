"""General-purpose solvers on pairwise software testing.

    python3 -m baselines.testing INSTANCE TESTS cpsat SECONDS [WORKERS]
    python3 -m baselines.testing INSTANCE TESTS gurobi SECONDS
    python3 -m baselines.testing INSTANCE TESTS toulbar2 SECONDS

INSTANCE is the path without extension of files written by instances/software.py.

cpsat     strengthened model: in every test each pair of parameters takes exactly one allowed value pair, TESTS tests
          cover at most TESTS pairs of each pair of parameters, and tests, interchangeable parameters, and the values
          of unconstrained parameters are ordered.
gurobi    linear version of the same model. Of the order constraints it keeps those that are linear in the cells.
toulbar2  column model: one variable per parameter, whose value is the vector of its settings in all tests.
"""
import itertools
import sys
import time

from instances import mpc


def report(solver, best, bound, status, start):
    return f"{solver}: best {best} bound {bound} status {status} seconds {time.time() - start:.1f}"


def cpsat(instance, tests, seconds, workers=4):
    from ortools.sat.python import cp_model

    domains, rewards, witnesses = mpc.read(instance + ".txt")
    clauses = mpc.read_clauses(instance + ".clauses")
    parameters = len(domains) // tests
    m = cp_model.CpModel()

    # Cells as integers and as one Boolean per symbol, and the clauses of the model.
    value = [m.NewIntVar(0, size - 1, "") for size in domains]
    x = {(c, s): m.NewBoolVar("") for c, size in enumerate(domains) for s in range(size)}
    for c, size in enumerate(domains):
        m.AddExactlyOne([x[c, s] for s in range(size)])
        m.Add(value[c] == sum(s * x[c, s] for s in range(size)))
    for clause in clauses:
        m.AddBoolOr([x[c, s] if sign else x[c, s].Not() for c, s, sign in clause])

    # Lexicographic order: the assignment is not larger than its image under any listed symmetry.
    with open(instance + ".ord") as f:
        order = list(map(int, f.read().split(",")))
    with open(instance + ".sym") as f:
        symmetries = [list(map(int, line.split())) for line in f]
    for image in symmetries:
        equal = m.NewConstant(1)  # all earlier cells agree with their images
        for c in order:
            if image[c] == c:
                continue
            m.Add(value[c] <= value[image[c]]).OnlyEnforceIf(equal)
            still_equal = m.NewBoolVar("")
            m.Add(value[c] <= value[image[c]] - 1).OnlyEnforceIf([equal, still_equal.Not()])
            m.AddImplication(still_equal, equal)
            m.Add(value[c] == value[image[c]]).OnlyEnforceIf(still_equal)
            equal = still_equal

    # Coverage. A witness is a value pair in one test.
    paid, by_parameters, by_cells = [], {}, {}
    for family in witnesses:
        occurrences = []
        y = m.NewBoolVar("")
        for w in family:
            z = m.NewBoolVar("")
            for literal in w:
                m.AddImplication(z, x[literal])
                by_cells.setdefault(tuple(c for c, _ in w), {}).setdefault(literal, []).append(z)
            m.AddBoolOr([z] + [x[literal].Not() for literal in w])
            m.AddImplication(z, y)
            occurrences.append(z)
        m.AddBoolOr(occurrences + [y.Not()])
        paid.append(y)
        by_parameters.setdefault(tuple(c % parameters for c, _ in family[0]), []).append(y)
    for cells, using in by_cells.items():
        for c in cells:
            for s in range(domains[c]):
                m.Add(sum(using.get((c, s), [])) == x[c, s])
    for ys in by_parameters.values():
        if len(ys) > tests:
            m.Add(sum(ys) <= tests)

    # The values of an unconstrained parameter appear in the order of their first use.
    constrained = {c % parameters for clause in clauses for c, _, _ in clause}
    for p in set(range(parameters)) - constrained:
        for i in range(tests):
            for s in range(1, domains[p]):
                m.AddBoolOr([x[i * parameters + p, s].Not()] + [x[j * parameters + p, s - 1] for j in range(i)])

    m.Maximize(sum(r * y for r, y in zip(rewards, paid)))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = seconds
    solver.parameters.num_workers = workers
    start = time.time()
    status = solver.Solve(m)
    return report("CP-SAT", round(solver.ObjectiveValue()), round(solver.BestObjectiveBound()), solver.StatusName(status), start)


def gurobi(instance, tests, seconds):
    import gurobipy as gp

    domains, rewards, witnesses = mpc.read(instance + ".txt")
    clauses = mpc.read_clauses(instance + ".clauses")
    k = len(domains) // tests
    m = gp.Model()
    m.Params.LogToConsole = 0
    m.Params.TimeLimit = seconds
    m.Params.Threads = 4

    x = {(c, s): m.addVar(vtype=gp.GRB.BINARY) for c, size in enumerate(domains) for s in range(size)}
    for c, size in enumerate(domains):
        m.addConstr(gp.quicksum(x[c, s] for s in range(size)) == 1)
    for clause in clauses:
        m.addConstr(gp.quicksum(x[c, s] if sign else 1 - x[c, s] for c, s, sign in clause) >= 1)

    # Coverage. In every test each pair of parameters takes exactly one allowed value pair.
    by_parameters, by_cells = {}, {}
    for reward, family in zip(rewards, witnesses):
        y = m.addVar(ub=1, obj=reward)
        occurrences = []
        for w in family:
            z = m.addVar(ub=1)
            occurrences.append(z)
            for literal in w:
                by_cells.setdefault(tuple(c for c, _ in w), {}).setdefault(literal, []).append(z)
        m.addConstr(y <= gp.quicksum(occurrences))
        by_parameters.setdefault(tuple(c % k for c, _ in family[0]), []).append(y)
    for cells, using in by_cells.items():
        for c in cells:
            for s in range(domains[c]):
                m.addConstr(gp.quicksum(using.get((c, s), [])) == x[c, s])
    for ys in by_parameters.values():
        if len(ys) > tests:
            m.addConstr(gp.quicksum(ys) <= tests)

    # Order of the tests by the first parameter and of the values of unconstrained parameters by their first use.
    value = lambda c: gp.quicksum(s * x[c, s] for s in range(domains[c]))
    constrained = {c % k for clause in clauses for c, _, _ in clause}
    for i in range(tests - 1):
        m.addConstr(value(i * k) <= value((i + 1) * k))
    for p in set(range(k)) - constrained:
        for i in range(tests):
            for s in range(1, domains[p]):
                m.addConstr(x[i * k + p, s] <= gp.quicksum(x[j * k + p, s - 1] for j in range(i)))

    m.ModelSense = gp.GRB.MAXIMIZE
    start = time.time()
    m.optimize()
    status = {gp.GRB.OPTIMAL: "OPTIMAL", gp.GRB.TIME_LIMIT: "TIME LIMIT"}.get(m.Status, f"STATUS {m.Status}")
    return report("Gurobi", round(m.ObjVal) if m.SolCount else None, round(m.ObjBound, 2), status, start)


def toulbar2(instance, tests, seconds):
    import numpy as np
    import pytoulbar2

    domains, _, witnesses = mpc.read(instance + ".txt")
    k = len(domains) // tests
    domains = domains[:k]
    allowed = {}
    for family in witnesses:
        (p, a), (q, b) = family[0]
        allowed.setdefault((p, q), set()).add((a, b))
    clauses = {tuple(sorted(c)) for c in mpc.read_clauses(instance + ".clauses") if all(cell < k for cell, _, _ in c)}

    # All vectors of settings. The widest parameter is sorted, which orders the tests.
    columns = [np.array(list(itertools.product(range(size), repeat=tests))) for size in domains]
    widest = max(range(k), key=lambda p: domains[p])
    columns[widest] = np.array([c for c in columns[widest] if all(c[:-1] <= c[1:])])

    # Cost of two columns: allowed pairs that they miss, out of min(tests, allowed pairs).
    total, cost = 0, {}
    for p, q in itertools.combinations(range(k), 2):
        pairs = allowed.get((p, q), set())
        reachable = min(tests, len(pairs))
        total += reachable
        is_allowed = np.zeros(domains[p] * domains[q], dtype=bool)
        for a, b in pairs:
            is_allowed[a * domains[q] + b] = True
        code = [columns[p][:, i][:, None] * domains[q] + columns[q][:, i][None, :] for i in range(tests)]
        covered = np.zeros((len(columns[p]), len(columns[q])), dtype=np.int32)
        for i in range(tests):
            new = is_allowed[code[i]].copy()
            for j in range(i):
                new &= code[i] != code[j]
            covered += new
        cost[p, q] = reachable - covered
    top = total + 1

    # Clauses on two parameters go into the cost tables. The others use additional cell variables.
    others = []
    for clause in clauses:
        scope = sorted({p for p, _, _ in clause})
        if len(scope) != 2:
            others.append((scope, clause))
            continue
        p, q = scope
        for i in range(tests):
            satisfied = np.zeros_like(cost[p, q], dtype=bool)
            for r, s, sign in clause:
                holds = (columns[r][:, i] == s) == bool(sign)
                satisfied |= holds[:, None] if r == p else holds[None, :]
            cost[p, q] = np.where(satisfied, cost[p, q], 10**6)

    m = pytoulbar2.CFN(top)
    column = [m.AddVariable(f"c{p}", range(len(columns[p]))) for p in range(k)]
    for (p, q), table in cost.items():
        m.AddFunction([column[p], column[q]], np.minimum(table, top).ravel().tolist())
    x = {}
    for p in sorted({p for scope, _ in others for p in scope}):
        for i in range(tests):
            x[p, i] = m.AddVariable(f"x{p}_{i}", range(domains[p]))
            m.AddFunction([column[p], x[p, i]], [0 if c[i] == s else top for c in columns[p] for s in range(domains[p])])
    for scope, clause in others:
        table = [
            0 if any((dict(zip(scope, values))[p] == s) == bool(sign) for p, s, sign in clause) else top
            for values in itertools.product(*(range(domains[p]) for p in scope))
        ]
        for i in range(tests):
            m.AddFunction([x[p, i] for p in scope], table)

    start = time.time()
    result = m.Solve(showSolutions=0, timeLimit=int(seconds))
    best = total - result[1] if result else None
    bound = total - m.GetDDualBound()
    return report("toulbar2", best, bound, "OPTIMAL" if best is not None and best >= bound else "TIME LIMIT", start)


if __name__ == "__main__":
    if len(sys.argv) < 5 or sys.argv[3] not in ("cpsat", "gurobi", "toulbar2"):
        sys.exit(__doc__)
    _, path, count, name, limit, *rest = sys.argv
    solver = {"cpsat": cpsat, "gurobi": gurobi, "toulbar2": toulbar2}[name]
    print(solver(path, int(count), float(limit), *map(int, rest)))
