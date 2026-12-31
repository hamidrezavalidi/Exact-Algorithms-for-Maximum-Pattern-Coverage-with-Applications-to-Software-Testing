"""General-purpose solvers on a maximum pattern coverage instance.

    python3 -m baselines.general INSTANCE SOLVER SECONDS [--strong]

SOLVER is gurobi-lp (LP relaxation), gurobi, cpsat, or toulbar2. The basic model has one variable per witness. The option
--strong selects the strengthened model: witnesses with the same literals share a variable, and witnesses on the same
cells exclude each other. It is available for Gurobi and CP-SAT, which use four threads. toulbar2 uses one thread.
"""
import argparse
import time
from array import array

import numpy as np
from scipy import sparse

from instances import mpc


def report(solver, best, bound, status, start):
    return f"{solver}: best {best} bound {bound} status {status} seconds {time.time() - start:.1f}"


def distinct_witnesses(witnesses):
    """Literal set -> patterns that own it, and cells -> literal sets on these cells."""
    owners, supports = {}, {}
    for p, family in enumerate(witnesses):
        for w in family:
            owners.setdefault(tuple(sorted(w)), set()).add(p)
    for w in owners:
        supports.setdefault(tuple(c for c, _ in w), []).append(w)
    return owners, supports


def linear_model(domains, rewards, witnesses, strong):
    """Objective c, number of cell variables, and rows A x = 1 and B x <= 0. All variables lie between 0 and 1."""
    first = [0]
    for size in domains:
        first.append(first[-1] + size)
    x = lambda literal: first[literal[0]] + literal[1]
    variables, below, occurrences = first[-1], [], [[] for _ in rewards]

    if strong:
        owners, supports = distinct_witnesses(witnesses)
        z = {}
        for w in owners:
            if len(w) == 1:
                z[w] = x(w[0])
            else:
                z[w], variables = variables, variables + 1
        for cells, family in supports.items():
            if len(cells) > 1:
                using = {}
                for w in family:
                    for literal in w:
                        using.setdefault(x(literal), []).append(z[w])
                below += [(columns, [j]) for j, columns in using.items()]
        for w, patterns in owners.items():
            for p in patterns:
                occurrences[p].append(z[w])
    else:
        for p, family in enumerate(witnesses):
            for w in family:
                below += [([variables], [x(literal)]) for literal in w]
                occurrences[p].append(variables)
                variables += 1
    below += [([variables + p], occurrences[p]) for p in range(len(rewards))]

    def matrix(rows):
        row, column, entry = array("i"), array("i"), array("b")
        for i, (left, right) in enumerate(rows):
            for columns, sign in ((left, 1), (right, -1)):
                row.extend([i] * len(columns))
                column.extend(columns)
                entry.extend([sign] * len(columns))
        shape = (len(rows), variables + len(rewards))
        return sparse.csr_matrix((np.array(entry, dtype=float), (np.array(row), np.array(column))), shape=shape)

    one_symbol = matrix([(range(first[c], first[c + 1]), []) for c in range(len(domains))])
    return np.array([0] * variables + list(rewards), dtype=float), first[-1], one_symbol, matrix(below)


def gurobi(domains, rewards, witnesses, seconds, strong, relax):
    import gurobipy as gp

    objective, cells, one_symbol, below = linear_model(domains, rewards, witnesses, strong)
    m = gp.Model()
    m.Params.LogToConsole = 0
    m.Params.TimeLimit = seconds
    m.Params.Threads = 4
    x = m.addMVar(len(objective), ub=1, obj=objective)
    m.addConstr(one_symbol @ x == 1)
    m.addConstr(below @ x <= 0)
    m.ModelSense = gp.GRB.MAXIMIZE
    if relax:  # barrier method without crossover, since only the value is needed
        m.Params.Method = 2
        m.Params.Crossover = 0
    else:
        x[:cells].VType = gp.GRB.BINARY
    start = time.time()
    m.optimize()
    if relax and m.Status == gp.GRB.SUBOPTIMAL:  # the barrier method stopped early, continue to an optimal vertex
        m.Params.Crossover = -1
        m.optimize()
    status = {gp.GRB.OPTIMAL: "OPTIMAL", gp.GRB.TIME_LIMIT: "TIME LIMIT"}.get(m.Status, f"STATUS {m.Status}")
    if relax:
        value = round(m.ObjVal, 2) if m.Status == gp.GRB.OPTIMAL else None
        return report("Gurobi LP", value, value, status, start)
    else:
        return report("Gurobi", round(m.ObjVal) if m.SolCount else None, round(m.ObjBound, 2), status, start)


def cpsat(domains, rewards, witnesses, seconds, strong):
    from ortools.sat.python import cp_model

    m = cp_model.CpModel()
    x = {(c, s): m.NewBoolVar("") for c, size in enumerate(domains) for s in range(size)}
    for c, size in enumerate(domains):
        m.AddExactlyOne([x[c, s] for s in range(size)])

    def occurs(w):
        z = m.NewBoolVar("")
        for literal in w:
            m.AddImplication(z, x[literal])
        return z

    occurrences = [[] for _ in rewards]
    if strong:
        owners, supports = distinct_witnesses(witnesses)
        z = {w: x[w[0]] if len(w) == 1 else occurs(w) for w in owners}
        for cells, family in supports.items():
            if len(cells) > 1:
                m.AddAtMostOne([z[w] for w in family])
        for w, patterns in owners.items():
            for p in patterns:
                occurrences[p].append(z[w])
    else:
        for p, family in enumerate(witnesses):
            occurrences[p] = [occurs(w) for w in family]
    paid = [m.NewBoolVar("") for _ in rewards]
    for y, zs in zip(paid, occurrences):
        m.AddBoolOr(zs + [y.Not()])
    m.Maximize(sum(r * y for r, y in zip(rewards, paid)))

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = seconds
    solver.parameters.num_workers = 4
    start = time.time()
    status = solver.Solve(m)
    return report("CP-SAT", round(solver.ObjectiveValue()), round(solver.BestObjectiveBound(), 2), solver.StatusName(status), start)


def toulbar2(domains, rewards, witnesses, seconds):
    """One variable per cell and one per pattern, whose value selects a witness of the pattern or none."""
    import pytoulbar2

    total = sum(rewards)
    top = total + 1
    m = pytoulbar2.CFN(top, vac=1)
    x = [m.AddVariable(f"x{c}", range(size)) for c, size in enumerate(domains)]
    for p, reward in enumerate(rewards):
        family = [dict(w) for w in set(tuple(sorted(w)) for w in witnesses[p])]
        choice = m.AddVariable(f"s{p}", range(len(family) + 1))
        m.AddFunction([choice], [0] * len(family) + [reward])
        for c in sorted({c for w in family for c in w}):
            m.AddFunction(
                [choice, x[c]],
                [top if w.get(c, s) != s else 0 for w in family + [{}] for s in range(domains[c])],
            )
    start = time.time()
    result = m.Solve(showSolutions=0, timeLimit=int(seconds))
    best = total - result[1] if result else None
    bound = total - m.GetDDualBound()
    return report("toulbar2", best, bound, "OPTIMAL" if best is not None and best >= bound else "TIME LIMIT", start)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("instance")
    parser.add_argument("solver", choices=["gurobi-lp", "gurobi", "cpsat", "toulbar2"])
    parser.add_argument("seconds", type=float)
    parser.add_argument("--strong", action="store_true")
    a = parser.parse_args()
    data = mpc.read(a.instance)
    if a.solver == "cpsat":
        print(cpsat(*data, a.seconds, a.strong))
    elif a.solver == "toulbar2":
        print(toulbar2(*data, a.seconds))
    else:
        print(gurobi(*data, a.seconds, a.strong, a.solver == "gurobi-lp"))
