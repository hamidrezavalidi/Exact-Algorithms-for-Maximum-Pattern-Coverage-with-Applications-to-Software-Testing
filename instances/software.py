"""Models of configurable software systems (CASA format).

    python3 -m instances.software MODEL TESTS OUTPUT

MODEL is a path without the extensions .model and .constraints. The command writes the problem of covering as many value
pairs as possible with TESTS tests as a maximum pattern coverage instance: OUTPUT.txt (instance), OUTPUT.clauses
(constraints of the model for every test), OUTPUT.sym (exchanges of tests and of interchangeable parameters), and
OUTPUT.ord (branching order). The column solvers read the model directly and do not need these files.
"""
import itertools
import sys

from instances import mpc


def load(model):
    """Returns the domain sizes and the clauses. A clause is a list of literals (parameter, value, sign)."""
    with open(model + ".model") as f:
        strength, count, *domains = map(int, f.read().split())
    assert strength == 2 and len(domains) == count, "unexpected model file"
    literals = [(p, v) for p, size in enumerate(domains) for v in range(size)]
    with open(model + ".constraints") as f:
        token = iter(f.read().split())
    clauses = []
    for _ in range(int(next(token))):
        clause = []
        for _ in range(int(next(token))):
            sign, i = next(token), int(next(token))
            assert sign in ("+", "-") and 0 <= i < len(literals), "invalid literal"
            clause.append((*literals[i], sign == "+"))
        clauses.append(clause)
    assert next(token, None) is None, "unexpected text after the last clause"
    return domains, clauses


def extends(domains, clauses, fixed):
    """Is there a valid test with the given values {parameter: value}? Branches on an unsatisfied clause."""
    values = dict(fixed)

    def search():
        smallest = None
        for clause in clauses:
            if any(p in values and (values[p] == v) == sign for p, v, sign in clause):
                continue
            free = [x for x in clause if x[0] not in values]
            if not free:
                return False
            if smallest is None or len(free) < len(smallest):
                smallest = free
        if smallest is None:
            return True
        for p, v, sign in smallest:
            for value in range(domains[p]):
                if (value == v) == sign:
                    values[p] = value
                    if search():
                        return True
                    del values[p]
        return False

    return search()


def allowed_pairs(domains, clauses):
    """All value pairs (p, a, q, b) with p < q that some valid test contains."""
    return [
        (p, a, q, b)
        for p, q in itertools.combinations(range(len(domains)), 2)
        for a in range(domains[p])
        for b in range(domains[q])
        if extends(domains, clauses, {p: a, q: b})
    ]


def write(model, tests, output):
    domains, clauses = load(model)
    k = len(domains)
    cell = lambda test, parameter: test * k + parameter
    patterns = [
        (1, [{cell(i, p): a, cell(i, q): b} for i in range(tests)]) for p, a, q, b in allowed_pairs(domains, clauses)
    ]
    mpc.write(output + ".txt", domains * tests, patterns)

    unusable = [(p, v) for p in range(k) for v in range(domains[p]) if not extends(domains, clauses, {p: v})]
    rows = []
    for i in range(tests):
        rows += [[(cell(i, p), v, int(sign)) for p, v, sign in clause] for clause in clauses]
        rows += [[(cell(i, p), v, 0)] for p, v in unusable]
    mpc.write_clauses(output + ".clauses", rows)

    def exchange(pairs):
        image = list(range(tests * k))
        for x, y in pairs:
            image[x], image[y] = y, x
        return image

    permutations = [exchange([(cell(i, p), cell(i + 1, p)) for p in range(k)]) for i in range(tests - 1)]
    constrained = {p for clause in clauses for p, _, _ in clause}
    for size in sorted(set(domains)):
        free = [p for p in range(k) if domains[p] == size and p not in constrained]
        permutations += [exchange([(cell(i, p), cell(i, q)) for i in range(tests)]) for p, q in zip(free, free[1:])]
    mpc.write_permutations(output + ".sym", permutations)

    with open(output + ".ord", "w") as f:
        f.write(",".join(str(cell(i, p)) for p in range(k) for i in range(tests)) + "\n")


if __name__ == "__main__":
    if len(sys.argv) != 4:
        sys.exit(__doc__)
    write(sys.argv[1], int(sys.argv[2]), sys.argv[3])
