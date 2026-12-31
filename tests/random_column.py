"""Compares the column solvers with an exact dynamic program: python3 -m tests.random_column SEED COUNT

The random systems have up to six parameters, seven tests, and clauses of up to four literals. The dynamic program adds
one test at a time and keeps every set of covered pairs that can still lead to an optimum.
"""
import itertools
import os
import random
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SWITCHES = ("--plain", "--no-triples", "--no-repeat", "--no-prices", "--no-split")


def pairs(test):
    return frozenset(itertools.combinations(enumerate(test), 2))


def optimum(tests, valid, limit=60000):
    """Largest coverage, or None if the number of sets exceeds the limit."""
    number = {}
    masks = {sum(1 << number.setdefault(p, len(number)) for p in pairs(test)) for test in valid}
    per_test = max(m.bit_count() for m in masks)
    states = {0}
    for used in range(1, tests + 1):
        states = {s | m for s in states for m in masks}
        if len(states) > limit:
            return None
        best = max(s.bit_count() for s in states)
        states = {s for s in states if s.bit_count() + per_test * (tests - used) >= best}
    return max(s.bit_count() for s in states)


def check(rnd, folder):
    """Returns None if the instance is too large for the dynamic program, otherwise whether it has a valid test."""
    k = rnd.randint(2, 6)
    domains = [rnd.choice([2, 2, 2, 3, 3, 4]) for _ in range(k)]
    clauses = []
    for _ in range(rnd.choice([0, 1, 2, 3, 5, 8])):
        chosen = rnd.sample(range(k), min(k, rnd.choice([1, 2, 2, 2, 3, 3, 4])))
        clauses.append([(p, rnd.randrange(domains[p]), rnd.random() < 0.25) for p in chosen])
    holds = lambda test: all(any((test[p] == v) == sign for p, v, sign in clause) for clause in clauses)
    valid = set(filter(holds, itertools.product(*map(range, domains))))
    tests = rnd.randint(1, 7)
    expected = optimum(tests, valid) if valid else -1
    if expected is None:
        return None

    model = os.path.join(folder, "model")
    with open(model + ".model", "w") as f:
        f.write(f"2\n{k}\n{' '.join(map(str, domains))}\n")
    with open(model + ".constraints", "w") as f:
        f.write(f"{len(clauses)}\n")
        for clause in clauses:
            literals = " ".join(f"{'+' if sign else '-'} {sum(domains[:p]) + v}" for p, v, sign in clause)
            f.write(f"{len(clause)}\n{literals}\n")

    for solver in ("column", "column_extended"):
        options = [s for s in SWITCHES if rnd.random() < 0.15]
        command = [os.path.join(ROOT, "src", solver), model, str(tests), *options]
        output = subprocess.run(command, capture_output=True, text=True).stdout.splitlines()
        if not valid:
            assert output[0] == "UNSAT", (domains, clauses)
            continue
        assert output[0] == f"OPT {expected}", (solver, options, domains, clauses, tests, expected, output[0])
        suite = [tuple(map(int, line.split())) for line in output[1 : 1 + tests]]
        assert set(suite) <= valid and len(frozenset().union(*map(pairs, suite))) == expected
    return bool(valid)


if __name__ == "__main__":
    generator, count = random.Random(int(sys.argv[1])), int(sys.argv[2])
    with tempfile.TemporaryDirectory() as directory:
        results = [check(generator, directory) for _ in range(count)]
    feasible, infeasible = results.count(True), results.count(False)
    print(f"column solvers: {feasible} random systems agree with the dynamic program, {infeasible} without a valid test")
