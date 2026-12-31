"""Compares the general solver with complete enumeration on random instances: python3 -m tests.random_general SEED COUNT

Orders, clauses, and all search options are drawn at random. Checked are the optimum, thresholds above the optimum, the
returned assignment, and the complete list of assignments that reach a threshold.
"""
import itertools
import os
import random
import subprocess
import sys
import tempfile

from instances import mpc

SOLVER = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "src", "general")


def random_options(rnd):
    options = ["-p", rnd.choice([0, 5, 40]), "-d", rnd.choice([0, 0, 2, 4]), "-i", rnd.choice([3, 12])]
    options += ["-c", rnd.choice([0, 0, 1, 2, 3]), "-j", rnd.choice([1, 3])]
    if rnd.random() < 0.8:
        options += ["-F", rnd.choice(["0", "1", "2", "1,3", "1,2,3,4"]), "-A", rnd.choice(["0", "1", "2", "3,1"])]
        options += ["-An", rnd.choice([3, 10]), "-Ai", 10, "-R", rnd.choice([0, 1e-9, 1e-9, 0.01, 0.1])]
        options += ["-M", rnd.choice([0, 1, 3]), "-G", rnd.choice([1, 2, 10])]
    return options


def solve(folder, *options):
    command = [SOLVER, "instance.txt", *map(str, options)]
    result = subprocess.run(command, cwd=folder, capture_output=True, text=True)
    if result.returncode == 3:  # table entries exceed 16 bits, repeat with a smaller scale for the prepayments
        result = subprocess.run(command + ["-q", "60"], cwd=folder, capture_output=True, text=True)
    assert "\nCOMPLETE best" in "\n" + result.stdout, result
    return result.stdout


def check(rnd, folder):
    cells = rnd.randint(1, 6)
    domains = [rnd.randint(1, 4) for _ in range(cells)]

    def witness():
        chosen = rnd.sample(range(cells), rnd.randint(1, cells))
        return {c: rnd.randrange(domains[c]) for c in chosen}

    patterns = [(rnd.randint(1, 9), [witness() for _ in range(rnd.randint(1, 8))]) for _ in range(rnd.randint(1, 14))]
    clauses = []
    if rnd.random() < 0.3:
        clauses = [[(c, s, rnd.randint(0, 1)) for c, s in witness().items()] for _ in range(rnd.randint(1, 3))]
    mpc.write(os.path.join(folder, "instance.txt"), domains, patterns)
    mpc.write_clauses(os.path.join(folder, "instance.clauses"), clauses)

    value = {
        x: sum(r for r, family in patterns if any(all(x[c] == s for c, s in w.items()) for w in family))
        for x in itertools.product(*map(range, domains))
        if all(any((x[c] == s) == bool(sign) for c, s, sign in clause) for clause in clauses)
    }
    optimum = max(value.values(), default=-1)
    order = rnd.sample(range(cells), cells)
    options = ["-o", ",".join(map(str, order)), *random_options(rnd)]
    if clauses:
        options += ["-C", "instance.clauses"]

    for threshold in {1, max(optimum, 1), max(optimum, 0) + 1}:
        output = solve(folder, "-t", threshold, *options)
        best = int(output.split("COMPLETE best ")[1].split()[0])
        assert best == (optimum if threshold <= optimum else -1), (threshold, optimum, best, options)
        if best >= 0:
            x = next(line for line in output.splitlines() if line.startswith("x "))
            assert value[tuple(map(int, x.split()[1:]))] == best

    threshold = rnd.randint(max(1, optimum - 4), max(1, optimum))
    found = {}
    for line in solve(folder, "-t", threshold, "-H", *options).splitlines():
        if line.startswith("H "):
            v, *x = map(int, line.split()[1:])
            found[tuple(x)] = v
    assert found == {x: v for x, v in value.items() if v >= threshold}, options
    return bool(clauses)


if __name__ == "__main__":
    generator, count = random.Random(int(sys.argv[1])), int(sys.argv[2])
    with tempfile.TemporaryDirectory() as directory:
        constrained = 0
        for _ in range(count):
            for name in os.listdir(directory):
                os.remove(os.path.join(directory, name))
            constrained += check(generator, directory)
    print(f"general solver: {count} random instances agree with enumeration, {constrained} of them with clauses")
