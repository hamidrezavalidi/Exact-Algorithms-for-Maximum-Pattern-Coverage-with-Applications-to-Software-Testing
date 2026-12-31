"""Checks the stored results without running a solver: python3 verify.py

  suites   every test is valid and the suite covers the stated number of value pairs (needs get_models.py), and values
           with the proof "trivial bound" reach this bound
  arrays   the primes in every optimal array and cube are recounted
  logs     every task of the long runs was completed
"""
import collections
import csv
import glob
import gzip
import itertools
import os

from instances import software

ROOT = os.path.dirname(os.path.abspath(__file__))
RESULTS = os.path.join(ROOT, "results")


def suites():
    with open(os.path.join(RESULTS, "values.csv")) as f:
        rows = list(csv.DictReader(f))
    checked = trivial = 0
    allowed = {}
    for r in rows:
        name, tests, optimum = r["system"], int(r["tests"]), int(r["optimum"])
        model = os.path.join(ROOT, "models", name)
        if not os.path.exists(model + ".model"):
            continue
        domains, clauses = software.load(model)
        with open(os.path.join(RESULTS, "suites", f"{name}-{tests}.txt")) as f:
            suite = [tuple(map(int, line.split())) for line in f]
        assert len(suite) == tests and all(len(t) == len(domains) for t in suite), r
        assert all(0 <= v < size for t in suite for v, size in zip(t, domains)), r
        assert all(any((t[p] == v) == sign for p, v, sign in c) for t in suite for c in clauses), r
        covered = {pair for t in suite for pair in itertools.combinations(enumerate(t), 2)}
        assert len(covered) == optimum, r
        checked += 1
        if r["proof"] == "trivial bound":
            if name not in allowed:
                allowed[name] = collections.Counter((p, q) for p, _, q, _ in software.allowed_pairs(domains, clauses))
            assert sum(min(tests, count) for count in allowed[name].values()) == optimum, r
            trivial += 1
    print(f"suites: {checked} of {len(rows)} valid with the stated coverage, {trivial} reach the trivial bound")
    if checked < len(rows):
        print("        run get_models.py to check the others")


def count_primes(rows, shape):
    """Number of distinct primes on straight segments, by trial division."""
    digits = "".join(rows)
    grid = {cell: int(d) for cell, d in zip(itertools.product(*map(range, shape)), digits, strict=True)}
    numbers = set()
    for start, step in itertools.product(grid, itertools.product((-1, 0, 1), repeat=len(shape))):
        cell, number = start, 0
        while cell in grid and grid[start] > 0:
            number = 10 * number + grid[cell]
            numbers.add(number)
            if not any(step):
                break
            cell = tuple(x + d for x, d in zip(cell, step))
    return sum(n > 1 and all(n % i for i in range(2, int(n**0.5) + 1)) for n in numbers)


def arrays():
    with open(os.path.join(RESULTS, "arrays.csv")) as f:
        rows = list(csv.DictReader(f))
    for r in rows:
        shape = tuple(map(int, r["shape"].split("x")))
        assert count_primes(r["array"].split(), shape) == int(r["optimum"]), r
    print(f"arrays: {len(rows)} with the stated number of primes")


def logs():
    for path in sorted(glob.glob(os.path.join(RESULTS, "logs", "*.tsv*"))):
        with (gzip.open if path.endswith(".gz") else open)(path, "rt") as f:
            rows = [tuple(map(int, line.split())) for line in itertools.islice(f, 1, None)]
        pieces = {}
        for task, piece, count, _, _ in rows:
            pieces.setdefault((task, count), []).append(piece)
        tasks = sorted(task for task, _ in pieces)
        assert tasks == list(range(len(tasks))), path  # every task once, always split in the same way
        assert all(sorted(p) == list(range(count)) for (_, count), p in pieces.items()), path
        hits = len({r[0] for r in rows if r[4] >= 0})
        name = os.path.basename(path).split(".")[0]
        print(f"log {name}: {len(tasks):,} tasks completed, {sum(r[3] for r in rows):,} nodes, solutions in {hits} tasks")


if __name__ == "__main__":
    suites()
    arrays()
    logs()
