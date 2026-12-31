"""Prime arrays and prime cubes.

    python3 -m instances.prime_array 4 4 OUTPUT                 array with 4 rows and 4 columns
    python3 -m instances.prime_array 3 3 3 OUTPUT               cube
    python3 -m instances.prime_array 5 5 OUTPUT --base 5        primes written in base 5
    python3 -m instances.prime_array 5 5 OUTPUT --rewards 1     random rewards between 1 and 3 with seed 1

Every cell receives a digit. The patterns are the primes, and a witness places the digits of a prime along a straight
segment in any direction, including diagonals. Writes OUTPUT.txt (instance), OUTPUT.sym (symmetries), and
OUTPUT.ord (branching order).
"""
import argparse
import itertools
import math
import random

from instances import mpc


def is_prime_table(n):
    table = bytearray([1]) * n
    table[0:2] = b"\0\0"
    for i in range(2, int(n**0.5) + 1):
        if table[i]:
            table[i * i :: i] = bytearray(len(range(i * i, n, i)))
    return table


def index(cell, shape):
    i = 0
    for x, size in zip(cell, shape):
        i = i * size + x
    return i


def segments(shape):
    """All straight segments as tuples of cell indices, grouped by length. Both directions are listed."""
    found = set()
    for start in itertools.product(*map(range, shape)):
        for step in itertools.product((-1, 0, 1), repeat=len(shape)):
            cell, path = start, []
            while all(0 <= x < size for x, size in zip(cell, shape)):
                path.append(index(cell, shape))
                found.add(tuple(path))
                if not any(step):
                    break
                cell = tuple(x + d for x, d in zip(cell, step))
    by_length = {}
    for s in sorted(found):
        by_length.setdefault(len(s), []).append(s)
    return by_length


def digits(n, base):
    result = []
    while n:
        n, d = divmod(n, base)
        result.append(d)
    return result[::-1]


def instance(shape, base=10, seed=None):
    """Domains and patterns. With a seed, the rewards are 1, 2, or 3 at random, otherwise they are 1."""
    by_length, limit = segments(shape), base ** max(shape)
    prime, generator = is_prime_table(limit), random.Random(seed)
    patterns = []
    for p in range(2, limit):
        if prime[p]:
            d = digits(p, base)
            witnesses = [dict(zip(s, d)) for s in by_length.get(len(d), [])]
            if witnesses:
                patterns.append((1 if seed is None else generator.choice([1, 1, 2, 3]), witnesses))
    return [base] * math.prod(shape), patterns


def symmetries(shape):
    """Coordinate permutations and reflections that preserve the shape, without the identity."""
    result, cells = [], list(itertools.product(*map(range, shape)))
    for axes in itertools.permutations(range(len(shape))):
        if tuple(shape[a] for a in axes) != tuple(shape):
            continue
        for flips in itertools.product((False, True), repeat=len(shape)):
            image = []
            for cell in cells:
                y = [cell[a] for a in axes]
                image.append(index([n - 1 - x if f else x for x, f, n in zip(y, flips, shape)], shape))
            if image != list(range(len(cells))):
                result.append(image)
    return result


def center_first(shape):
    """Cells sorted by distance from the center: maximum norm, then Manhattan norm, then index."""

    def key(cell):
        d = [abs(x - (n - 1) / 2) for x, n in zip(cell, shape)]
        return max(d), sum(d), index(cell, shape)

    return [index(c, shape) for c in sorted(itertools.product(*map(range, shape)), key=key)]


def order(shape):
    """Branching order of the experiments. The 4 by 4 array starts with its two diagonals."""
    return [0, 5, 10, 15, 3, 6, 9, 12, 1, 2, 4, 8, 7, 11, 13, 14] if tuple(shape) == (4, 4) else center_first(shape)


def write(shape, output, base=10, seed=None):
    domains, patterns = instance(shape, base, seed)
    mpc.write(output + ".txt", domains, patterns)
    mpc.write_permutations(output + ".sym", symmetries(shape))
    with open(output + ".ord", "w") as f:
        f.write(",".join(map(str, order(shape))) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("shape", type=int, nargs="+")
    parser.add_argument("output")
    parser.add_argument("--base", type=int, default=10)
    parser.add_argument("--rewards", type=int, metavar="SEED")
    a = parser.parse_args()
    write(tuple(a.shape), a.output, a.base, a.rewards)
