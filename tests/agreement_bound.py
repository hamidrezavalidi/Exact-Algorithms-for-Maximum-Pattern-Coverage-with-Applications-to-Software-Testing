"""Numerical check of the agreement prices of the column solver: python3 -m tests.agreement_bound

Two tests agree in a column if they have the same value. A pair of tests in a block of size s receives the integer weight
floor(Q sqrt(2 / s)). The program checks, for S = 2 Q^2, that S loss(P, R) - 2 w(P) w(R) is nonnegative, that the loss of
random columns decomposes as stated in the paper, and that splitting a block never increases a loss.
"""
import itertools
import math
import random

Q = 10_000
S = 2 * Q * Q


def partitions(n):
    """All partitions of n tests as lists of block labels in the order of first use."""
    if n == 0:
        return [[]]
    return [p + [b] for p in partitions(n - 1) for b in range(max(p, default=-1) + 2)]


def loss(p, r):
    return len(p) - len(set(zip(p, r)))


def weights(p):
    pairs = itertools.combinations(range(len(p)), 2)
    return [math.isqrt(S // p.count(p[i])) if p[i] == p[j] else 0 for i, j in pairs]


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def check_nonnegative(rnd):
    count = 0
    for n in range(2, 8):
        columns = partitions(n)
        others = columns if n <= 5 else rnd.sample(columns, 60)
        w = {tuple(p): weights(p) for p in columns}
        for p, r in itertools.product(columns, others):
            assert S * loss(p, r) - 2 * dot(w[tuple(p)], w[tuple(r)]) >= 0, (p, r)
            count += 1
    return count


def check_identity(rnd):
    """Columns before position b are fixed, the others are priced with a random vector z."""
    n, k = rnd.randint(3, 9), rnd.randint(3, 7)
    columns = [[rnd.randrange(rnd.choice([2, 3, 4])) for _ in range(n)] for _ in range(k)]
    b = rnd.randint(1, k - 1)
    z = [rnd.randint(0, 3 * Q) for _ in range(math.comb(n, 2))]
    w = [weights(c) for c in columns]
    total = S * sum(loss(p, r) for p, r in itertools.combinations(columns, 2))
    fixed = S * sum(loss(p, r) for p, r in itertools.combinations(columns[:b], 2)) - dot(z, z)

    def price(c, wc):
        return S * sum(loss(f, c) for f in columns[:b]) + 2 * dot(z, wc) - dot(wc, wc)

    prices = [price(c, wc) for c, wc in zip(columns[b:], w[b:])]
    pairs = sum(S * loss(columns[i], columns[j]) - 2 * dot(w[i], w[j]) for i, j in itertools.combinations(range(b, k), 2))
    gap = [sum(t) - y for t, y in zip(zip(*w[b:]), z)]
    assert total == fixed + sum(prices) + pairs + dot(gap, gap)

    # The bound with the cheapest of several candidate columns, and the part of the square that is already certain.
    candidates = [[rnd.randrange(4) for _ in range(n)] for _ in range(5)]
    cheapest = min(price(c, weights(c)) for c in candidates)
    assert fixed + sum(min(p, cheapest) for p in prices) <= total
    chosen = w[b : b + rnd.randint(1, k - b)]
    assert sum(max(0, sum(t) - y) ** 2 for t, y in zip(zip(*chosen), z)) <= dot(gap, gap)


def check_splitting(rnd):
    n = rnd.randint(2, 10)
    p, r = [rnd.randrange(3) for _ in range(n)], [rnd.randrange(4) for _ in range(n)]
    assert loss([(block, rnd.randrange(2)) for block in p], r) <= loss(p, r)


if __name__ == "__main__":
    generator = random.Random(7)
    compared = check_nonnegative(generator)
    for _ in range(4000):
        check_identity(generator)
        check_splitting(generator)
    print(f"agreement prices: {compared:,} pairs of partitions and 4,000 random sets of columns, no violation")
