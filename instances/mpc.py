"""Plain text format for maximum pattern coverage instances.

    CELLS PATTERNS WITNESSES
    domain size of every cell
    one line per witness: PATTERN REWARD LENGTH  CELL SYMBOL  CELL SYMBOL ...

Cells, symbols, and patterns are numbered from zero. All witnesses of a pattern carry the same reward.
"""


def write(path, domains, patterns):
    """patterns: list of (reward, witnesses), where a witness is a dict cell -> symbol."""
    with open(path, "w") as f:
        f.write(f"{len(domains)} {len(patterns)} {sum(len(w) for _, w in patterns)}\n")
        f.write(" ".join(map(str, domains)) + "\n")
        for p, (reward, witnesses) in enumerate(patterns):
            for w in witnesses:
                f.write(f"{p} {reward} {len(w)} " + " ".join(f"{c} {s}" for c, s in sorted(w.items())) + "\n")


def read(path):
    """Returns the domain sizes, the rewards, and for every pattern the list of witnesses [(cell, symbol), ...]."""
    with open(path) as f:
        cells, patterns, _ = map(int, f.readline().split())
        domains = list(map(int, f.readline().split()))
        assert len(domains) == cells
        rewards, witnesses = [0] * patterns, [[] for _ in range(patterns)]
        for line in f:
            p, reward, _, *q = map(int, line.split())
            rewards[p] = reward
            witnesses[p].append(list(zip(q[::2], q[1::2])))
    return domains, rewards, witnesses


def write_permutations(path, permutations):
    """Symmetry file: one permutation of the cells per line."""
    with open(path, "w") as f:
        f.writelines(" ".join(map(str, p)) + "\n" for p in permutations)


def write_clauses(path, clauses):
    """Clause file: number of clauses, then one clause per line as LENGTH followed by triples CELL SYMBOL SIGN.
    A literal with sign 1 requires the symbol, a literal with sign 0 forbids it."""
    with open(path, "w") as f:
        f.write(f"{len(clauses)}\n")
        for c in clauses:
            f.write(f"{len(c)} " + " ".join(f"{cell} {symbol} {sign}" for cell, symbol, sign in c) + "\n")


def read_clauses(path):
    with open(path) as f:
        rows = [list(map(int, line.split())) for line in f][1:]
    return [list(zip(r[1::3], r[2::3], r[3::3])) for r in rows if r]
