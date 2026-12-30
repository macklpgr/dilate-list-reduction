"""Exhaustion of toy higher-rank rows and two-field omissions."""

from collections import Counter
from itertools import product, combinations
from math import prod


def rank_rows(rows, p):
    basis = {}
    picks = []
    for i, row in enumerate(rows):
        row = tuple(x % p for x in row)
        for j in sorted(basis):
            if row[j]:
                row = tuple((x - row[j] * y) % p for x, y in zip(row, basis[j]))
        if any(row):
            j = next(j for j, x in enumerate(row) if x)
            basis[j] = tuple((x * pow(row[j], -1, p)) % p for x in row)
            picks.append(i)
    return picks


def ranks(N, k, m, p, q):
    w = Counter(x - y for x, y in product(range(N), repeat=2))
    n = N ** (2 * k * m)
    vals = Counter()
    diff = 0
    complement = 0
    for v in product(w.keys(), repeat=k * m):
        rows = [v[j * m : (j + 1) * m] for j in range(k)]
        pi = rank_rows(rows, p)
        qi = rank_rows(rows, q)
        r = max(k - len(pi), k - len(qi))
        vals[r] += prod(w[x] for x in v)
        if len(pi) != len(qi):
            diff += 1
        omit = set(range(k)) - (set(pi) & set(qi))
        assert len(omit) <= 2 * r
        if len(omit) > r:
            complement += 1
        full = [
            row + tuple(int(i == j) for j in sorted(omit)) for i, row in enumerate(rows)
        ]
        for field in (p, q):
            assert len(rank_rows(full, field)) == k
    assert sum(vals.values()) == n
    for r, b in vals.items():
        assert b * N ** (r * (m - k + r)) <= n * 2 * len(
            list(combinations(range(k), r))
        )
    print(
        N,
        k,
        m,
        p,
        q,
        "matrices",
        len(w) ** (k * m),
        "different ranks",
        diff,
        "more than max loss omitted",
        complement,
    )


def round_forms():
    num = 0
    for p, q in [(5, 3), (5, 7), (7, 7), (13, 3), (17, 11)]:
        f = lambda x: ((x % p) * q // p)
        for x, y in product(range(p), repeat=2):
            assert (f(x + y) - f(x) - f(y)) % q in (0, 1)
            if f(x) == f(y):
                assert min((x - y) % p, (y - x) % p) * q < p
            for u, v in product(range(-4, 5), repeat=2):
                r = (f(u * x + v * y) - u * f(x) - v * f(y)) % q
                assert min(r, q - r) <= 1 + abs(u) + abs(v)
                num += 1
    print("signed checks of mixed-modulus rounding", num)


if __name__ == "__main__":
    ranks(3, 2, 3, 3, 5)
    ranks(2, 3, 3, 2, 3)
    round_forms()
