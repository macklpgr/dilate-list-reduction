"""Finite checks for the quantitative list tests. Uses Python's standard library."""

from collections import Counter
from itertools import combinations, product
from math import log2, prod


def histogram_mass(c):
    """For N equiprobable inputs, h(output) = log2 N − log2(mass) / N."""
    return prod(n**n for n in c.values())


def entropy(c):
    return log2(sum(c.values())) - log2(histogram_mass(c)) / sum(c.values())


def pos_subsets(m, limit):
    for n in range(2, min(m, limit) + 1):
        yield from combinations(range(m), n)


def extension_test():
    tests = 0
    interesting = 0
    for k in (2, 3):
        L = 2**k
        for A in pos_subsets(5, 4):
            n = len(A)
            for mod in (0, 5, 8):
                reduce = lambda x: x % mod if mod else x
                m = len({reduce(a + b) for a in A for b in A})
                d = log2(m / n)
                # Traverse lists from the initial X_0. Equal-entropy ties by letter.
                nodes = {(): Counter(A)}
                edges = {}
                for j in range(k):
                    kids = {}
                    for path, N in nodes.items():
                        choices = {}
                        for a in range(L):
                            M = Counter()
                            for x in A:
                                for y, t in N.items():
                                    M[reduce(a * x + y)] += t
                            choices[a] = M
                            kids[path + (a,)] = M
                        order = sorted(
                            choices, key=lambda a: (-histogram_mass(choices[a]), a)
                        )
                        for rank, a in enumerate(order, start=1):
                            gain = entropy(choices[a]) - entropy(N)
                            assert gain > -1e-10
                            edges[path + (a,)] = (rank, gain)
                    nodes = kids
                for C in (0, 1, 2, 3):
                    good = [
                        path
                        for path, law in nodes.items()
                        if len(law) * n ** (C * k) <= n * m ** (C * k)
                    ]
                    assert good  # zero list
                    G = len(good)

                    def ranks(path):
                        return prod(edges[path[:i]][0] for i in range(1, k + 1))

                    path = max(good, key=ranks)
                    assert G <= 2**k * ranks(path) ** 2
                    tests += 1
                    if d > 0 and G >= 4**k:
                        interesting += 1
                        gains = [edges[path[:i]] for i in range(1, k + 1)]
                        assert sum(g for r, g in gains) <= C * k * d + 1e-10
                        left = max(log2(r) / (1 + C + g / d) for r, g in gains)
                        right = log2(G) / (8 * k * (1 + C))
                        assert left + 1e-10 >= right
    print(
        "Rank weights:",
        tests,
        "trees and budgets,",
        interesting,
        "nontrivial edge bounds",
    )


def two_rows_example():
    # A nontrivial progression step D. Sparse image fails to contain most
    # signed targets in S-S, so this exercise uses both correction rows.
    k, L, D, m, n = 4, 16, 2, 8, 11
    E = range(m)
    assert m**n >= L**8
    assert all(min(m, u) ** n * m**4 <= m**n * u**4 for u in range(1, L + 1))
    z = [13] * n

    def lift(u):
        return [min(m - 1, max(u - j * (m - 1), 0)) for j in range(n)]

    S = {13 * u: lift(u) for u in range(1 + n * (m - 1))}
    assert all(sum(a * b for a, b in zip(z, e)) == s for s, e in S.items())
    p = next(
        p
        for p in range(2 * n * L * m + 1, 4 * n * L * m)
        if all(p % j for j in range(2, int(p**0.5) + 1))
    )
    R = (2 * p + len(S) - 1) // len(S)
    # Start in the middle to force an actual carry in the integer lift.
    for a in range(p // 2, p):
        values = {(s + a * i) % p: (s, i) for s in S for i in range(R)}
        if 2 * len(values) > p:
            break
    else:
        raise AssertionError("no step found")
    seen = [False, False]
    for target in range(-L, L + 1):
        j = next(j for j in values if (j - target) % p in values)
        s, i = values[j]
        t, h = values[(j - target) % p]
        x = i - h
        y, rem = divmod(target - (s - t) - a * x, p)
        assert rem == 0 and abs(x) < R and abs(y) <= R + 2
        seen[0] |= x != 0
        seen[1] |= y != 0
        parts = sum(zi * D * (e - f) for zi, e, f in zip(z, S[s], S[t]))
        assert D * target == parts + D * a * x + D * p * y
    assert all(seen)
    print(
        "Two correction rows: L=16, D=2, B=2[8], n=11, all z=13,",
        f"p={p}, R={R}, step={a}, {len(values)} residues, all 33 targets passed",
    )


if __name__ == "__main__":
    extension_test()
    two_rows_example()
