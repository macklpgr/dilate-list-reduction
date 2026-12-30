"""Checks for the thinning proof and the three bounds at the small-length endpoint."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, log, log2, exp, ceil


def energy(samples, plus):
    counts = Counter(plus(a, b) for a, b in product(samples, repeat=2))
    return sum(v * v for v in counts.values())


def check_sampling():
    total = 0
    for m, plus in [
        (8, lambda a, b: a ^ b),
        (7, lambda a, b: (a + b) % 7),
        (7, lambda a, b: a + b),
        (6, lambda a, b: (a + b) % 6),
    ]:
        for n in range(1, m + 1):
            for A in combinations(range(m), n):
                types = Counter(
                    len(set((a, b, c, d)))
                    for a, b, c, d in product(A, repeat=4)
                    if plus(a, b) == plus(c, d)
                )
                bounds = [0, n, 16 * n * n, 6 * n * n, n**3]
                assert all(types[j] <= bounds[j] for j in range(1, 5))
                for s in range(1, n + 1):
                    actual = sum(energy(B, plus) for B in combinations(A, s))
                    exact = sum(
                        types[j] * comb(n - j, s - j) for j in range(1, min(s, 4) + 1)
                    )
                    assert actual == exact
                    assert Fraction(actual, comb(n, s)) <= sum(
                        bounds[j] * Fraction(s, n) ** j for j in range(1, 5)
                    )
                    total += 1
    print("Exact sampling and energy checks:", total)


def check_scales():
    for k in range(2, 10001):
        d = k**3
        u = log2(4 * k)
        logN = 16 * log(2 * k)
        m = ceil(64 * d)
        assert logN <= 3 * d and m <= 65 * d
        assert m * logN - log(128) - 18 * d > d * u
        assert 2 * m * logN <= 2080 * d * log(2 * k)
        assert log(6 * 64**3) + 3 * logN + 36 * d <= 64 * d
        assert (m - k) * logN >= 6 * ceil(log2(2 * k)) * 64 * d
        assert log(101) + d <= u * d
    upper = 24 * exp(-16) + 256 * exp(-8) + 64 * exp(-24)
    assert upper < 1
    print(
        "Lower-bound d=k^3 checks: 9999 lengths. Worst-case energy remainder:",
        round(upper, 8),
    )


if __name__ == "__main__":
    check_sampling()
    check_scales()
