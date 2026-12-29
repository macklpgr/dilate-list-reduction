"""Finite checks for From many coefficient lists to all sums of dilates."""
from collections import Counter
from itertools import combinations, product
from math import gcd, log


def nonempty_subsets(n):
    for size in range(1, n + 1):
        yield from combinations(range(n), size)


def modular_cover():
    """Test existence of a step and every integer lift, including endpoints."""
    count = 0
    for L, p in ((2, 3), (4, 7), (8, 13)):
        for B in nonempty_subsets(L):
            R = (4 * p + len(B) - 1) // len(B)
            for m in range(p):
                witnesses = {(b + m * i) % p: (b, i)
                             for i in range(R) for b in B}
                if 2 * len(witnesses) > p:
                    break
            else:
                raise AssertionError((L, B))
            for a in range(-L, L + 1):
                t = next(x for x in witnesses if (x - a) % p in witnesses)
                b, i = witnesses[t]
                c, j = witnesses[(t - a) % p]
                x = i - j
                y, rem = divmod(a - b + c - m * x, p)
                assert rem == 0 and abs(x) < R and abs(y) <= R + 2
                assert a == b - c + m * x + p * y
                count += 1
    print("Signed integer lifts checked:", count)


def collisions():
    """Test the primitive-vector collision bound in three dimensions."""
    count = 0
    for L in (2, 3, 4, 5, 6):
        frequencies = Counter()
        for m in product(range(L), repeat=3):
            for v in product(range(1 - L, L), repeat=3):
                if sum(x * y for x, y in zip(m, v)) == 0:
                    frequencies[v] += 1
        for v, hits in frequencies.items():
            R = max(map(abs, v))
            if R:
                assert hits * L * R <= 4 * gcd(*v) * L**3
                count += 1
    print("Nonzero collision vectors checked:", count)


def entropy(c):
    n = sum(c.values())
    return log(n) - sum(v * log(v) for v in c.values()) / n


def subtraction():
    """Enumerate uniform input laws and test (1) with additive noise."""
    count = 0
    for A in nonempty_subsets(5):
        for mod in (0, 6, 7):
            reduce = lambda n: n % mod if mod else n
            d = entropy(Counter(reduce(x + y) for x in A for y in A)) - log(len(A))
            noise = [reduce(x + 2 * y) for x in A for y in A]
            h = entropy(Counter(noise))
            F = {a: entropy(Counter(reduce(n + a * x) for n in noise for x in A)) - h
                 for a in range(-8, 9)}
            for a, b in product(range(-4, 5), repeat=2):
                assert F[a - b] <= d + F[a] + F[b] + 1e-11
                count += 1
    print("Entropy comparisons checked:", count)


def example():
    counts = [len({(b + j * m) % 13 for b in (0, 1, 3) for j in range(3)})
              for m in range(1, 7)]
    assert counts == [6, 7, 7, 9, 8, 8]
    print("Occupied residues for steps 1 through 6:", counts)


if __name__ == "__main__":
    modular_cover()
    collisions()
    subtraction()
    example()
