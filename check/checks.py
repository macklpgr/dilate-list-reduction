"""Finite checks for From many coefficient lists to all sums of dilates."""
from collections import Counter
from itertools import combinations, product
from math import gcd, log


def nonempty_subsets(n):
    for size in range(1, n + 1):
        yield from combinations(range(n), size)


def modular_cover():
    """Test the least integer R with |B| R > 2L, including both endpoints."""
    count = 0
    for L, p in ((2, 3), (4, 7), (8, 13)):
        for B in nonempty_subsets(L):
            R = (2 * L) // len(B) + 1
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


def ordered_lists():
    """Exact good-list counts. C is integral in these examples."""
    def size(A, w, mod=0):
        values = {0}
        for a in w:
            values = {s + a*x for s in values for x in A}
            if mod:
                values = {s % mod for s in values}
        return len(values)

    def good(A, k, C, mod=0):
        double = size(A, (1, 1), mod)
        return {w for w in product(range(2**k), repeat=k)
                if size(A, (1, *w), mod) * len(A)**(C*k)
                <= len(A) * double**(C*k)}

    A = (0, 1, 2)
    assert good(A, 2, 1) == {(0, 0), (0, 1), (1, 0), (0, 2), (2, 0), (1, 1)}
    assert good(A, 2, 0) == {(0, 0)}
    assert size(A, (1, 1)) == 5
    assert size(A, (0, 0)) == 1 and size(A, (1, 0, 0)) == 3
    assert size(A, (-4, 4)) == 5
    assert size(A, (0, -4)) == size(A, (4, 0)) == 3
    for k in (1, 2, 3):
        for S, mod in [((7,), 0), ((0, 2, 4), 6)]:
            assert len(good(S, k, 0, mod)) == 2**(k*k)
            assert all(size(S, w, mod) <= len(S)
                       for w in product(range(-2**k, 2**k+1), repeat=k))
    print("Good ordered pairs for A = {0, 1, 2}, k = 2, C = 1: 6 of 16")
    print("K = 1: all unsigned and signed lists passed for k = 1, 2, 3")


def example():
    counts = [len({(b + j * m) % 13 for b in (0, 1, 3) for j in range(3)})
              for m in range(1, 7)]
    assert counts == [6, 7, 7, 9, 8, 8]
    print("Occupied residues for steps 1 through 6:", counts)


if __name__ == "__main__":
    modular_cover()
    collisions()
    subtraction()
    ordered_lists()
    example()
