"""Exact finite checks of the rank and fibre argument at toy box sizes."""

from collections import Counter
from itertools import product


def counts(p, N, m):
    # Distribution of a single difference mod p, by ordered pairs
    w = Counter((a - b) % p for a, b in product(range(N), repeat=2))
    k = 2
    n = N ** (2 * m * k)
    rows = list(product(range(p), repeat=k))
    sub = {}
    span = Counter()
    for row in rows:
        a, b = row
        key = "zero" if row == (0, 0) else (b * pow(a, -1, p)) % p if a else "vertical"
        sub.setdefault(key, set()).add(row)
        span[key] += w[a] * w[b]
    sub["full"] = set(rows)
    for key in sub.keys() - {"full"}:
        sub[key].add((0, 0))
    zero = span["zero"]
    vc = {
        line: (val + zero) ** m - zero**m
        for line, val in span.items()
        if line != "zero"
    }
    vc["zero"] = zero**m
    vc["full"] = n - sum(vc.values())
    assert vc["full"] > 0
    assert vc["zero"] * N ** (k * m) <= n
    assert (n - vc["full"] - vc["zero"]) * N ** (m - 1) <= k * n
    for line, val in vc.items():
        assert val >= 0
    total = 0
    good = 0
    for f in [list(range(p)), [(i * i + 3 * i) % p for i in range(p)]]:
        defect = {f[a] + f[b] - f[(a + b) % p] for a, b in rows}
        for u, v in product(range(-4, 5), repeat=2):
            Y = {(a, b): u * f[a] + v * f[b] - f[(u * a + v * b) % p] for a, b in rows}
            R = len(set(Y.values()))
            E = {u * d + v * e - z for d, e, z in product(defect, repeat=3)}
            union = 0
            for line, prob in vc.items():
                V = sub[line]
                hist = Counter(Y[row] for row in V)
                assert max(hist.values()) * len(hist) <= len(E) * len(V)
                J = (
                    []
                    if line == "full"
                    else (
                        [(a, 0) for a in range(p)]
                        if line == "vertical"
                        else rows if line == "zero" else [(0, b) for b in range(p)]
                    )
                )
                Rj = len({Y[row] for row in J}) if J else 1
                assert R <= len(E) * Rj * len(hist)
                bad = sum(n for value, n in hist.items() if value in E)
                assert bad * R <= len(E) ** 3 * Rj * len(V)
                union += prob * bad * (p**m // len(V))
            count = 0
            for t in product(range(p), repeat=m):
                b = Counter(
                    sum(x * y for x, y in zip(i, t)) % p
                    for i in product(range(N), repeat=m)
                )
                hist = Counter()
                for a, c in product(b, repeat=2):
                    hist[Y[a, c]] += b[a] * b[c]
                count += sum(r * r for r in hist.values())
                if len(b) == N ** m and len(hist) > 1:
                    good += 1
            assert count <= union
            total += 1
    return total, good


if __name__ == "__main__":
    for p, N, m in [(5, 2, 2), (11, 2, 2), (13, 3, 2), (11, 2, 3)]:
        t, g = counts(p, N, m)
        print(
            "p",
            p,
            "side",
            N,
            "dimension",
            m,
            "rows",
            t,
            "proper boxes with nonconstant error, counting rows",
            g,
        )
