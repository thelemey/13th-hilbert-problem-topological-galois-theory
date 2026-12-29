"""Finite arithmetic checks for note 58. Python >= 3.9, no third-party packages."""
from fractions import Fraction
from itertools import combinations_with_replacement
from math import factorial, gcd, lcm, prod


def partitions(n, cap):
    if n == 0:
        yield ()
    for k in range(min(n, cap), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest


def transpose(parts):
    return tuple(sum(t > i for t in parts) for i in range(parts[0]))


def rep_dim(parts, alternating):
    cols = transpose(parts)
    hooks = [length - j + cols[j] - i - 1
             for i, length in enumerate(parts) for j in range(length)]
    d = factorial(sum(parts)) // prod(hooks)
    return d // 2 if alternating and cols == parts else d


def orders(n, alternating):
    return sorted({lcm(*p) for p in partitions(n, n)
                   if not alternating or (n - len(p)) % 2 == 0} - {1})


def table(n, alternating, r, cap, expected):
    b = factorial(n) // (1 + alternating)
    possibilities = orders(n, alternating)
    step = b // lcm(*possibilities)
    lower_candidates = []
    for t in (3, 4):
        for inertia in combinations_with_replacement(possibilities, t):
            eta = t - 2 - sum(Fraction(1, e) for e in inertia)
            if eta > 0:
                lower_candidates.append((b // lcm(*inertia), 1 + b * eta / 2))
    bounds = []
    for h in range(step, cap, step):
        u, v = divmod(h - 1, r - 1)
        high = u * (u - 1) // 2 * (r - 1) + u * v
        low = min(g for index, g in lower_candidates if h % index == 0)
        assert high < low and high < 1 + b // 4 and low.denominator == 1
        bounds.append((high, int(low)))
    assert bounds == expected
    print(("A" if alternating else "S") + str(n), possibilities, bounds)


def main():
    for n, alt, minimum in [(5, False, 4), (6, True, 5), (6, False, 5),
                            (7, True, 6), (7, False, 6)]:
        dims = {p: rep_dim(p, alt) for p in partitions(n, n)}
        assert min(d for d in dims.values() if d > 1) == minimum
        if n == 7:
            assert {p for p, d in dims.items() if d == 6} == {
                (6, 1), (2, 1, 1, 1, 1, 1)}
            assert min(d for d in dims.values() if d > 6) == (10 if alt else 14)
    assert [s for s in range(1, 121) if 120 % s == 0 and s % 7 == 1] == [1, 8, 15, 120]
    assert [h for h in range(91, 121) if 720 % h == 0] == [120]
    assert [2**k * factorial(k) * factorial(7 - 2*k) for k in (1, 2, 3)] == [240, 48, 48]
    # q^(5^i)(0) = 3^i modulo 7. Compute p^4 q.
    points = {pow(5, i, 7): pow(3, i, 7) for i in range(6)}
    points[0] = 0
    q = {points[i]: points[(i+1) % 7] for i in range(7)}
    assert [q[i] for i in range(7)] == [1, 4, 3, 6, 5, 2, 0]
    f = [(q[i] + 4) % 7 for i in range(7)]
    a = list(range(7))
    for k in range(1, 6):
        a = [f[i] for i in a]
        assert (a == list(range(7))) == (k == 5)
    assert gcd(168, lcm(*orders(7, True))) == 84
    table(6, False, 4, 24, [(15, 79)])
    table(7, True, 9, 60, [(0, 1354), (3, 619), (10, 514), (22, 409),
                            (39, 346), (60, 199), (85, 274), (115, 409), (150, 514)])
    table(7, False, 13, 120, [(0, 1447), (11, 1069), (34, 1027), (69, 817),
                               (116, 691), (175, 397), (246, 547), (329, 817), (424, 1027)])
    short = {5040 // e for e in orders(7, False) if 5040 // e < 840}
    assert short == {420, 504, 720}
    assert not short.intersection({6*72, 7*84, 7*96, 7*108})
    print("All checks passed.")


if __name__ == "__main__":
    main()
