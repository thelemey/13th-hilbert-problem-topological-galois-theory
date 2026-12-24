"""Проверки конечных вычислений в записках 03 и 04. Python >= 3.9."""

from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import lcm
from typing import NamedTuple


class K(NamedTuple):
    """a+b sqrt(-7) с точными рациональными коэффициентами."""
    a: Q
    b: Q = Q(0)

    def bar(self):
        return K(self.a, -self.b)

    def __add__(self, y):
        return K(self.a + y.a, self.b + y.b)

    def __mul__(self, y):
        return K(self.a*y.a - 7*self.b*y.b, self.a*y.b + self.b*y.a)


def inner(x, y):
    out = sum((K(Q(s))*a*b.bar() for a, b, s in zip(x, y, sizes)), K(Q(0)))
    assert out.b == 0
    return out.a / 2520


names = ("1", "6", "10", "10bar", "14a", "14b", "15", "21", "35")
# Порядок классов 1, 2^2, 3, 3^2, 4.2, 5, 3.2^2, 7A, 7B
sizes = (1, 105, 70, 280, 630, 504, 210, 360, 360)
square = (0, 0, 2, 3, 1, 5, 2, 7, 8)
z = K(Q(-1, 2), Q(1, 2))
rows = (
    (1,1,1,1,1,1,1,1,1),
    (6,2,3,0,0,1,-1,-1,-1),
    (10,-2,1,1,0,0,1,z,z.bar()),
    (10,-2,1,1,0,0,1,z.bar(),z),
    (14,2,2,-1,0,-1,2,0,0),
    (14,2,-1,2,0,-1,-1,0,0),
    (15,-1,3,0,-1,0,-1,1,1),
    (21,1,-3,0,-1,1,1,0,0),
    (35,-1,-1,-1,1,0,-1,0,0),
)
chars = [tuple(x if isinstance(x, K) else K(Q(x)) for x in row) for row in rows]
expected = (
    (0,0,0,0,0,0,0,0,0),
    (0,0,0,0,0,0,1,0,0),
    (0,0,0,1,0,0,0,0,1),
    (0,0,1,0,0,0,0,0,1),
    (0,0,1,1,0,0,1,1,1),
    (0,0,1,1,0,0,1,1,1),
    (0,0,1,1,0,0,1,0,2),
    (0,0,2,2,1,0,2,1,3),
    (0,0,4,4,2,2,4,4,9),
)


def exterior_squares():
    assert sum(sizes) == sum(row[0]**2 for row in rows) == 2520
    for i, x in enumerate(chars):
        assert all(inner(x, y) == int(i == j) for j, y in enumerate(chars))
        wedge = [K(Q(1, 2))*(a*a + K(Q(-1))*x[s]) for a, s in zip(x, square)]
        mult = tuple(inner(wedge, y) for y in chars)
        assert mult == expected[i]
        print(names[i], "->", " + ".join(f"{n}*{v}" for n, v in zip(mult, names) if n) or "0")


def castelnuovo(h, r):
    m, s = divmod(h - 1, r - 1)
    return (r - 1)*m*(m - 1)//2 + m*s


def possibilities(r):
    # В диапазоне h<90 граница рода не выше 440, поэтому g0=0 и t=3,4.
    assert castelnuovo(89, r) <= 440
    out = set()
    for t in (3, 4):
        for sig in combinations_with_replacement(range(2, 8), t):
            g = 1 + 1260*(t-2) - sum(1260//i for i in sig)
            step = 2520//lcm(*sig)
            for h in range(step, 90, step):
                if h >= r and 2 <= g <= castelnuovo(h, r):
                    out.add((sig, g, h))
    return out


def fano():
    # b=(123)(456), a=(17)(24) или (17)(34).
    b = "2315647"
    for a, words in [("7432561", "123 146 157 245 267 347 356"),
                     ("7243561", "123 145 167 247 256 346 357")]:
        lines = set(words.split())
        for perm in (a, b):
            assert {"".join(sorted(perm[int(j)-1] for j in w)) for w in lines} == lines
        assert len({tuple(sorted((x,y))) for w in lines for x in w for y in w if x != y}) == 21


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that assertions are checked.")
    exterior_squares()
    small = {((2,3,7),31,60), ((2,5,6),169,84)}
    assert possibilities(13) == small
    assert possibilities(9) == small | {
        ((2,5,7),199,72), ((3,4,5),274,84), ((3,5,6),379,84)}
    assert castelnuovo(126,19) == 372 < 379
    print("r >= 9:", sorted(possibilities(9)))
    fano()
    print("All checks passed.")

