"""Конечные вычисления записок 05–10. Python 3.9+, без внешних зависимостей.

Проверки не заменяют геометрические аргументы или доказательства о полях.
"""
from collections import Counter
from itertools import permutations, product
from math import gcd

ID = tuple(range(7))


def even(g):
    return sum(x > y for i, x in enumerate(g) for y in g[i+1:]) % 2 == 0


def compose(g, h):
    return tuple(g[j] for j in h)


def order(g):
    h = g
    n = 1
    while h != ID:
        h = compose(g, h)
        n += 1
    return n


G = [g for g in permutations(ID) if even(g)]
assert len(G) == 2520


def stabilizer(blocks, weights=(), modulus=1):
    """Блоки равных координат и, при наличии, проективные веса в первом блоке."""
    labels = [i for i, n in enumerate(blocks) for _ in range(n)]
    assert len(labels) == 7 and (not weights or len(weights) == blocks[0])
    out = []
    for g in G:
        if any(labels[g[i]] != labels[i] for i in ID):
            continue
        if weights:
            shifts = {(weights[g[i]] - w) % modulus for i, w in enumerate(weights)}
            if len(shifts) > 1:
                continue
        out.append(g)
    return out


def check_index():
    tau = (1, 0, 3, 2, 4, 5, 6)
    centralizer = [g for g in G if compose(tau, g) == compose(g, tau)]
    assert len(centralizer) == 24
    assert sum(order(g) == 2 for g in G) == 105
    A = [ID, tau, (2, 3, 0, 1, 4, 5, 6), (3, 2, 1, 0, 4, 5, 6)]
    assert all(g in centralizer and compose(g, h) in A for g, h in product(A, repeat=2))
    # Характер стандартного представления на четвёрке Клейна.
    chi = [sum(i == g[i] for i in ID)-1 for g in A]
    mult = [sum(c*w for c, w in zip(chi, (1, a, b, a*b)))//4
            for a, b in product((1, -1), repeat=2)]
    assert mult == [3, 1, 1, 1]
    cases = [(1,)*7, (2, 1, 1, 1, 1, 1), (2, 2, 1, 1, 1), (3, 1, 1, 1, 1)]
    sizes = [len(stabilizer(p)) for p in cases]
    assert sizes == [1, 1, 2, 3]
    # Если остаётся только e_j, нули образуют отдельный блок.
    for j in (5, 6, 7):
        sizes.append(len(stabilizer((j, 7-j), range(j), j)))
    assert sizes[-3:] == [5, 3, 7]
    assert gcd(*(2520//s for s in sizes)) == 12
    assert all(24 % i for i in (7, 15, 21, 35))
    print("05–06: |C(tau)| = 24, кратности", mult, "стабилизаторы", sizes, "НОД = 12")


def check_blowup():
    rows = [
        ((4, 2, 1), (0, 1, 0, 1), 2),
        ((3, 3, 1), range(3), 3),
        ((5, 1, 1), range(5), 5),
        ((7,), range(7), 7),
    ]
    groups = [stabilizer(*row) for row in rows]
    assert [Counter(map(order, H)) for H in groups] == [
        {1: 1, 2: 5, 4: 2}, {1: 1, 3: 8}, {1: 1, 5: 4}, {1: 1, 7: 6}
    ]
    lengths = [len(G)//len(H) for H in groups]
    assert lengths == [315, 280, 504, 360] and gcd(*lengths) == 1
    lengths[0] *= 2
    assert gcd(*lengths) == 2
    print("07: после раздутия", lengths, "НОД = 2")


def check_interpolation():
    root = (0, 0, 1, 1, 2, 3, 4)
    orbit = {tuple(root[i] for i in g) for g in G}
    assert len(orbit) == 1260
    factors = [(i, a) for i in ID for a in set(root[i:]) if a != root[i]]
    assert len(factors) == 17
    assert {v for v in orbit if all(v[i] != a for i, a in factors)} == {root}
    assert set(range(10, 28)) <= {5*i + 6*j + 7*k for i, j, k in product(range(6), repeat=3)}
    assert gcd(29*24, len(orbit)) == 12
    cutoff = 29*32*24 + 3
    assert next(d for d in range(cutoff, cutoff+24) if d % 24 == 12) == 22284
    print("09: орбита 1260, интерполяция 17 → 27, достаточная граница 22284")


def check_tangencies():
    # 0, 1, 2 обозначают различные значения alpha, beta, gamma.
    P = sorted(set(permutations((0, 0, 1, 2))))
    assert len(P) == 12 and len([p for p in P if p[0] == 1]) == 3
    sizes = [sum(p[0] != 0 for p in P),
             sum(p[0] == 0 and p[1] != 1 for p in P),
             sum(p[0] == 0 and p[1] == 1 for p in P)]
    assert sizes == [6, 4, 2]
    # v(u), v(v), v(w) в порядке t, y, x.
    a, b, c = (4, 0, 1), (5, 1, 0), (6, 1, 0)
    det = sum(a[i]*(b[(i+1)%3]*c[(i+2)%3] - b[(i+2)%3]*c[(i+1)%3])
              for i in range(3))
    assert abs(det) == 1 and 2*a[0] > c[0]
    masks = [(x,)*6 + (y,)*4 + (z,)*2 for x, y, z in product((0, 1), repeat=3)]
    assert len(set(masks)) == 8 and all(sum(s) % 2 == 0 for s in masks)
    print("10: касания", sizes, "определитель", det, "все 8 перестановок чётные")


if __name__ == "__main__":
    check_index()
    check_blowup()
    check_interpolation()
    check_tangencies()
