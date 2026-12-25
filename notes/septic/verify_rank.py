"""Exact signature bound in note 19. Run next to verify.py, Python >= 3.9."""
from fractions import Fraction
from itertools import combinations_with_replacement
from math import lcm

from verify import chars, exterior_squares

# Class order in verify.py. A 7B generator can be omitted from this
# enumeration because the sum over its entire cyclic group is unchanged.
orders = (1, 2, 3, 3, 4, 5, 6, 7, 7)
powers = ((), (1,), (2, 2), (3, 3), (4, 1, 4), (5,)*4,
          (6, 2, 1, 2, 6), (7, 7, 7, 8, 8, 8), (8, 8, 8, 7, 7, 7))
dims = [int(x[0].a) for x in chars]


def cyclic_fixed(row, j):
    idx = (0,) + powers[j]
    assert len(idx) == orders[j]
    assert sum(row[i].b for i in idx) == 0
    v = sum(row[i].a for i in idx)/orders[j]
    assert 0 <= v <= row[0].a and v.denominator == 1
    return int(v)


fixed = [[cyclic_fixed(row, j) for j in range(9)] for row in chars]
assert all(x[7] == x[8] for x in fixed)


def check(q, classes):
    """q = genus of quotient. Return None only for impossible/out-of-range data."""
    n = len(classes)
    cycle = tuple(orders[i] for i in classes)
    g = 1 + 1260*(2*q-2+n) - sum(1260//i for i in cycle)
    if g < 2 or g-q >= 773:
        return None
    h1 = [2*int(j == 0) + (2*q-2+n)*d - sum(fixed[j][i] for i in classes)
          for j, d in enumerate(dims)]
    assert h1[0] == 2*q and h1[2] == h1[3]
    assert sum(a*d for a,d in zip(h1, dims)) == 2*g
    if min(h1) < 0 or any(v % 2 for j,v in enumerate(h1) if j not in (2,3)):
        return None
    support = sum(dims[j] for j in range(1,9) if j != 3 and h1[j])
    index = 2520//lcm(*cycle)
    extra = (index-1).bit_length()
    lower = g-q + extra*support
    return (lower, q, classes, cycle, g, tuple(h1), support, index, extra)


def seventh_root_check():
    """Work in Q[x]/(1+x+...+x^6) in a seven-entry redundant basis."""
    def mult(a,b):
        return [sum(a[i]*b[(k-i) % 7] for i in range(7)) for k in range(7)]

    def equal(a,b):
        return len({x-y for x,y in zip(a,b)}) == 1

    one = [1]+[0]*6
    sqrt_minus_seven = [0,1,1,-1,1,-1,-1]
    assert equal(mult(sqrt_minus_seven, sqrt_minus_seven), [-7]+[0]*6)
    total = [0]*7
    for j in (1,2,4):
        den = one.copy()
        den[j] = -1
        inv = [Fraction(0)]*7
        for n in range(1,7):
            inv[(j*n) % 7] = Fraction(-n,7)
        assert equal(mult(inv,den), one)
        total = [a+b for a,b in zip(total,inv)]
    assert equal([2*x for x in total], [3]+sqrt_minus_seven[1:])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that all assertions are checked.")
    exterior_squares()
    seventh_root_check()
    rows = []
    for q, nlist in [(0, (3,4,5)), (1, (1,))]:
        for n in nlist:
            for c in combinations_with_replacement(range(1,8),n):
                entry = check(q,c)
                if entry is not None:
                    rows.append(entry)
    small = [v for v in rows if v[0] < 773]
    assert small == [(703, 0, (1,4,7), (2,4,7), 136,
                      (0,0,3,3,0,0,2,2,4), 81, 90, 7)]
    assert min(v[0] for v in rows if v not in small) == 811
    print("Nonnegative integral profiles with g-q < 773:", len(rows))
    print("Unique provisional exception:", small[0])
    # The unique 7-branch orbit supplies three fixed points. Lefschetz gives
    # |m_10 - m_10bar| = 1. Both tens occur, hence the support rises by 10.
    assert sorted((a,3-a) for a in range(4) if abs(2*a-3)==1)==[(1,2),(2,1)]
    assert 703 + dims[3]*7 == 773
    print("Refined lower bound: 773 holomorphic forms, 1546 rational classes.")
