"""Finite checks for note 34. Python 3.9+, requires verify_rigidity.py.
Run without -O. Conjugacy classes split in A_n are merged for an upper bound.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import lcm, factorial, prod, gcd
from verify_rigidity import G, orders, generated, mul


def minimal_genus():
    table = []
    for a, b, c in combinations_with_replacement(range(2, 8), 3):
        genus = 1 + 1260*(1-Q(1,a)-Q(1,b)-Q(1,c))
        if not (1 < genus <= 136):
            continue
        # The largest order c in this table determines a unique S7 type.
        assert c in (4, 5, 6, 7)
        z = next(z for z in G if orders[z] == c)
        maximum = max((generated(x, z) for x in G
                       if orders[x] == a and orders[mul(x,z)] == b), default=0)
        table.append((int(genus), maximum))
        print((a,b,c), genus, maximum)
    assert sorted(table) == [(31,168),(64,360),(106,120),(106,360),(127,360),(136,2520)]


def partitions(n, least=1):
    if n == 0:
        yield ()
    for i in range(least, n+1):
        for suffix in partitions(n-i, i):
            yield (i,*suffix)


def power(p, i):
    return tuple(sorted(sum([[n//gcd(i,n)]*gcd(i,n) for n in p], [])))


def centralizer(p, alternating):
    a = prod(k**v * factorial(v) for k,v in Counter(p).items())
    if alternating and (len(p) != len(set(p)) or any(k % 2 == 0 for k in p)):
        a //= 2
    return a


def bounds(n, alternating, expected):
    size = factorial(n)//(1+alternating)
    types = [p for p in partitions(n) if max(p)>1
             and (not alternating or (n-len(p)) % 2 == 0)]
    orders_possible = sorted(set(lcm(*p) for p in types))

    def weight(p, q):
        return Q(sum(centralizer(power(p,i), alternating)
                     for i in range(1, lcm(*p)) for j in range(1, lcm(*q))
                     if power(p,i) == power(q,j)), lcm(*q))

    w = {(p,e): max(weight(p,q) for q in types if lcm(*q)==e)
         for e in orders_possible for p in types}
    margins = []
    for k in (3,4):
        for s in combinations_with_replacement(orders_possible,k):
            genus = 1+Q(size,2)*(k-2-sum(Q(1,a) for a in s))
            if not (136 <= genus <= 270 and genus.denominator == 1):
                continue
            upper = max(sum(w[p,e] for e in s)-2*lcm(*p)+2 for p in types)
            margins.append(2*genus-upper)
    print("A" if alternating else "S", n, "signatures", len(margins),
          "minimum margin", min(margins))
    assert (len(margins),min(margins)) == expected


if __name__ == "__main__":
    minimal_genus()
    bounds(7,True,(10,246))
    bounds(7,False,(5,108))
    bounds(8,True,(1,204))
