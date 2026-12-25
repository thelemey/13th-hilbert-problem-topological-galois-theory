"""Exact finite checks for note 33. Python 3.9+, no dependencies, no -O."""
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, combinations_with_replacement


identity = tuple(range(7))
sigma = (1, 2, 0, 4, 3, 6, 5)
z = (1, 0, 3, 2, 4, 5, 6)

def mul(x, y):
    return tuple(x[j] for j in y)

def order(x):
    y = x
    for i in range(1, 8):
        if y == identity:
            return i
        y = mul(x, y)
    raise ValueError(x)

def even(x):
    return sum(a > b for i, a in enumerate(x) for b in x[i+1:]) % 2 == 0

def generated(x, y):
    queue = [identity]
    seen = set(queue)
    for a in queue:
        for b in (x, y):
            c = mul(a, b)
            if c not in seen:
                queue.append(c)
                seen.add(c)
    return len(seen)

G = list(filter(even, permutations(identity)))
orders = {g: order(g) for g in G}
assert Counter(orders.values()) == {1:1, 2:105, 3:350, 4:630, 5:504, 6:210, 7:720}
Z = [g for g in G if mul(g, z) == mul(z, g)]
assert len(Z) == 24
assert set(g for g in Z if all(mul(g, h) == mul(h, g) for h in Z)) == {identity, z}
assert any(orders[g] == 6 and mul(mul(g,g),g) != z for g in Z)
assert orders[sigma] == 6

def signatures():
    result = []
    ranks = range(2, 8)
    for a, b in combinations_with_replacement(ranks, 2):
        genus = 1 + 1260*(1-Q(1,a)-Q(1,b)-Q(1,6))
        if 2 <= genus < 211:
            counts = Counter(generated(x, sigma) for x in G
                             if orders[x] == a and orders[mul(x, sigma)] == b)
            assert not counts[2520]
            print((a,b,6), "genus", genus, "orders of generated groups", sorted(counts.items()))
            result.append((a,b,6))
    assert result == [(2,4,6), (2,5,6)]

def bounds():
    for s in range(1,8):
        # A scalar stabilizer must divide m; m/d>=3 for some d>=2 dividing m.
        m = next(j for j in range(6,43) if j % s == 0
                 and any(j % d == 0 and j//d >= 3 for d in range(2,j)))
        bound = 2520//s * (1+(3*m+1)//2)
        assert bound >= 4411 or (s,m,bound) == (6,6,4200)
        print("scalar order",s,"first m",m,"lower bound",bound)
    assert 2520//12 * 21 == 4410
    assert 2520//24 * 105 == 11025
    # For q=8 the effective group has order <=2, so the scalar kernel would have order 6.
    assert 8 % 6 != 0
    assert [d for d in range(2,9) if 8%d == 0 and 8//d>=3] == [2]
    assert 2520//6 * 15 + 1 - 1890 == 4411
    assert 2520//6 * 15 + 1 - 2100 + 210 == 4411

if __name__ == "__main__":
    signatures()
    bounds()
