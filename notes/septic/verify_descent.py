"""Проверки к 50–53. Python 3.9+ и SymPy. Запускать без -O."""
from fractions import Fraction
from itertools import combinations, product
from math import gcd

from sympy import Matrix, Rational, discriminant, expand, rem, symbols


def check_pencil():
    a, b, c, d, p, q, r, s, e, t = symbols("a b c d p q r s e t")
    A = Matrix([[a,b],[c,d]])
    u, v = Matrix([p,q]), Matrix([r,s])
    M = Matrix.diag(1,1,0) + t*Matrix([[a,b,p],[c,d,q],[r,s,e]])
    expected = t*e*(Matrix.eye(2)+t*A).det()-t**2*(v.dot(u)+t*v.dot((A.trace()*Matrix.eye(2)-A)*u))
    assert expand(M.det()-expected) == 0
    print("Pencil, determinant: OK")


def check_jacobian():
    v = symbols("v:4")
    M = Matrix([[x**i for x in v] for i in [1,2,3,0]])
    assert expand(M.det()+prod_list([y-x for x,y in combinations(v,2)])) == 0
    print("Weighted moment system, reduced determinant: OK")


def prod_list(elements):
    r = 1
    for a in elements:
        r *= a
    return r


def compose(a,b):
    return tuple(a[i] for i in b)


def branch_cycles():
    # Нумерация с нуля. Чёрные вершины над 0 и белые над отрицательным значением.
    a = (1,2,3,0,5,4,6)
    b = (4,1,2,3,0,6,5)
    unit = tuple(range(7))
    def order(g):
        h = unit
        for i in range(1,8):
            h = compose(g,h)
            if h == unit:
                return i
        raise AssertionError
    assert (order(a),order(b),order(compose(a,b))) == (4,2,7)
    G = {unit}
    todo = [unit]
    while todo:
        g = todo.pop()
        for h in (a,b):
            k = compose(g,h)
            if k not in G:
                G.add(k)
                todo.append(k)
    assert len(G) == 2520
    genus = 1+1260*(1-sum(Fraction(1,i) for i in (2,4,7)))
    assert genus == 136
    print("Orders 4,2,7. Group order",len(G),"genus",genus)


def shabat():
    x,l = symbols("x l")
    f = x**4*(x-1)**2*(x-l)
    q = 7*x**2-(6*l+5)*x+4*l
    assert expand(f.diff(x)-x**3*(x-1)*q)==0
    P = 27*l*l-18*l-25
    assert expand(P.subs(l,Rational(1,3)+2*21**Rational(1,2)/9)) == 0
    r = rem(f,q,x)
    assert expand(r.coeff(x)+4*(2*l*l+l+1)*P*discriminant(q,x)/7**6)==0
    assert rem(r.coeff(x),P,l) == 0
    assert rem(r.subs(x,0),P,l) != 0
    print("Degree-seven polynomial, equal critical values: OK")


def multiplicities(weights,e):
    return [sum(x%e==i for x in weights) for i in range(e)]


def bundle():
    # Две половины третьей внешней степени. При 7 выбираем одну из них.
    eig = {}
    for e, v in [(2,[0,0,0,0,1,1]),(4,[0,0,1,2,2,3])]:
        total = multiplicities([sum(a) for a in combinations(v,3)], e)
        assert all(m%2 == 0 for m in total)
        eig[e]=[m//2 for m in total]
    signed = [sum(i*b for i,b in enumerate(s,1))
              for s in product((1,-1),repeat=3) if prod_list(s)==-1]
    eig[7] = multiplicities(list(range(1,7))+signed,7)
    assert eig == {2:[4,6], 4:[2,3,2,3], 7:[1,2,2,1,2,1,1]}
    weights = {2:1,4:1,7:2}
    h = sum(k*(2520//e) for e,k in weights.items())-2520
    assert gcd(1260,630,360)==h==90
    losses = [sum(((k-j)%e)*n for j,n in enumerate(eig[e])) for e,k in weights.items()]
    assert losses == [4,14,27]
    degree = (10*h - sum(2520//e*w for e,w in zip(weights,losses)))/Fraction(2520)
    assert degree==-9 and 10+degree==1
    print("Bundle degree",h,"local lengths",losses,"degree downstairs",degree,"Euler characteristic",10+degree)


def low_genus():
    from itertools import permutations, combinations_with_replacement
    unit = tuple(range(7))
    def cyc(g):
        lengths = []
        used = set()
        for i in unit:
            if i not in used:
                n = len(used)
                while i not in used:
                    used.add(i)
                    i = g[i]
                lengths.append(len(used)-n)
        return tuple(sorted(lengths, reverse=True))
    def representative(parts):
        g=[]
        for n in parts:
            k=len(g)
            g += list(range(k+1,k+n))+[k]
        return tuple(g)
    groups={}
    from math import lcm
    for g in permutations(unit):
        c=cyc(g)
        if len(c)%2:
            groups.setdefault(lcm(*c),[]).append(g)
    def full(a,b):
        seen={unit}
        todo=[unit]
        while todo:
            x=todo.pop()
            for y in [a,b]:
                z=compose(x,y)
                if z not in seen:
                    seen.add(z)
                    todo.append(z)
        return len(seen)==2520
    for orders in combinations_with_replacement(range(2,8),3):
        g=1+1260*(1-sum(Fraction(1,i) for i in orders))
        if not 1<g<136:
            continue
        i,j,k=orders
        ok=False
        for parts in set(map(cyc,groups[i])):
            a=representative(parts)
            for b in groups[j]:
                if lcm(*cyc(compose(a,b)))==k and full(a,b):
                    ok=True
                    break
        print(orders,"genus",g,"generates A7:",ok)
        assert not ok


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    check_pencil()
    check_jacobian()
    shabat()
    branch_cycles()
    bundle()
    low_genus()
