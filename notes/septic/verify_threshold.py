"""Exact finite checks for notes 20–21. Python 3.9+, SymPy, C++17.
Run in the repository with python3 verify_threshold.py (without -O).
No network. Only a temporary directory is written. Peak RAM about 250 MB.
"""
from pathlib import Path
from itertools import product
from tempfile import TemporaryDirectory
import subprocess
import sympy as sp

p = 43
s, t, c, d, x = sp.symbols("s t c d x")
a, b = -2*s**4-9*s**2*t+3*t**2, 5*s**5+19*s**3*t-18*s*t**2
f = x**7+a*x**3+b*x**2+c*x+d
P = x**2+3*s*x+3*(t+s**2)
Q = x**3+s*x**2+t*x-s**3/3-2*s*t
R = sp.expand(Q**3-P*f)
assert sp.degree(R, x) == 3
Delta = sp.Poly(sp.discriminant(f, x), s,t,c,d, domain=sp.ZZ)
delta = sp.Poly(729*sp.discriminant(R, x), s,t,c,d, domain=sp.ZZ)


def input_terms(poly, weight):
    data = []
    for (i,u,j,k), val in poly.terms():
        assert i+2*u+6*j+7*k == weight
        if val % p:
            data.append(f"{u} {j} {k} {int(val) % p}")
    return [str(len(data))]+data


def matrix_indices(w):
    # Columns s^i r^(2a) c^b d^e, modulo s at weight 24 and (s,c) at 28.
    col = []
    for e in range(w//7+1):
        for b0 in range((w-7*e)//6+1):
            for a0 in range((w-7*e-6*b0)//2+1):
                i = w-2*a0-6*b0-7*e
                if w >= 24 and i: continue
                if w == 28 and b0: continue
                col.append((i,a0,b0,e))
    # Row = residue of the exponent vector; use only even r residues.
    residue_weight = 21*42+15*30+36*7-p*w
    rows = []
    for j,k,u in product(range(p),range(p),range(0,p,2)):
        i = residue_weight-6*j-7*k-u
        if 0 <= i < p:
            rows.append((i,u,j,k))
    return rows, col


def rank(rows):
    # Incremental elimination over the prime field.
    basis = {}
    for row in rows:
        v = list(row)
        for i in range(len(v)):
            if not v[i]: continue
            if i not in basis:
                a = pow(v[i],-1,p)
                basis[i] = [a*t0 % p for t0 in v]
                break
            v = [(u-v[i]*z) % p for u,z in zip(v,basis[i])]
    return len(basis)


def check_matrices():
    data = input_terms(delta,30)+input_terms(Delta,42)
    cases = [(23, (23,0,0,0), 57, 56),
             (24, (0,0,4,0), 7, 6),
             (28, (0,0,0,4), 3, 2)]
    for w, *_ in cases:
        rows,cols = matrix_indices(w)
        for i,u,j,k in rows:
            for ii,aa,bb,ee in cols:
                tq,cq,dq = u//2+p*aa,j+p*bb,k+p*ee-36
                assert i+p*ii+2*tq+6*cq+7*dq == 1332
                data.append(f"{tq} {cq} {dq}")
    source = Path(__file__).with_name("threshold_product.cpp").resolve()
    with TemporaryDirectory() as tmp:
        exe = str(Path(tmp)/"product")
        subprocess.run(["g++", "-std=c++17", "-O3", str(source), "-o", exe],
                       check=True)
        ans = subprocess.run([exe], input="\n".join(data)+"\n", text=True,
                             stdout=subprocess.PIPE, check=True).stdout
    values = iter(map(int,ans.split()))
    for w, target, n, expected in cases:
        rows,cols = matrix_indices(w)
        assert len(cols)==n and target in cols
        matrix = [[next(values) for _ in cols] for _ in rows]
        r = rank(matrix)
        unit = [int(x0==target) for x0 in cols]
        assert r == expected == rank(matrix+[unit])
        print(f"w={w}: {sum(any(v) for v in matrix)} nonzero rows, {n} columns,"
              f" rank {r}, same after adjoining {target}")
    assert next(values, None) is None


def check_local():
    z, h = sp.symbols("z h")
    sub = {s:h*s, t:1, x:h*x, c:h**2*c, d:h**3*d}
    f0 = 3*x**3-18*s*x**2+c*x+d
    R0 = (x-2*s)**3-3*f0
    for A, A0 in [(f,f0),(R,R0)]:
        poly = sp.Poly(A.subs(sub,simultaneous=True),h)
        assert poly.nth(3)==sp.expand(A0) and all(poly.nth(i)==0 for i in range(3))
    D0 = sp.discriminant(f0,x)
    d0 = sp.discriminant(R0,x)
    assert sp.factor(D0.subs({s:1,d:0})+12*c**2*(c-27)) == 0
    assert sp.factor(d0.subs({s:1,d:0})+864*(c**3-36*c**2+432*c-5184)) == 0
    assert sp.Poly(d0.subs({s:1,d:0}),c,modulus=p).monic() == sp.Poly(
        (c-9)*(c+6)*(c+10),c,modulus=p)
    for A, const in [(f.diff(x,2),18*z-70), (Q,z+sp.Rational(35,3))]:
        lead = sp.Poly(A.subs({t:1,x:2*s+s**3*z}),s)
        assert all(lead.nth(i)==0 for i in range(3)) and lead.nth(3)==const
    # Exceptional plane: x1=u, x2=v, x3=w, s=(u+v+w)/6.
    u,v,w = sp.symbols("u v w")
    cone = sp.expand(d0.subs({s:(u+v+w)/6,c:3*(u*v+v*w+w*u),d:-3*u*v*w}))
    assert sp.expand(cone.subs({u:u+w,v:v+w})-cone.subs(w,0))==0
    pol = sp.Poly(cone.subs({v:1,w:0}),u)
    assert pol.degree()==6 and pol.nth(0)!=0 and pol.gcd(pol.diff()).degree()==0
    print("Local cubics, reduction at d=0 and six exceptional lines: OK")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("The checks require Python without -O.")
    check_local()
    check_matrices()
