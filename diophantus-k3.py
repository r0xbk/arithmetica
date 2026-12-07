#!/usr/bin/env python3
"""Companion to diophantus-k3.typ: an independent machine check (sympy, exact
arithmetic) of the singularities of the projective closures of (32) and (35)
in the preprint 'Diophantus revisited' (arXiv:1509.06138), sections 5-6.

S5 : xy+xz+yz = u^2, xy+xz = v^2, xy+yz = w^2   in P^5 (x:y:z:u:v:w)
S6 : x^3 + y z^2 = u^3, x z + y^2 = v^2          in P^4 (x:y:u:v:z)

Needs sympy.  Run from the repository root:
    python3 diophantus-k3.py > results/diophantus-k3.txt
(about a minute).
"""
from itertools import combinations
from sympy import (Integer, symbols, Matrix, groebner, expand, solve, I, simplify,
                   discriminant, Poly, factor)


def minors(J, k):
    rows, cols = J.shape
    return [J.extract(list(r), list(c)).det()
            for r in combinations(range(rows), k)
            for c in combinations(range(cols), k)]


def singular_points(eqs, gens):
    """All points of V(eqs) in P^n where the Jacobian has rank < len(eqs),
    found chart by chart; also checks each chart's locus is 0-dimensional."""
    J = Matrix([[e.diff(g) for g in gens] for e in eqs])
    ms = minors(J, len(eqs))
    pts = set()
    for i, g in enumerate(gens):
        others = [h for h in gens if h != g]
        ideal = [expand(p.subs(g, 1)) for p in list(eqs) + ms]
        ideal = [p for p in ideal if p != 0]
        G = groebner(ideal, *others, order='lex')
        if list(G.exprs) == [1]:
            print(f"   chart {g}=1: no singular points")
            continue
        assert G.is_zero_dimensional, f"chart {g}=1: not zero-dimensional"
        for s in solve(list(G.exprs), others, dict=True):
            P = tuple(simplify(s.get(h, h)) if h != g else Integer(1) for h in gens)
            # normalise: divide by first nonzero coordinate
            lead = next(c for c in P if c != 0)
            pts.add(tuple(simplify(c / lead) for c in P))
    return sorted(pts, key=str)


def tjurina_total(f, gens):
    G = groebner([f] + [f.diff(g) for g in gens], *gens, order='grevlex')
    assert G.is_zero_dimensional
    # count standard monomials
    lead = [Poly(p, *gens).monoms(order='grevlex')[0] for p in G.exprs]
    def std(m):
        return not any(all(m[k] >= l[k] for k in range(len(gens))) for l in lead)
    # zero-dimensional: each variable has a pure power among the leading
    # monomials, and its exponent bounds that variable in every standard monomial
    bound = [min(l[k] for l in lead
                 if all(l[j] == 0 for j in range(len(gens)) if j != k))
             for k in range(len(gens))]
    from itertools import product
    return sum(1 for m in product(*(range(b) for b in bound)) if std(m))


def hessian_rank(f, gens, pt):
    H = Matrix([[f.diff(a).diff(b) for b in gens] for a in gens])
    return H.subs(dict(zip(gens, pt))).rank()


print("=== Surface (32), three quadrics in P^5 ===")
x, y, z, u, v, w = symbols('x y z u v w')
Q1 = x*y + x*z + y*z - u**2
Q2 = x*y + x*z - v**2
Q3 = x*y + y*z - w**2
sp = singular_points([Q1, Q2, Q3], [x, y, z, u, v, w])
print(len(sp), "singular points (x:y:z:u:v:w):")
for P in sp:
    print("  ", P)

# chart y = 1: z = u^2 - v^2, x = w^2 - z eliminate x, z globally
f_y = (w**2 - u**2 + v**2)*(1 + u**2 - v**2) - v**2
sub = {z: u**2 - v**2, x: w**2 - u**2 + v**2}
red = [expand(q.subs(y, 1).subs(sub)) for q in (Q1, Q2, Q3)]
print("chart y=1, residues of Q1,Q2,Q3 after elimination:", red,
      " check Q1 = Q2 = f_y:", expand(red[0] - f_y), expand(red[1] - f_y))
# chart x = 1: y = w^2-u^2+v^2, z = u^2-w^2
f_x = (w**2 - u**2 + v**2)*(u**2 - w**2) - u**2 + v**2
sub = {y: w**2 - u**2 + v**2, z: u**2 - w**2}
red = [expand(q.subs(x, 1).subs(sub)) for q in (Q1, Q2, Q3)]
print("chart x=1, residues:", red, " check Q1 = f_x:", expand(red[0] - f_x))

for name, f in (("y=1", f_y), ("x=1", f_x)):
    print(f"chart {name}: total Tjurina number =", tjurina_total(f, [u, v, w]))
    crit = solve([f, f.diff(u), f.diff(v), f.diff(w)], [u, v, w], dict=True)
    for s in crit:
        pt = (s[u], s[v], s[w])
        print("    sing pt (u,v,w) =", pt, " Hessian rank", hessian_rank(f, [u, v, w], pt))
    if name == "x=1":
        print("    f(0,0,w) =", factor(f.subs({u: 0, v: 0})))
    else:
        print("    f(0,v,0) =", factor(f.subs({u: 0, w: 0})))

# e_z = origin of the affine chart z=1: Q2, Q3 smooth there with dQ2 = dx, dQ3 = dy,
# so X is a hypersurface in V = {Q2 = Q3 = 0}, coordinates (u, v, w).
# Solve x, y as power series in v, w to order 4 and restrict Q1 - Q2 - Q3.
X_, Y_ = v**2, w**2
for _ in range(3):  # fixed point iteration x = v^2/(1+y), y = w^2/(1+x)
    X_, Y_ = expand(v**2*(1 - Y_ + Y_**2)), expand(w**2*(1 - X_ + X_**2))
h = expand((Q1 - Q2 - Q3).subs(z, 1).subs({x: X_, y: Y_}))
quad = sum(t for t in h.as_ordered_terms() if Poly(t, u, v, w).total_degree() == 2)
print("e_z: quadratic part of local equation:", quad, "-> nondegenerate, A1")

print()
print("=== Surface (35), cubic and quadric in P^4 ===")
x, y, u, v, z = symbols('x y u v z')
F = x**3 + y*z**2 - u**3
G = x*z + y**2 - v**2
sp = singular_points([F, G], [x, y, u, v, z])
print(len(sp), "singular points (x:y:u:v:z):")
for P in sp:
    print("  ", P)
# chart y = 1: F = x^3 + z^2 - u^3 does not involve v, and dG/dv = -2v != 0 at
# v = +-1, so (x,u,z) are local coordinates on X and X is locally {F = 0}.
f6 = (x**3 + y*z**2 - u**3).subs(y, 1)
print("local equation:", f6, "; Milnor number =", tjurina_total(f6, [x, u, z]),
      "; Hessian rank at 0 =", hessian_rank(f6, [x, u, z], (0, 0, 0)))
t = symbols('t')
print("cubic part in (x,u): x^3 - u^3, discriminant of t^3 - 1 =",
      discriminant(t**3 - 1, t), "(nonzero -> three distinct lines -> D4)")
