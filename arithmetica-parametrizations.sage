# Companion to lean/Arithmetica/Parametrizations.lean and lean/Arithmetica/X24Rat.lean (plan item 14 of
# arithmetica-inventory-lean-plan.md): how the explicit rational parametrizations were found, and a check of the
# data that the Lean files use.
# Run from the repository root (SageMath 10.x):
#     sage arithmetica-parametrizations.sage > results/arithmetica-parametrizations-sage.txt
#
# A conic bundle  c1(t) U^2 + c2(t) V^2 + c3(t) W^2 = 0  over the t-line whose standard model has
# delta = 3 essential degenerate fibres is, over the ground field, the plane blown up in four conjugate
# points, fibred by the pencil of conics through them.  To make this explicit:
#   1. find four conjugate sections of the bundle, of the lowest degree, over a biquadratic extension
#      (an ideal of coefficient equations, solved by Groebner bases);
#   2. find the projectivity M(t), defined over the ground field (t), that sends them to the four base
#      points (+-sqrt(A) : +-sqrt(B) : 1) of the pencil; M(t) sigma_g x p_g = 0 is linear in M;
#   3. check that M(t) maps the conic over t to the member s(t) of the pencil, with s of degree 1 in t.
# Lean checks the result (PencilData.ratParam); this file only records where the data come from.
# A conic bundle with delta = 0 has a section; for VI.12/13 (over Q(sqrt(-2))) and IV.7 (over Q(i)) it is
# found the same way, and Lean uses the lines through it (SectionData.ratParam).
# X24 (III.12, III.13, V.27, V.28; Computation 3.15) is instead projected from a line in each fibre of its fibration
# in quartic del Pezzo surfaces (last section).

import itertools

def header(s):
    print()
    print("=" * 100)
    print(s)
    print("=" * 100)

# ---------------------------------------------------------------- step 2: the projectivity
def find_M(K0, A2, sec, base, d):
    """M(t) with entries in K0[t] of degree <= d and M sec(I, R)(t) ~ base(I, R), for the four
    conjugates I -> +-I, R -> +-R, where I^2 = -1 and R^2 = A2.  Returns None if there is none."""
    nunk = 9 * (d + 1)
    P = PolynomialRing(K0, ['m%d' % k for k in range(nunk)] + ['I', 'R', 't'])
    g = P.gens(); I, R, t = g[nunk], g[nunk + 1], g[nunk + 2]
    M = matrix(P, 3, 3, [sum(g[9*k + 3*i + j] * t^k for k in range(d + 1)) for i in range(3) for j in range(3)])
    J = P.ideal([I^2 + 1, R^2 - A2])
    rows = []
    for e1, e2 in itertools.product((1, -1), repeat=2):
        s_ = vector(P, sec(e1*I, e2*R, t)); p_ = vector(P, base(e1*I, e2*R))
        Ms = M * s_
        for f in (Ms[1]*p_[2] - Ms[2]*p_[1], Ms[2]*p_[0] - Ms[0]*p_[2], Ms[0]*p_[1] - Ms[1]*p_[0]):
            coeffs = {}
            for mon, co in J.reduce(f).dict().items():
                lin = [k for k in range(nunk) if mon[k] == 1]
                coeffs.setdefault(mon[nunk:], [K0(0)] * nunk)[lin[0]] += co
            rows += list(coeffs.values())
    ker = matrix(K0, rows).right_kernel()
    if ker.dimension() != 1:
        return None
    sol = ker.basis()[0]
    Rt = PolynomialRing(K0, 't'); tt = Rt.gen()
    return matrix(Rt, 3, 3, [sum(sol[9*k + 3*i + j] * tt^k for k in range(d + 1)) for i in range(3) for j in range(3)])

def pencil_parameter(M, qC, pen0, pen1):
    """The image of the conic qC under M as a member s*pen0 + pen1 of the pencil: returns s."""
    F = M.base_ring().fraction_field()
    Mi = M.change_ring(F).inverse()
    Q = Mi.transpose() * qC.change_ring(F) * Mi
    A = matrix(F, [vector(F, pen0.list()), vector(F, pen1.list())]).transpose()
    try:
        x = A.solve_right(vector(F, Q.list()))
    except ValueError:
        return None
    return x[0] / x[1]

def show_matrix(name, M):
    print(name + " =")
    for r in M.rows():
        print("    [" + ", ".join(str(factor(e)) if e != 0 else "0" for e in r) + "]")

# ---------------------------------------------------------------- step 4: the data of the Lean file
def check_lean(name, ring, cs, ds, M, N, e, lam, mu, rel=None):
    """The identities of PencilData.Valid, for the data as written in Parametrizations.lean
    (rows of M and N; qC = c1 U^2 + c2 V^2 + c3 W^2, qD = d1 x^2 + d2 y^2 + d3 z^2)."""
    U, V, W, X, Y, Z = [ring(v) for v in 'UVWXYZ']
    v = vector(ring, [U, V, W]); w = vector(ring, [X, Y, Z])
    qC = lambda a: cs[0]*a[0]^2 + cs[1]*a[1]^2 + cs[2]*a[2]^2
    qD = lambda a: ds[0]*a[0]^2 + ds[1]*a[1]^2 + ds[2]*a[2]^2
    ok = (N*M == e*identity_matrix(ring, 3) and M*N == e*identity_matrix(ring, 3)
          and qD(M*v) == lam*qC(v) and qC(N*w) == mu*qD(w))
    print("Lean data for %s: N M = M N = e I, qD(M v) = lam qC(v), qC(N w) = mu qD(w):" % name, ok)
    assert ok

# =====================================================================================================
header("VI.14 (Proposition 3.17(d)): the bundle (t^2 + 1) V^2 - 2 t U^2 = (t^3 - t) W^2 over the shape t")
# (arithmetica-rationality.typ, section 7, with U and V divided by t - 1)
L.<z> = CyclotomicField(8)
s2 = z + z^-1; ii = z^2
P.<w0,w1,u0,u1,v0,v1> = L[]
Rt.<t> = P[]
E = (t^2+1)*(v0 + v1*t)^2 - 2*t*(u0 + u1*t + t^2)^2 - (t^3 - t)*(w0 + w1*t)^2
sols = P.ideal(E.coefficients()).variety()
print("sections (U, V, W) with deg W = 1, deg U = 2, deg V <= 1, U monic: %d, over Q(zeta_8) = Q(sqrt 2, i)" % len(sols))
F.<T> = FunctionField(L)
G = L.galois_group()
def sec14(sol):
    return vector(F, [sol[u0] + sol[u1]*T + T^2, sol[v0] + sol[v1]*T, sol[w0] + sol[w1]*T])
def projectivity(src, dst):
    A = matrix(F, [list(v) for v in src[:3]]).transpose()
    B = matrix(F, [list(v) for v in dst[:3]]).transpose()
    a = A.solve_right(src[3]); b = B.solve_right(dst[3])
    return B * diagonal_matrix(F, [b[k]/a[k] for k in range(3)]) * A.inverse()
qC14 = diagonal_matrix(F, [-2*T, T^2+1, -(T^3-T)])
seen = set(); good = []
for sol in sols:
    orbit = [{k: g(v) for k, v in sol.items()} for g in G]
    key = frozenset(str(sorted(o.items())) for o in orbit)
    if key in seen: continue
    seen.add(key)
    M = projectivity([sec14(o) for o in orbit], [vector(F, [g(s2), g(ii), 1]) for g in G])
    Mi = M.inverse(); Q = Mi.transpose() * qC14 * Mi
    s = Q[0,0] / Q[1,1]
    rational = all(c in QQ for i in range(3) for j in range(3)
                   for c in ((M/M[2,2])[i,j].numerator().coefficients() + (M/M[2,2])[i,j].denominator().coefficients()))
    print("  orbit: M(t) defined over Q(t): %s, image diagonal: %s, pencil parameter s(t) = %s"
          % (rational, Q[0,1] == Q[0,2] == Q[1,2] == 0, s))
    if s == (T + 1)/(2*T): good.append(M)
print("%d of %d orbits give s = (t + 1)/(2t), the identification of arithmetica-rationality.typ, Theorem 4" % (len(good), len(seen)))
Rq.<t> = QQ[]
M = good[0] / good[0][0,0]
d = lcm([M[i,j].denominator() for i in range(3) for j in range(3)])
M = matrix(Rq, 3, 3, [Rq(str((M[i,j]*d).numerator()).replace('T', 't')) for i in range(3) for j in range(3)])
M = M / gcd(M.list())
show_matrix("M(t), up to a factor", M)

R6.<t,U,V,W,X,Y,Z> = QQ[]
M14 = matrix(R6, [[2*t*(t-1), 0, -2*t*(t-1)], [2*t, -(t^2+1), t*(t^2-1)], [-2*t, t*(t^2+1), -t*(t^2-1)]])
N14 = matrix(R6, [[t^2-1, 2*t, 2], [0, 2*t, 2*t], [-2, 2*t, 2]])
e14 = 2*t*(t-1)*(t^2+1)
check_lean("VI.14", R6, [-2*t, t^2+1, -(t^3-t)], [1+t, 2*t, -2], M14, N14, e14, -e14, -e14)

# =====================================================================================================
header("IV.32 (Proposition 3.17(a)): the bundle (t + 1) u^2 - (t - 1) v^2 = 2 t (a - t) over the second part t")
K0 = FractionField(PolynomialRing(QQ, 'c')); c = K0.gen()
K1 = FractionField(PolynomialRing(QQ, 'r')); r = K1.gen()
cases = [
    # name, base field, a, R^2, base point (I, R) -> P^2, expected s(t), coefficient of z^2 in pen1
    ("a - 1 = c^2", K0, c^2 + 1, c^2 + 2, lambda I_, R_: [I_, R_, 1], lambda a, T: (T - a)/T, lambda a: a + 1),
    ("-(a + 1) = c^2", K0, -c^2 - 1, c^2 + 2, lambda I_, R_: [I_, R_, 1], lambda a, T: (T - a)/T, lambda a: 1 - a),
    ("a^2 - 1 = c^2, r = a + c", K1, (r^2 + 1)/(2*r), 2*r, lambda I_, R_: [I_, R_, 1],
     lambda a, T: r*(T - 1)/T, lambda a: 2*r),
]
for name, Kb, a, A2, base, s_exp, pz in cases:
    print("--- case %s; pencil s (x^2 + z^2) + (y^2 - %s z^2), s = %s" % (name, pz(a), s_exp(a, polygen(Kb, 't'))))
    P = PolynomialRing(Kb, 'w0,u0,v0,v1,I,R', order='lex'); w0, u0, v0, v1, I, R = P.gens()
    Rt = PolynomialRing(P, 't'); t_ = Rt.gen()
    E = (t_+1)*(u0 + t_)^2 - (t_-1)*(v0 + v1*t_)^2 - 2*t_*(a - t_)*w0^2
    primes = P.ideal(E.coefficients() + [I^2 + 1, R^2 - A2]).minimal_associated_primes()
    print("sections (u0 + t, v0 + v1 t, w0): %d orbits of four" % len(primes))
    Rq = PolynomialRing(Kb, 't'); T = Rq.gen()
    qC = diagonal_matrix(Rq, [T+1, -(T-1), -2*T*(a-T)])
    pen0 = diagonal_matrix(Rq, [1, 0, 1]); pen1 = diagonal_matrix(Rq, [0, 1, -pz(a)])
    found = None; count = 0
    for Qp in primes:
        val = {}
        for gg in Qp.groebner_basis():
            for var in (w0, u0, v0, v1):
                if gg.lm() == var: val[var] = var - gg
        def sec(Iv, Rv, tv, val=val):
            num = lambda var: sum(co * Iv^m.degree(I) * Rv^m.degree(R) for co, m in zip(val[var].coefficients(), val[var].monomials()))
            return [num(u0) + tv, num(v0) + num(v1)*tv, num(w0)]
        Mt = find_M(Kb, A2, sec, base, 1)
        if Mt is not None and pencil_parameter(Mt, qC, pen0, pen1) == s_exp(a, T):
            count += 1
            if found is None: found = Mt / gcd(Mt.list())
    print("%d orbits give a projectivity M(t) of degree 1 in t with the expected s(t)" % count)
    show_matrix("M(t), up to a factor", found)

R7.<c,t,U,V,W,X,Y,Z> = QQ[]
for name, a, M, N, ds, e, lam, mu in [
    ("IV.32, a = c^2 + 1", c^2 + 1,
     matrix(R7, [[t+1, -(t-1), -2*c*t], [-c*(t+1), c*(t-1), -2*(t-(c^2+1))], [t-1, -(t-1), 0]]),
     matrix(R7, [[2*(c^2+1-t), 2*c*t, 2*(c^2+1)*(t-1)], [2*(c^2+1-t), 2*c*t, 2*(c^2+1)*(t+1)], [2*c, 2, 0]]),
     [-(c^2+1) + t, t, -(c^2+1) - t*(c^2+1)], -4*(c^2+1)*(t-1), 2*(c^2+1)*(t-1), 8*(c^2+1)*(t-1)),
    ("IV.32, a = -c^2 - 1", -c^2 - 1,
     matrix(R7, [[t+1, -(t-1), -2*c*t], [-c*(t+1), c*(t-1), -2*(t+c^2+1)], [-(t+1), t+1, 0]]),
     matrix(R7, [[2*(c^2+t+1), -2*c*t, 2*(c^2+1)*(t-1)], [2*(c^2+t+1), -2*c*t, 2*(c^2+1)*(t+1)], [-2*c, -2, 0]]),
     [(c^2+1) + t, t, (c^2+1) - t*(c^2+1)], 4*(c^2+1)*(t+1), 2*(c^2+1)*(t+1), 8*(c^2+1)*(t+1))]:
    check_lean(name, R7, [t+1, -(t-1), -2*t*(a-t)], ds, M, N, e, lam, mu)
R8.<r,t,U,V,W,X,Y,Z> = QQ[]
e3 = 2*r*t - r^2 - 1
check_lean("IV.32, 2ra = r^2 + 1", R8, [r*(t+1), -r*(t-1), -t*(r^2+1-2*r*t)], [-r + t*r, t, -r - t*r],
           matrix(R8, [[r*(t+1), -(r*t-1), 0], [0, 0, r^2+1-2*r*t], [r*t-1, -r*(t-1), 0]]),
           matrix(R8, [[r*t-r, 0, -r*t+1], [r*t-1, 0, -r*t-r], [0, -1, 0]]), e3, e3, e3)

# =====================================================================================================
header("VI.12, VI.13 (Proposition 3.17(c)): a section of 2 t V^2 - (t^2 - 1) U^2 = -t (t^2 - 1)(t^2 - 2t - 1) W^2")
L2.<s> = NumberField(x^2 + 2)
P.<w0,u0,u1,v0,v1,v2> = L2[]
Rt.<t> = P[]
E = 2*t*(v0 + v1*t + v2*t^2)^2 - (t^2-1)*(u0 + u1*t)^2 + t*(t^2-1)*(t^2-2*t-1)*w0^2
sols = P.ideal(E.coefficients() + [w0 - 1]).variety()
print("sections with W = 1, deg U <= 1, deg V <= 2, over Q(s), s^2 = -2:")
for sol in sols:
    print("    U = %s,  V = %s" % (sol[u0] + sol[u1]*polygen(L2, 't'), sol[v0] + sol[v1]*polygen(L2, 't') + sol[v2]*polygen(L2, 't')^2))
Rs.<s,t> = QQ[]
J = Rs.ideal(s^2 + 2)
print("Lean section (U, V) = (s t, s (t^2 - 1)/2) lies on the conic modulo s^2 = -2:",
      J.reduce(2*t*(s*(t^2-1))^2/4 - (t^2-1)*(s*t)^2 + t*(t^2-1)*(t^2-2*t-1)) == 0)

# =====================================================================================================
header("IV.7 (Lemma 3.8): the section (D, Y) = (1, i) of D^2 - 1 = r^3 (Y^2 + 1)")
Ri.<i,rr> = QQ[]
print("on the surface modulo i^2 = -1:", Ri.ideal(i^2 + 1).reduce(1 - 1 - rr^3*(i^2 + 1)) == 0)

# =====================================================================================================
header("X24 (Computation 3.15): projection from the line ell_lambda = Lambda_lambda cap {z = it, w = x, v = y}")
# V.27 with a = 1 in P^6, coordinates (x, y, z, t, u, v, w).  On the plane through ell_lambda in the direction
# (al : be : ga) put z - i t = s al, w - x = s be, v - y = s ga, with (p, q) the coordinates on Lambda_lambda.
Ki.<i> = QuadraticField(-1)
R.<l,al,be,ga,p,q,s> = Ki[]
x = (p + l*q)/2; z = (p - l*q)/2; u = (l*p + q)/2; v = (l*p - q)/2
t = (z - s*al)/i; w = x + s*be; y = v - s*ga
Q1 = x^2 + y^2 + t^2 - u^2; Q2 = y^2 + z^2 + t^2 - v^2; Q3 = z^2 + x^2 + t^2 - w^2
print("Q1 = Q2 on Lambda_lambda:", Q1 == Q2)
print("Q1 and Q3 vanish on ell_lambda (s = 0):", Q1.subs(s=0) == 0 and Q3.subs(s=0) == 0)
L1 = Q1 // s; L3 = Q3 // s
coef = lambda L: vector([L.coefficient({p:1, q:0, s:0}), L.coefficient({p:0, q:1, s:0}), L.coefficient({p:0, q:0, s:1})])
pqs = coef(L1).cross_product(coef(L3))
X = vector([f.subs(p=pqs[0], q=pqs[1], s=pqs[2]) for f in (x, y, z, t, u, v, w)])
X = X / gcd(X.list())
print("the third point of X24 on the plane: degrees in lambda", max(c.degree(l) for c in X),
      "and in (al, be, ga)", max(max(sum(e[1:4]) for e in c.exponents()) for c in X))
print("it lies on X24:", [X[0]^2 + X[1]^2 + X[3]^2 - X[4]^2, X[1]^2 + X[2]^2 + X[3]^2 - X[5]^2,
                          X[2]^2 + X[0]^2 + X[3]^2 - X[6]^2] == [0, 0, 0])
pr = vector([X[2] - i*X[3], X[6] - X[0], X[5] - X[1]])
print("projection back: x - z = lambda (u - v):", X[0] - X[2] == l*(X[4] - X[5]),
      " (z - it : w - x : v - y) = (al : be : ga):", pr.cross_product(vector([al, be, ga])) == 0 and pr != 0)

# The form used in X24Rat.lean: chart al = 1, coordinates (p, q, s) with x = p + lq, z = p - lq, u = lp + q,
# v = lp - q, z - it = s, w - x = ms, v - y = ns; then Q1 = Q2 = s (c1 . v), Q3 = s (c3 . v) (lin_quads).
R2.<j,l,m,n,p,q,s> = QQ[]          # j plays the role of i
J = R2.ideal([j^2 + 1])
dot = lambda a, b: sum(a_*b_ for a_, b_ in zip(a, b))
vv = (p, q, s)
lin = [dot(e, vv) for e in [(1, l, 0), (l, -1, -n), (1, -l, 0), (-j, j*l, j), (l, 1, 0), (l, -1, 0), (1, l, m)]]
c1 = (2 - 2*n*l, 2*n - 2*l, n^2 - 1); c3 = (2 - 2*m, -2*l*(m + 1), -(m^2 + 1))
X_, Y_, Z_, T_, U_, V_, W_ = lin
print("lin_quads:", [J.reduce(e) for e in (X_^2 + Y_^2 + T_^2 - U_^2 - s*dot(c1, vv), Y_^2 + Z_^2 + T_^2 - V_^2 - s*dot(c1, vv),
                                          Z_^2 + X_^2 + T_^2 - W_^2 - s*dot(c3, vv))] == [0, 0, 0])

# Sample points of III.12 over Q(i): (x, y, z, u, v, w) = dehom(isoX24inv(i, 1, pt(l, m, n))), as in III12_ratParam.
def pt(l, m, n):
    c1 = vector(Ki, [2 - 2*n*l, 2*n - 2*l, n^2 - 1]); c3 = vector(Ki, [2 - 2*m, -2*l*(m + 1), -(m^2 + 1)])
    w = c1.cross_product(c3)
    E = [(1, l, 0), (l, -1, -n), (1, -l, 0), (-i, i*l, i), (l, 1, 0), (l, -1, 0), (1, l, m)]
    return w, [vector(Ki, e) * w for e in E]
def isoX24inv(P):
    x, y, z, t, u, v, w = P
    return [(t + u + v + w)/4, (t + u - v - w)/4, (t - u + v - w)/4, (t - u - v + w)/4, i*z/2, i*y/2, i*x/2]
def isoX24(P):
    x, y, z, t, u, v, w = P
    return [-2*i*w, -2*i*v, -2*i*u, x + y + z + t, x + y - z - t, x - y + z - t, x - y - z + t]
def proj(P):
    x, y, z, t, u, v, w = P
    return ((x - z)/(u - v), (w - x)/(z - i*t), (v - y)/(z - i*t))
for (l0, m0, n0) in [(2, 3, 5), (1/2, -1/3, 2)]:
    w0, P = pt(Ki(l0), Ki(m0), Ki(n0))
    Yp = isoX24inv(P); x0, y0, z0, _, u0, v0, ww0 = [c/Yp[3] for c in Yp]
    print("(lambda, m, n) = %s: in chartDom: %s" % ((l0, m0, n0), w0[1] != 0 and w0[2] != 0 and P[3] != 0 and Yp[3] != 0))
    print("    III.12 point:", (x0, y0, z0, u0, v0, ww0))
    print("    III.12 holds:", x0*y0 + z0 == u0^2 and y0*z0 + x0 == v0^2 and z0*x0 + y0 == ww0^2,
          "  projection gives back (lambda, m, n):", proj(isoX24([x0, y0, z0, 1, u0, v0, ww0])) == (l0, m0, n0))
