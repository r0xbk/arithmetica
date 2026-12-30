# Writes the singularity certificates of results/arithmetica-inventory-types-data.gp as Lean files
# lean/Arithmetica/Cert/Models/<name>.lean, checked by the kernel (plan item 15).
#
#   sage arithmetica-lean-certs.sage [--list] [--max-bytes N] [MODEL ...]
#
# With no models: every model in P^n (the "proj" and "dc" modes) whose strata are of the kinds
# "empty", "points" and "grid", in characteristic 0 and in characteristic p (Cert. J). --max-bytes
# skips models whose data exceed N bytes.
#
# For each stratum x_0 = .. = x_{k-1} = 0, x_k = 1 the data give generators (the substituted
# generators of the singular locus, and x_0, .., x_k), cofactors, and for the strata with points a
# linear form L, an eliminant m(a) and orbits (q(a), point p(a), certificates over Q[a]/q). This
# script rewrites them as exact identities over Z in the generators that Lean computes itself
# (F and the c x c minors of the Jacobian matrix, in the order of List.sublistsLen, with the
# stratum substituted), with explicit quotients by q(a): see lean/Arithmetica/Cert/Strata.lean.
# Every identity is verified here in exact arithmetic before it is written. In characteristic p
# everything is computed over GF(p) and written with integer coefficients in (-p/2, p/2]; the
# identities then hold modulo p, which is what Lean checks. For a "grid" stratum (the data give a
# polynomial in each coordinate that vanishes there) the certificate of the kind "points" is
# computed here (points_cert).
#
# The other kinds (curvecerts, unioncerts, dimcerts, misscerts and the charts of V.3 and V.4) are
# written with the certificate types of lean/Arithmetica/Cert/Loci.lean (gen_curves .. gen_chart).
# For the naive models of IV.20, V.3 and V.4 the Veronese surface in the singular locus is added
# (gen_surface, lean/Arithmetica/Cert/Surface.lean): a basis of the left kernel of the Jacobian
# matrix along it, computed here, replaces the 6 x 6 minors.
import sys, os, time, itertools

ROOT = os.path.dirname(os.path.abspath(sys.argv[0]))
DATA = os.path.join(ROOT, 'results', 'arithmetica-inventory-types-data.gp')
OUT = os.path.join(ROOT, 'lean', 'Arithmetica', 'Cert', 'Models')

pari('VARS0 = [x, y, z, t, u, v, w, p, b, h, s, x1, x2, x3, x4, a, c, d, r, q, o, u1, u2, u3, u4, '
     'u5, u6, v1, v2, v3, v4, al8, be8, ga8, tt8, ss8, s8]')
pari('read("%s")' % DATA)
ev = pari('eval')
TC = pari('typecerts')

def leanname(name):
    s = name.replace('.', '').replace(' ', '_').replace('=', '')
    return s

# ------------------------------------------------------------------ printing Lean expressions
def zz(c):
    """An integer: c itself, or for an element of GF(p) its lift to (-p/2, p/2]."""
    try:
        if c.parent().characteristic() > 0: return ZZ(c.lift_centered())
    except AttributeError:
        pass
    return ZZ(c)

def zpoly(f):
    """A polynomial over GF(p) as one over ZZ with centered coefficients (else f itself)."""
    R = f.parent()
    if R.base_ring().characteristic() == 0: return f
    return R.change_ring(ZZ)({e: zz(c) for e, c in f.dict().items()})

CHUNK = 60   # digits: an integer longer than 80 digits is written as a * 10^60 + b, in chunks

def zlit(c):
    """An integer as a Lean term with lines of at most 100 characters: a numeral, or for more than
    80 digits Horner's form in base 10^60 (evaluated by the kernel)."""
    c = ZZ(c)
    if c.abs().ndigits() <= 80: return str(c)
    ds = str(c.abs()); B = "1" + "0" * CHUNK
    r = len(ds) % CHUNK or CHUNK
    e = ds[:r]
    for i in range(r, len(ds), CHUNK): e = "(%s * %s + %s)" % (e, B, ds[i:i + CHUNK].lstrip('0') or '0')
    return e if c > 0 else "(-%s)" % e

def term(cf, ex, idx):
    fs = []
    for i, k in zip(idx, ex):
        if k == 1: fs.append("(.var %d)" % i)
        elif k > 1: fs.append("(.pow (.var %d) %d)" % (i, k))
    cf = zz(cf)
    if not fs: return "(.num %s)" % zlit(cf) if cf >= 0 else "(.num (%s))" % zlit(cf)
    t = fs[0]
    for f in fs[1:]: t = "(.mul %s %s)" % (t, f)
    if cf == 1: return t
    if cf == -1: return "(.neg %s)" % t
    return "(.mul %s %s)" % ("(.num %s)" % zlit(cf) if cf >= 0 else "(.num (%s))" % zlit(cf), t)

def bal(ts):
    if not ts: return "(.num 0)"
    if len(ts) == 1: return ts[0]
    h = len(ts) // 2
    return "(.add %s %s)" % (bal(ts[:h]), bal(ts[h:]))

def mexpr(p, idx):
    """A polynomial with integer coefficients in a ring whose generators have Lean indices idx."""
    if p == 0: return "(.num 0)"
    return bal([term(c, m.exponents()[0], idx) for c, m in zip(p.coefficients(), p.monomials())])

def uexpr(f):
    """A univariate polynomial with integer coefficients in Horner form, in the variable 0."""
    cs = [zz(c) for c in f.list()]
    if not cs: return "(.num 0)"
    def num(c): return "(.num %s)" % zlit(c) if c >= 0 else "(.num (%s))" % zlit(c)
    e = num(cs[-1])
    for c in reversed(cs[:-1]):
        e = "(.mul (.var 0) %s)" % e
        if c != 0: e = "(.add %s %s)" % (num(c), e)
    return e

def lst(es):
    return "[" + ", ".join(es) + "]"

def wrap(s, ind="  ", width=100, cont=None):
    """Break a long line at spaces (outside `code`) so that no line is longer than width
    characters; continuation lines are indented by cont (default: two more than ind)."""
    if cont is None: cont = ind + "  " if ind.strip() == "" and ind else ind
    toks, cur, inside = [], "", False
    for ch in s:
        if ch == '`': inside = not inside
        if ch == ' ' and not inside: toks.append(cur); cur = ""
        else: cur += ch
    toks.append(cur)
    out, line = [], ind
    for tok in toks:
        if len(line) + len(tok) + 1 > width and line.strip():
            out.append(line.rstrip()); line = cont
        line += tok + ' '
    out.append(line.rstrip())
    if max(len(l) for l in out) > width and not getattr(wrap, 'inner', False):
        # a code span longer than a line: break it at its spaces too
        wrap.inner = True
        try: return wrap(s.replace('`', '\x00'), ind, width, cont).replace('\x00', '`')
        finally: wrap.inner = False
    return "\n".join(out)

def intscale(polys):
    """The least positive integer D with D * p integral for all p."""
    D = 1
    for p in polys:
        if p != 0 and p.parent().base_ring().characteristic() == 0:
            for c in p.coefficients(): D = lcm(D, QQ(c).denominator())
    return D

# ------------------------------------------------------------------ one model
def gen_model(R):
    name = str(R[0]); vnames = [str(v) for v in R[1]]; n = len(vnames)
    assert 'a' not in vnames
    c = int(R[3]); mode = str(R[4])
    pch = int(R[6]); B = QQ if pch == 0 else GF(pch)   # the characteristic, and the prime field
    P = PolynomialRing(B, vnames + ['a'], order='degrevlex')
    X = P.gens()[:n]; A = P.gens()[n]
    U = PolynomialRing(B, 'a'); ua = U.gen()
    def sp(s): return P(str(s))
    def tou(f):  # a polynomial in a only, as an element of B[a]
        f = P(f); assert all(all(e[i] == 0 for i in range(n)) for e in f.exponents()), f
        return U({e[n]: B(cf) for e, cf in f.dict().items()})
    def fromu(f):
        return sum(B(cf) * A^i for i, cf in enumerate(U(f).list()))
    # the model: F scaled to integer coefficients (FZ, written to Lean), and F over B
    PQ = PolynomialRing(QQ, vnames)
    FZ = [PQ(str(f)) for f in R[2]]
    FZ = [f * intscale([f]) for f in FZ]
    F = [P(str(f)) for f in FZ]
    J = matrix(P, [[f.derivative(x) for x in X] for f in F])
    cols = list(reversed(list(itertools.combinations(range(n), c))))
    gens = F + [J.matrix_from_columns(list(cl)).det() for cl in cols]
    N = len(gens)
    idxX = list(range(n)); idxXA = list(range(n + 1))

    def points_cert(k, T):
        """A certificate of the kind "points" for the stratum k, computed here: the stratum has
        finitely many singular points, all defined over B (the grid strata of Cert. J)."""
        assert pch > 0
        Q = PolynomialRing(B, vnames[k + 1:], order='degrevlex'); QX = Q.gens()
        def toP(p): return P(str(p))
        nz = [j for j, t in enumerate(T) if t != 0]
        I = Q.ideal([Q(str(T[j])) for j in nz])
        rad = I.radical()
        assert rad.dimension() == 0, (name, k, 'not finite')
        vals = [[pt[x] for x in QX] for pt in rad.variety()]
        assert len(vals) == rad.vector_space_dimension(), (name, k, 'points not over B')
        # a linear form that separates the points
        cand = sorted(itertools.product(range(-2, 3), repeat=len(QX)),
                      key=lambda v: (sum(abs(t) for t in v), v))
        for cv in cand:
            LQ = sum(B(t) * x for t, x in zip(cv, QX))
            als = [LQ(*v) for v in vals]
            if len(set(als)) == len(als): break
        else:
            raise ValueError((name, k, 'no separating linear form'))
        LP = toP(LQ)
        # the eliminant identity prod (L - alpha)^e = sum c_j T_j, with e as small as possible
        e = 1
        while prod((LQ - al)^e for al in als) not in I: e += 1
        mL = prod((LQ - al)^e for al in als)
        cof = mL.lift(I)
        C = [P(0)] * N
        for j, cf in zip(nz, cof): C[j] = toP(cf)
        assert sum(ci * ti for ci, ti in zip(C, T)) == prod((LP - al)^e for al in als), (name, k)
        st = dict(k=k, L=mexpr(LP, idxX), D=1, cofs=C, orbits=[])
        Jp = T + [LP - A]
        for v, al in zip(vals, als):
            q = ua - al
            Pp = [U(0)] * k + [U(1)] + [U(t) for t in v]
            JQ = Q.ideal(list(I.gens()) + [LQ - al])
            coords = []
            for i, x in enumerate(QX):
                ei = 1
                while (x - v[i])^ei not in JQ: ei += 1
                cf = ((x - v[i])^ei).lift(JQ)
                Cm = [P(0)] * (N + 1)
                for j, t in zip(nz, cf[:-1]): Cm[j] = toP(t)
                Cm[N] = toP(cf[-1]); Rq = toP(cf[-1])   # c (L - al) = c (L - a) + q(a) c
                lhs = (X[k + 1 + i] - B(v[i]))^ei
                assert lhs == sum(cm * t for cm, t in zip(Cm, Jp)) + fromu(q) * Rq, (name, k, i)
                coords.append(dict(e=ei, D=1, cofs=Cm, R=Rq))
            memR = []
            for g in gens:
                assert g(*([fromu(Pp[i]) for i in range(n)] + [A])) == 0, (name, k, 'membership')
                memR.append(U(0))
            st['orbits'].append(dict(q=q, qs=str(zpoly(q)), e=e, dd=1,
                                     pf=[Pp[i] for i in range(k + 1, n)], coords=coords,
                                     memR=memR, deg=1, pt=[str(zpoly(f)) for f in Pp]))
        return st

    strata_lean = []
    for S in R[5]:
        k = int(S[0]) - 1; kind = str(S[2])
        assert kind in ('empty', 'points', 'grid'), kind
        sub = {X[i]: 0 for i in range(k)}; sub[X[k]] = 1
        T = [g.subs(sub) for g in gens]
        if kind == 'grid':
            strata_lean.append(points_cert(k, T))
            continue
        zero = {X[i]: 0 for i in range(k + 1)}
        def Z(p): return P(p).subs(zero)
        dgens = [sp(g) for g in S[1]]
        # map each data generator to (index into T, factor) or None (one of x_0, .., x_k)
        def match(g, Ts):
            for j, t in enumerate(Ts):
                if t != 0 and g * t.lc() == t * g.lc(): return (j, g.lc() / t.lc())
            return None
        dmap = []
        for g in dgens:
            if g == 0 or g in [X[i] for i in range(k + 1)]: dmap.append(None); continue
            mm = match(g, T); assert mm is not None, (name, k, g); dmap.append(mm)
        def tocofs(dcofs):
            C = [P(0)] * N
            for cf, mm in zip(dcofs, dmap):
                if mm is not None: C[mm[0]] += Z(cf) * mm[1]
            return C
        if kind == 'empty':
            C = tocofs([sp(x) for x in S[3]])
            assert sum(ci * ti for ci, ti in zip(C, T)) == 1, (name, k)
            D = intscale(C)
            strata_lean.append(dict(k=k, L="(.num 0)", D=D, cofs=[D * ci for ci in C], orbits=[]))
            continue
        L = sp(ev(S[3][0])); m = sp(ev(S[3][1])); mc = [sp(x) for x in ev(S[3][2])]
        assert Z(L) == L and L.degree() <= 1 and L.constant_coefficient() == 0
        assert intscale([L]) == 1
        mu = tou(m)
        orbits = []
        fac = dict((f.monic(), e) for f, e in mu.factor())
        for o in S[4]:
            q = tou(sp(ev(o[0])))
            if pch:
                qi = q.monic()
            else:
                qi = q * intscale([fromu(q)]); qi = qi / gcd(qi.coefficients())
                qi = qi * sign(qi.leading_coefficient())
            assert q.monic() in fac, (name, k, q)
            orbits.append(dict(q=qi, e=fac[q.monic()], o=o))
        assert len(orbits) == len(fac)
        prodq = prod(fromu(od['q']).subs({A: L})^od['e'] for od in orbits)
        lam = prod(od['q']^od['e'] for od in orbits) / mu
        lam = B(lam)  # the product of the q's is lam * m
        C = [lam * ci for ci in tocofs(mc)]
        assert sum(ci * ti for ci, ti in zip(C, T)) == prodq, (name, k, 'eliminant')
        D = intscale(C)
        st = dict(k=k, L=mexpr(L, idxX), D=D, cofs=[D * ci for ci in C], orbits=[])
        Jp = T + [L - A]
        for od in orbits:
            o = od['o']; q = od['q']; qa = fromu(q)
            if q.degree() == 1:
                Kf = B; root = -q[0] / q[1]
                def toK(p): return PolynomialRing(B, vnames)(P(p).subs({A: root}))
                def liftK(lmb): return P(B(lmb))
            else:
                if pch: Kf = GF(pch^q.degree(), 'al', modulus=q.monic())
                else: Kf = NumberField(q, 'al')
                al = Kf.gen()
                RK = PolynomialRing(Kf, vnames)
                def toK(p, RK=RK, al=al):
                    p = P(p)
                    return sum(cf * al^ex[n] * prod(RK.gen(i)^ex[i] for i in range(n))
                               for ex, cf in p.dict().items())
                def liftK(lmb): return fromu(U(list(lmb.polynomial())))
            pts = [U(0)] * n
            for i in range(k + 1, n):
                pts[i] = tou(sp(ev(o[1][i])))
            dd = 1
            for i in range(k + 1, n):
                dd = lcm(dd, intscale([fromu(pts[i])]))
            Pp = [U(0)] * k + [U(dd)] + [dd * pts[i] for i in range(k + 1, n)]
            # the data's generators JS for the coordinate certificates
            JS = [sp(x) for x in (ev(o[3]) if len(o[2]) else [])]
            JK = [toK(t) for t in Jp]
            jsmap = []
            for g in JS:
                if g == 0 or g in [X[i] for i in range(k + 1)]:
                    jsmap.append(None); continue
                gk = toK(g); found = None
                for j, t in enumerate(JK):
                    if t != 0 and gk * t.lc() == t * gk.lc():
                        found = (j, liftK(gk.lc() / t.lc())); break
                assert found is not None, (name, k, 'JS', g)
                jsmap.append(found)
            coords = []
            for i in range(k + 1, n):
                e, cofs = o[2][i - k - 1]; e = int(e); cofs = [sp(x) for x in ev(cofs)]
                Cm = [P(0)] * (N + 1)
                for cf, mm in zip(cofs, jsmap):
                    if mm is not None: Cm[mm[0]] += Z(cf) * mm[1]
                lhs = (dd * X[i] - fromu(Pp[i]))^e
                Tq = lhs - dd^e * sum(cm * t for cm, t in zip(Cm, Jp))
                Rq, rem = Tq.quo_rem(qa)
                assert rem == 0, (name, k, 'coordinate', i)
                assert lhs == dd^e * sum(cm * t for cm, t in zip(Cm, Jp)) + qa * Rq
                Di = intscale([dd^e * cm for cm in Cm] + [Rq])
                coords.append(dict(e=e, D=Di, cofs=[Di * dd^e * cm for cm in Cm], R=Di * Rq))
            memR = []
            for g in gens:
                val = g(*([fromu(Pp[i]) for i in range(n)] + [A]))
                vu = tou(val)
                Rg, rem = vu.quo_rem(q)
                assert rem == 0, (name, k, 'membership')
                assert pch or all(cf in ZZ for cf in Rg.list()), (name, k, 'membership not integral')
                memR.append(Rg)
            st['orbits'].append(dict(q=q, qs=str(zpoly(q)), e=od['e'], dd=dd,
                                     pf=[Pp[i] for i in range(k + 1, n)], coords=coords,
                                     memR=memR, deg=q.degree(), pt=[str(zpoly(f)) for f in Pp]))
        strata_lean.append(st)
    return dict(name=name, lname=leanname(name), vnames=vnames, n=n, c=c, F=FZ, mode=mode,
                strata=strata_lean, idxX=idxX, idxXA=idxXA, P=P, p=pch)

# ------------------------------------------------------------------ writing the Lean file
# what a model is, where the name alone does not say it (see arithmetica-inventory.typ)
REMARKS = {
    'V.8': 'This is the `(2,2,2)` model of the "+"-only variant of V.8 (§ "Fano threefolds of '
           'degree 8" of the article).',
    'II.34 cone': 'This is the surface `S` cut out by the initial forms at the point '
                  '`(0 : 0 : 0 : 1 : 0 : 0 : 0)` of the `(2,2,2)` model of II.34, whose cone is the '
                  'tangent cone there (Cert. D).',
}
for _m, _p in (('V.1 a=12', 11), ('III.17', 11), ('V.1 a=12', 5), ('III.17', 5)):
    REMARKS['%s mod %d' % (_m, _p)] = ('This is the model of %s reduced modulo %d (Cert. J); the article uses '
                                       'it in Computation 3.12.' % (_m.replace(' a=12', ' (`a = 12`)'), _p))
for _m in ('II.35', 'III.1', 'V.8'):
    REMARKS[_m + ' cone'] = REMARKS['II.34 cone'].replace('II.34', _m + (' ("+"-only variant)' if _m == 'V.8' else ''))

# the kernel's evaluation of a large identity takes more than the default heartbeats
HB = "set_option maxHeartbeats 0 in\n-- the kernel evaluates the identities: no heartbeat limit"
HBD = "set_option maxHeartbeats 0 in\n-- a large definition: no heartbeat limit for elaborating it"

def write_model(Mo, path):
    n = Mo['n']; ln = Mo['lname']; P = Mo['P']
    vn = Mo['vnames']
    chs = "characteristic %d" % Mo['p']
    # the hypothesis on the field, and the characteristic passed to the general theorems
    chyp = "[CharP K %d]" % Mo['p'] if Mo['p'] else "[CharZero K]"
    L = []
    w = L.append
    w("import Arithmetica.Cert.Strata\n")
    w("/-!")
    w("# The singular points of %s (generated)\n" % Mo['name'])
    eqs = ", ".join("`%s = 0`" % str(f) for f in Mo['F'])
    w(wrap("The model %s in `ℙ^%d` with coordinates `(%s)` = `(x₀, …, x_%d)`." % (eqs, n - 1, ", ".join(vn), n - 1), ""))
    if Mo['name'] in REMARKS:
        w(wrap(REMARKS[Mo['name']], ""))
    if Mo['mode'] == 'dc':
        w(wrap("(The branch curve of the double cover: the double cover is singular exactly over the "
               "singular points of this curve.)", ""))
    w("")
    smooth = all(not st['orbits'] for st in Mo['strata'])
    w(wrap("Generated by `arithmetica-lean-certs.sage` from `results/arithmetica-inventory-types-data.gp`; "
           "the kernel checks every identity (`decide +kernel`)%s, and %s over every field of %s." % (
               " modulo %d" % Mo['p'] if Mo['p'] else "",
               "`smooth` says that there are no singular points" if smooth else
               "`sing_iff` lists the singular points", chs), ""))
    w("-/\n")
    w("open Lean.Grind.CommRing\n")
    w("set_option maxRecDepth 100000\n")
    w("namespace Arithmetica.Cert.%s\n" % ln)
    w("/-- The model %s. -/" % Mo['name'])
    w("noncomputable def M : Model where")
    w("  n := %d" % n)
    w(wrap("F := %s" % lst([mexpr(f, Mo['idxX']) for f in Mo['F']]), "  "))
    if Mo['p']: w("  p := %d" % Mo['p'])
    w("")
    w(HB)
    w("/-- The generators of the singular locus of %s are homogeneous, in `x₀, …, x_%d`. -/" % (Mo['name'], n - 1))
    w("theorem M_ok : M.ok = true := by decide +kernel\n")
    names = []
    for st in Mo['strata']:
        k = st['k']; s = "S%d" % k; names.append(s)
        w(HBD)
        w("/-- The cofactors of the eliminant identity on the stratum %d of %s. -/" % (k, Mo['name']))
        w("noncomputable def %s_cofs : List Expr :=" % s)
        w(wrap(lst([mexpr(cf, Mo['idxX']) for cf in st['cofs']]), "  "))
        w("")
        onames = []
        for j, od in enumerate(st['orbits']):
            on = "%s_o%d" % (s, j); onames.append(on)
            w(HBD)
            w(wrap("/-- Orbit %d on the stratum %d of %s: `q = %s`. -/" % (j, k, Mo['name'], od['qs']), ""))
            w("noncomputable def %s : Orbit where" % on)
            w(wrap("q := %s" % uexpr(od['q']), "  "))
            w("  e := %d" % od['e'])
            w("  dd := %s" % zlit(od['dd']))
            w(wrap("pf := %s" % lst([uexpr(f) for f in od['pf']]), "  "))
            w(wrap("coords := %s" % lst(["⟨%d, %s, %s, %s⟩" % (cc['e'], zlit(cc['D']),
                lst([mexpr(cf, Mo['idxXA']) for cf in cc['cofs']]), mexpr(cc['R'], Mo['idxXA']))
                for cc in od['coords']]), "  "))
            w(wrap("memR := %s" % lst([uexpr(r) for r in od['memR']]), "  "))
            w("")
        w("/-- The certificate for the stratum %d of %s. -/" % (k, Mo['name']))
        w("noncomputable def %s : StratumCert where" % s)
        w("  k := %d" % k)
        w(wrap("L := %s" % st['L'], "  "))
        w("  D := %s" % zlit(st['D']))
        w("  cofs := %s_cofs" % s)
        w("  orbits := %s" % lst(onames))
        w("")
        w(HB)
        w("/-- The eliminant identity on the stratum %d of %s. -/" % (k, Mo['name']))
        w("theorem %s_elim : %s.elimOk M = true := by decide +kernel\n" % (s, s))
        for on in onames:
            w(HB)
            w("/-- The identities of the orbit `%s` of %s. -/" % (on, Mo['name']))
            w("theorem %s_ok : %s.orbitOk M %s = true := by decide +kernel\n" % (on, s, on))
        w("/-- All orbits on the stratum %d of %s check. -/" % (k, Mo['name']))
        w("theorem %s_orbits : ∀ o ∈ %s.orbits, %s.orbitOk M o = true := by" % (s, s, s))
        if onames:
            w("  intro o ho")
            w(wrap("have h : %s.orbits = %s := rfl" % (s, lst(onames)), "  ", cont="      "))
            w("  rw [h] at ho")
            w("  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho")
            w(wrap("rcases ho with %s" % " | ".join(["rfl"] * len(onames)), "  ", cont="    "))
            for on in onames:
                w("  · exact %s_ok" % on)
        else:
            w("  intro o ho")
            w("  rw [show %s.orbits = [] from rfl] at ho" % s)
            w("  simp at ho")
        w("")
    w("/-- The certificates of %s, one for each stratum. -/" % Mo['name'])
    w("noncomputable def certs : List StratumCert := %s\n" % lst(names))
    w(HB)
    w("/-- Every stratum of %s has a certificate. -/" % Mo['name'])
    w("theorem certs_cover : ∀ k < M.n, ∃ C ∈ certs, C.k = k := by decide +kernel\n")
    w("/-- All certificates of %s check. -/" % Mo['name'])
    w("theorem certs_ok : ∀ C ∈ certs, C.elimOk M = true ∧ ∀ o ∈ C.orbits, C.orbitOk M o = true := by")
    w("  intro C hC")
    w("  simp only [certs, List.mem_cons, List.not_mem_nil, or_false] at hC")
    w("  rcases hC with %s" % " | ".join(["rfl"] * len(names)))
    for s in names:
        w("  · exact ⟨%s_elim, %s_orbits⟩" % (s, s))
    w("")
    npts = sum(od['deg'] for st in Mo['strata'] for od in st['orbits'])
    if npts == 0:
        w("/-- **%s is smooth** over every field of %s (`V(F) ⊆ ℙ^%d`): no nonzero" % (Mo['name'], chs, n - 1))
        w("point is singular. -/")
        w("theorem smooth {K : Type*} [Field K] %s {l : List K} (hl : l.length = %d)" % (chyp, n))
        w("    (h0 : ∃ i, ∃ hi : i < l.length, l[i] ≠ 0) : ¬ M.IsSing (ctxOf l) :=")
        w("  Model.not_isSing_of_certs %d rfl M_ok certs certs_cover" % Mo['p'])
        w("    (fun C hC => ⟨(certs_ok C hC).1, by")
        w("      simp only [certs, List.mem_cons, List.not_mem_nil, or_false] at hC")
        w("      rcases hC with %s <;> rfl⟩) hl h0" % " | ".join(["rfl"] * len(names)))
    else:
        lines = []
        for st in Mo['strata']:
            for j, od in enumerate(st['orbits']):
                ln_ = "- `(%s)` with `%s = 0` (`S%d_o%d`)" % (" : ".join(od['pt']), od['qs'], st['k'], j)
                if len(ln_) > 300: ln_ = "- `q = %s` (`S%d_o%d`)" % (od['qs'], st['k'], j)
                if len(ln_) > 300: ln_ = "- an orbit of degree %d (`S%d_o%d`)" % (od['deg'], st['k'], j)
                lines.append(ln_)
        w(wrap("/-- **The singular points of %s** over every field of %s: the nonzero "
               "multiples of the points `P(a)` below, at the roots `a` of `q` (the degrees of the `q` "
               "add up to %d):" % (Mo['name'], chs, npts), ""))
        for ln_ in lines: w(wrap(ln_, "", cont="  "))
        w("-/")
        w("theorem sing_iff {K : Type*} [Field K] %s {l : List K} (hl : l.length = %d)" % (chyp, n))
        w("    (h0 : ∃ i, ∃ hi : i < l.length, l[i] ≠ 0) :")
        w("    M.IsSing (ctxOf l) ↔ ∃ C ∈ certs, ∃ o ∈ C.orbits, ∃ α c : K, c ≠ 0 ∧ ev1 o.q α = 0 ∧")
        w("      ∀ i (hi : i < %d), l[i] = c * ev1 (C.ptE o i) α :=" % n)
        w("  Model.isSing_iff_of_certs %d rfl M_ok certs certs_cover certs_ok hl h0" % Mo['p'])
    w("\nend Arithmetica.Cert.%s" % ln)
    with open(path, 'w') as f:
        f.write("\n".join(L) + "\n")

# ------------------------------------------------------------------ the other kinds of certificates
# Cert. D (curvecerts: singular along curves), IV.22/IV.23 (unioncerts), IV.16/IV.17 (dimcerts),
# the naive models of Part G (misscerts) and the charts of V.3, V.4 (Cert. E): written as the
# structures of lean/Arithmetica/Cert/Loci.lean. Each identity D g^e = sum c_j T_j (a PowCert) is
# verified here before it is written; the data's generators are mapped to the Lean generators T_j
# (F and the minors, in Lean's order, possibly substituted) up to a constant factor.

def model_gens(F, X, c):
    """F and the c x c minors of the Jacobian matrix, in the order of List.sublistsLen."""
    J = matrix(F[0].parent(), [[f.derivative(x) for x in X] for f in F])
    cols = list(reversed(list(itertools.combinations(range(len(X)), c))))
    return F + [J.matrix_from_columns(list(cl)).det() for cl in cols]

def gmatch(g, Ts):
    """(j, f) with g = f * Ts[j], or None."""
    for j, t in enumerate(Ts):
        if t != 0 and g * t.lc() == t * g.lc(): return (j, g.lc() / t.lc())
    return None

def gmap(dgens, Ts, drop=(), where=''):
    """Map the data's generators to the Lean generators Ts: (index, factor), or None for zeros
    and for the generators in drop (the coordinates x_0, .., x_k of a stratum)."""
    out = []
    for g in dgens:
        if g == 0 or g in drop: out.append(None); continue
        mm = gmatch(g, Ts); assert mm is not None, (where, g); out.append(mm)
    return out

def mkpow(lhs, e, dcofs, dm, Ts, Z=None, where=''):
    """The PowCert D lhs^e = sum C_j Ts_j, from the data's cofactors of the generators mapped by dm
    (Z: the substitution x_0 = .. = x_k = 0 in the cofactors of a stratum)."""
    C = [Ts[0].parent()(0)] * len(Ts)
    for cf, mm in zip(dcofs, dm):
        if mm is not None: C[mm[0]] += (Z(cf) if Z else cf) * mm[1]
    assert lhs^e == sum(c * t for c, t in zip(C, Ts)), where
    D = intscale(C)
    return dict(e=e, D=D, cofs=[D * c for c in C])

def mkmem(Ts, srec, scofs, Ps, where=''):
    """For each T in Ts: the PowCert D T = sum c_l P_l (e = 1), from the data's
    srec[j] = sum scofs[j][l] P_l."""
    out = []
    for T in Ts:
        if T == 0: out.append(dict(e=1, D=1, cofs=[])); continue
        mm = gmatch(T, srec); assert mm is not None, (where, T)
        j, f = mm                     # T = f srec[j]
        C = [f * c for c in scofs[j]]
        assert T == sum(c * p for c, p in zip(C, Ps)), where
        D = intscale(C)
        out.append(dict(e=1, D=D, cofs=[D * c for c in C]))
    return out

def intlist(ps):
    """The polynomials scaled to integer coefficients, and the factors."""
    sc = [intscale([p]) for p in ps]
    return [s * p for s, p in zip(sc, ps)], sc

def wpow(pc, idx):
    return "⟨%d, %s, %s⟩" % (pc['e'], zlit(pc['D']), lst([mexpr(c, idx) for c in pc['cofs']]))

def wexprs(ps, idx):
    return lst([mexpr(p, idx) for p in ps])

def pstr(ps):
    return ", ".join(str(p) for p in ps)

def ring_of(R):
    vnames = [str(v) for v in R[1]]
    P = PolynomialRing(QQ, vnames, order='degrevlex')
    return vnames, P, P.gens(), (lambda s: P(str(s)))

def stratum(P, X, k):
    sub = {X[i]: 0 for i in range(k)}; sub[X[k]] = 1
    zero = {X[i]: 0 for i in range(k + 1)}
    return sub, (lambda p: P(p).subs(zero))

def gen_curves(R):
    name = str(R[0]); vnames, P, X, sp = ring_of(R); n = len(X); c = int(R[3])
    F, _ = intlist([sp(f) for f in R[2]])
    gens = model_gens(F, X, c)
    srec = [sp(g) for g in R[4]]
    comps = []
    for Cd in R[5]:
        Pi, sc = intlist([sp(p) for p in Cd[0]])
        scofs = [[sp(x) / s for x, s in zip(row, sc)] for row in Cd[1]]
        comps.append(dict(P=Pi, sc=sc, mem=mkmem(gens, srec, scofs, Pi, (name, 'comp'))))
    G, gs = intlist([sp(g) for g in R[6]])
    strata = []
    for S in R[7]:
        k = int(S[0]) - 1; sub, Z = stratum(P, X, k)
        T = [g.subs(sub) for g in gens]
        dm = gmap([sp(g) for g in S[1]], T, [X[i] for i in range(k + 1)], (name, k))
        strata.append([mkpow(g.subs(sub), int(S[2][j][0]), [gs[j]^int(S[2][j][0]) * sp(x) for x in S[2][j][1]],
                             dm, T, Z, (name, k, j)) for j, g in enumerate(G)])
    assert [int(S[0]) - 1 for S in R[7]] == list(range(n))
    pdat = {tuple(int(t) - 1 for t in Tp[0]): [sp(x) for x in Tp[1]] for Tp in R[8]}
    prods = []
    for tup in itertools.product(*[range(len(cm['P'])) for cm in comps]):
        lhs = prod(comps[i]['P'][t] for i, t in enumerate(tup))
        fac = prod(comps[i]['sc'][t] for i, t in enumerate(tup))
        prods.append(mkpow(lhs, 1, [fac * x / s for x, s in zip(pdat[tup], gs)],
                           [(l, 1) for l in range(len(G))], G, None, (name, 'prod', tup)))
    return dict(kind='curves', name=name, vnames=vnames, n=n, F=F, comps=comps, G=G, strata=strata,
                prods=prods)

def gen_union(R):
    name = str(R[0]); vnames, P, X, sp = ring_of(R); n = len(X); c = int(R[3])
    F, _ = intlist([sp(f) for f in R[2]])
    gens = model_gens(F, X, c)
    srec = [sp(g) for g in R[4]]
    pieces = []
    for pc in R[5]:
        H, hs = intlist([sp(h) for h in pc[0]])
        cms = []
        for Cd in pc[1]:
            Cl, cs = intlist([sp(x) for x in Cd[0]])
            sc = hs + cs
            scofs = [[sp(x) / s for x, s in zip(row, sc)] for row in Cd[1]]
            cms.append(dict(C=Cl, sc=cs, mem=mkmem(gens, srec, scofs, H + Cl, (name, 'comp'))))
        pieces.append(dict(H=H, hs=hs, comps=cms))
    lev = R[6]
    assert len(lev) == 1 + len(pieces)
    def level(Ls, scs, Ts, L):
        dm = gmap([sp(g) for g in L[0]], Ts, (), (name, 'level'))
        pdat = {tuple(int(t) - 1 for t in E[0]): (int(E[1]), [sp(x) for x in E[2]]) for E in L[1]}
        out = []
        for tup in itertools.product(*[range(len(Li)) for Li in Ls]):
            e, cofs = pdat[tup]
            lhs = prod(Ls[i][t] for i, t in enumerate(tup))
            fac = prod(scs[i][t] for i, t in enumerate(tup))
            out.append(mkpow(lhs, e, [fac^e * x for x in cofs], dm, Ts, None, (name, 'level', tup)))
        return out
    lev0 = level([p['H'] for p in pieces], [p['hs'] for p in pieces], gens, lev[0])
    levs = [level([cm['C'] for cm in p['comps']], [cm['sc'] for cm in p['comps']], gens + p['H'], lev[1 + j])
            for j, p in enumerate(pieces)]
    return dict(kind='union', name=name, vnames=vnames, n=n, F=F, pieces=pieces, lev0=lev0, levs=levs)

def gen_dim(R):
    name = str(R[0]); vnames, P, X, sp = ring_of(R); n = len(X); c = int(R[3])
    F, _ = intlist([sp(f) for f in R[2]])
    gens = model_gens(F, X, c)
    srec = [sp(g) for g in R[4]]
    ls, _ = intlist([sp(l) for l in R[5]])
    strata = []
    for S in R[6]:
        k = int(S[0]) - 1; sub, Z = stratum(P, X, k)
        Ts = [g.subs(sub) for g in gens] + [l.subs(sub) for l in ls]
        dm = gmap([sp(g) for g in S[1]], Ts, [X[i] for i in range(k + 1)], (name, k))
        strata.append(mkpow(P(1), 1, [sp(x) for x in S[2]], dm, Ts, Z, (name, k)))
    assert [int(S[0]) - 1 for S in R[6]] == list(range(n))
    Pl, sc = intlist([sp(p) for p in R[7][0]])
    scofs = [[sp(x) / s for x, s in zip(row, sc)] for row in R[7][1]]
    return dict(kind='dim', name=name, vnames=vnames, n=n, F=F, ls=ls, strata=strata, P=Pl,
                pmem=mkmem(gens, srec, scofs, Pl, (name, 'line')))

def gen_miss(R):
    name = str(R[0]); vnames, P, X, sp = ring_of(R); n = len(X)
    Fd = [sp(f) for f in R[2]]; F, _ = intlist(Fd)
    Z = [X.index(sp(z)) for z in R[3]]
    Ts = F + [X[z] for z in Z]
    dm = gmap(Fd + [X[z] for z in Z], Ts, (), name)
    others = [i for i in range(n) if i not in Z]
    assert [int(E[0]) - 1 for E in R[4]] == others
    certs = [mkpow(X[i], int(E[1]), [sp(x) for x in E[2]], dm, Ts, None, (name, i))
             for i, E in zip(others, R[4])]
    Mo = dict(kind='miss', name=name, vnames=vnames, n=n, F=F, Z=Z, certs=certs)
    if name in VERONESE: Mo['surf'] = gen_surface(name, F, X)
    return Mo

# The Veronese surfaces in the singular loci of the naive models, as in surfinsing() of
# arithmetica-inventory-types.gp (there in al8, be8, ga8; here in a, b, c).
VERONESE = {
    'IV.20 naive': 'a^2, b^2, c^2, 0, 0, a*b, a*c, 0, -b*c, 0, 0',
    'V.3 naive': 'a^2, b^2, c^2, 0, 0, 0, 0, a*b, b*c, -c*a',
    'V.4 naive': 'a^2, b^2, c^2, 0, 0, 0, 0, a*b, b*c, -c*a',
}

def gen_surface(name, F, X):
    """The certificate that Sing V(F) contains the surface phi(P^2): F(phi) = 0, a basis of the
    left kernel of J(phi) (denominators cleared), and for each parameter an entry +-x_i^e of one of
    the vectors, so that some vector is nonzero at every point of P^2."""
    Q = PolynomialRing(QQ, 'a,b,c'); A = Q.gens()
    phi = [Q(t) for t in VERONESE[name].split(',')]
    assert len(phi) == len(X)
    for f in F: assert f(*phi) == 0, (name, 'F(phi) != 0', f)
    J = matrix(Q, [[f.derivative(x)(*phi) for x in X] for f in F])
    vecs = []
    for v in matrix(Q.fraction_field(), J).left_kernel().basis():
        d = lcm([e.denominator() for e in v])
        w = [Q(e * d) for e in v]
        g = gcd(w); w = [Q(e / g) for e in w]
        g = gcd([ZZ(c) for e in w for c in e.coefficients()]); w = [e / g for e in w]
        assert vector(Q, w) * J == 0
        vecs.append(w)
    nz = []
    for i, x in enumerate(A):
        hit = [(k, a, e.degree(), int(e.lc())) for k, v in enumerate(vecs) for a, e in enumerate(v)
               if e != 0 and e.lc() in (1, -1) and e == e.lc() * x^e.degree()]
        assert hit, (name, 'no entry +-x^e for parameter', x)
        nz.append(hit[0])
    # the coordinates of phi: 0, the square of a parameter, or +- a product of two
    coords = []
    for p in phi:
        if p == 0: coords.append(None); continue
        assert len(p.monomials()) == 1 and p.lc() in (1, -1) and p.degree() == 2
        ex = p.exponents()[0]
        coords.append((tuple(i for i in range(3) for _ in range(ex[i])), int(p.lc())))
    return dict(phi=phi, vecs=vecs, nz=nz, coords=coords)

def gen_chart(R):
    name = str(R[0]); vnames, P, X, sp = ring_of(R); n = len(X); c = int(R[3])
    assert int(R[6]) == 0
    F, _ = intlist([sp(f) for f in R[2]])
    gens = model_gens(F, X, c)
    mode = R[4]
    Z = [int(i) - 1 for i in mode[0]]
    pieces = [[int(i) - 1 for i in pc] for pc in mode[1]]
    assert len(pieces) == len(R[5]) == 3
    cov = mode[2]
    T0 = gens + [X[z] for z in Z]
    dm = gmap([sp(g) for g in cov[0]], T0, (), (name, 'cover'))
    pdat = {tuple(int(t) - 1 for t in E[0]): (int(E[1]), [sp(x) for x in E[2]]) for E in cov[1]}
    cover = []
    for tup in itertools.product(*[range(len(pc)) for pc in pieces]):
        e, cofs = pdat[tup]
        cover.append(mkpow(prod(X[pieces[i][t]] for i, t in enumerate(tup)), e, cofs, dm, T0, None,
                           (name, 'cover', tup)))
    certs = []
    for pc, S in zip(pieces, R[5]):
        PG = gens + [X[i] for i in Z + pc]
        dmp = gmap([sp(g) for g in S[1]], PG, (), (name, 'piece', pc))
        kind = str(S[2])
        if kind == 'empty':
            certs.append(dict(kind='empty', C=mkpow(P(1), 1, [sp(x) for x in S[3]], dmp, PG, None,
                                                    (name, 'empty', pc))))
            continue
        assert kind == 'grid', kind
        md = [sp(ev(E[0])) for E in S[3]]
        ms, msc = intlist(md)
        for i, m in enumerate(ms):
            assert not m.is_constant() and set(m.variables()) <= {X[i]}, (name, i, m)
        pows = [mkpow(m, int(E[1]), [s^int(E[1]) * sp(x) for x in E[2]], dmp, PG, None, (name, 'grid', i))
                for i, (m, s, E) in enumerate(zip(ms, msc, S[3]))]
        I = P.ideal(ms)
        mem = []
        for T in PG:
            assert T in I, (name, pc, 'a grid point is not singular', T)
            hs = T.lift(I)
            assert T == sum(h * m for h, m in zip(hs, ms))
            D = intscale(hs); mem.append(dict(e=1, D=D, cofs=[D * h for h in hs]))
        certs.append(dict(kind='grid', ms=ms, pows=pows, mem=mem))
    return dict(kind='chart', name=name, vnames=vnames, n=n, F=F, Z=Z, pieces=pieces, cover=cover,
                certs=certs)

# the article's descriptions of the models of these kinds
LREMARKS = {
    'IV.16': 'The threefold of IV.16 in `ℙ^7` (four quadrics; `s` is the square root of the sum).',
    'IV.17': 'The threefold of IV.17 in `ℙ^7` (four quadrics).',
    'IV.22': 'The threefold of IV.22 in `ℙ(1,1,1,1,2)` (coordinates `a, b, c, t` of weight 1, `p` of '
             'weight 2); the statements are about the affine cone.',
    'IV.23': 'The threefold of IV.23 in `ℙ(1,1,1,1,2)` (coordinates `a, b, c, t` of weight 1, `p` of '
             'weight 2); the statements are about the affine cone.',
}

def lheader(Mo, w, what, extra=None, imp="Loci"):
    n = Mo['n']; vn = Mo['vnames']
    w("import Arithmetica.Cert.%s\n" % imp)
    w("/-!")
    w("# %s (generated)\n" % what)
    eqs = ", ".join("`%s = 0`" % str(f) for f in Mo['F'])
    w(wrap("The model %s with coordinates `(%s)` = `(x₀, …, x_%d)`." % (eqs, ", ".join(vn), n - 1), ""))
    if Mo['name'] in LREMARKS: w(wrap(LREMARKS[Mo['name']], ""))
    if extra: w(wrap(extra, ""))
    w("")
    w(wrap("Generated by `arithmetica-lean-certs.sage` from `results/arithmetica-inventory-types-data.gp`; "
           "the kernel checks every identity (`decide +kernel`).", ""))
    w("-/\n")
    w("open Lean.Grind.CommRing\n")
    w("set_option maxRecDepth 100000\n")
    w("namespace Arithmetica.Cert.%s\n" % leanname(Mo['name']))

def lmodel(Mo, w):
    w("/-- The model %s. -/" % Mo['name'])
    w("noncomputable def M : Model where")
    w("  n := %d" % Mo['n'])
    w(wrap("F := %s" % wexprs(Mo['F'], list(range(Mo['n']))), "  "))
    w("")

def write_surface(Mo, sf, w):
    """The Veronese surface of a naive model: M, the point pt, the certificate S and the theorems
    sing_surface and pt_inj. Returns the names of the main theorems."""
    nm = Mo['name'].replace(' naive', ''); pidx = [0, 1, 2]; P3 = "abc"
    def mon(ix): return " * ".join(P3[i] for i in sorted(set(ix))) if len(set(ix)) == 2 else "%s ^ 2" % P3[ix[0]]
    ptc = ["0" if c is None else (mon(c[0]) if c[1] == 1 else "-(%s)" % mon(c[0])) for c in sf['coords']]
    w("")
    w("/-- The naive model of %s as a `Model` (the equations of `C`). -/" % nm)
    w("noncomputable def M : Model where")
    w("  n := C.n")
    w("  F := C.F")
    w("")
    w("/-- The point `φ(a, b, c)` of the Veronese surface. -/")
    w("def pt {K : Type*} [CommRing K] (a b c : K) : List K :=")
    w(wrap(lst(ptc), "  "))
    w("")
    w(HBD)
    w(wrap("/-- The certificate that the singular locus of the naive model of %s contains the Veronese "
           "surface. -/" % nm, ""))
    w("noncomputable def S : SurfCert where")
    w("  m := 3")
    w(wrap("phi := %s" % wexprs(sf['phi'], pidx), "  "))
    w(wrap("vecs := %s" % lst([wexprs(v, pidx) for v in sf['vecs']]), "  "))
    w("  nz := %s" % lst(["(%d, %d, %d, %d)" % q for q in sf['nz']]))
    w("")
    w(HB)
    w("/-- The surface certificate checks. -/")
    w("theorem S_ok : S.ok M = true := by decide +kernel\n")
    w(wrap("/-- **The naive model of %s is singular along the Veronese surface**, over every field: for "
           "`(a, b, c) ≠ 0`, the point `pt a b c` is a singular point. -/" % nm, ""))
    w("theorem sing_surface {K : Type*} [Field K] (a b c : K) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :")
    w("    M.IsSingDet (ctxOf (pt a b c)) := by")
    w("  have := S.isSingDet S_ok (l := [a, b, c]) rfl (by")
    w("    rcases h with h | h | h")
    w("    exacts [⟨0, by simp, h⟩, ⟨1, by simp, h⟩, ⟨2, by simp, h⟩])")
    w("  convert this using 2")
    w("  simp [S, pt, var_denote_ctxOf]\n")
    w(wrap("/-- **The Veronese surface is a copy of `ℙ²`**: if `pt a b c` is a multiple of `pt a' b' c'` "
           "and `(a, b, c) ≠ 0`, then `(a, b, c)` is a multiple of `(a', b', c')`. -/", ""))
    w("theorem pt_inj {K : Type*} [Field K] {a b c a' b' c' t : K} (h0 : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)")
    w("    (h : pt a b c = (pt a' b' c').map (t * ·)) :")
    w("    ∃ s : K, a = s * a' ∧ b = s * b' ∧ c = s * c' := by")
    w("  simp only [pt, List.map_cons, List.map_nil, List.cons.injEq] at h")
    names = {}
    pat = []
    for k, c in enumerate(sf['coords']):
        if c is None: pat.append("-"); continue
        key = tuple(sorted(c[0])); nmh = "e%d" % k; names[key] = (nmh, c[1]); pat.append(nmh)
    w("  obtain ⟨%s, -⟩ := h" % ", ".join(pat))
    need = [(0, 0), (1, 1), (2, 2), (0, 1), (1, 2), (0, 2)]
    assert all(k in names for k in need), (nm, names)
    args = []
    for k in need:
        h, sg = names[k]
        args.append(h if (k[0] == k[1] and sg == 1) else
                    "(by linear_combination %s%s)" % ("" if sg == 1 else "-", h))
    w(wrap("exact veronese_inj h0 %s" % " ".join(args), "  ", cont="    "))
    return ['sing_surface', 'pt_inj']

def write_loci(Mo, path):
    n = Mo['n']; idx = list(range(n)); L = []; w = L.append; kind = Mo['kind']; nm = Mo['name']
    if kind == 'curves':
        lheader(Mo, w, "The singular locus of %s, a union of curves" % nm,
                "Cert. D: the singular locus is the union of the curves %s." %
                ", ".join("`V(%s)`" % pstr(cm['P']) for cm in Mo['comps']))
        lmodel(Mo, w)
        w("/-- The ideals `Pᵢ` of the curves in the singular locus of %s. -/" % nm)
        w("noncomputable def comps : List (List Expr) :=")
        w(wrap(lst([wexprs(cm['P'], idx) for cm in Mo['comps']]), "  "))
        w("")
        w(HBD)
        w("/-- The certificate for the singular locus of %s. -/" % nm)
        w("noncomputable def C : CurveCert where")
        w("  comps := comps")
        w(wrap("compCofs := %s" % lst([lst([wpow(p, idx) for p in cm['mem']]) for cm in Mo['comps']]), "  "))
        w(wrap("G := %s" % wexprs(Mo['G'], idx), "  "))
        w(wrap("strata := %s" % lst([lst([wpow(p, idx) for p in row]) for row in Mo['strata']]), "  "))
        w(wrap("prods := %s" % lst([wpow(p, idx) for p in Mo['prods']]), "  "))
        w("")
        w(HB)
        w("/-- The certificate for %s checks. -/" % nm)
        w("theorem C_ok : C.ok M = true := by decide +kernel\n")
        w(wrap("/-- **The singular locus of %s** over every field of characteristic 0 is the union of "
               "the curves %s: a nonzero point is singular iff all generators of one of the ideals "
               "`comps` vanish there. -/" % (nm, ", ".join("`V(%s)`" % pstr(cm['P']) for cm in Mo['comps'])), ""))
        w("theorem sing_iff {K : Type*} [Field K] [CharZero K] {l : List K} (hl : l.length = %d)" % n)
        w("    (h0 : ∃ i, ∃ hi : i < l.length, l[i] ≠ 0) :")
        w("    M.IsSing (ctxOf l) ↔ ∃ P ∈ comps, ∀ g ∈ P, g.denote (ctxOf l) = 0 :=")
        w("  CurveCert.isSing_iff C_ok hl h0")
        main = ['sing_iff']
    elif kind == 'union':
        desc = "; ".join("`V(%s, %s)`" % (pstr(p['H']), pstr(cm['C'])) for p in Mo['pieces'] for cm in p['comps'])
        lheader(Mo, w, "The singular locus of %s, a union of components" % nm,
                "The singular locus (on the affine cone) is the union of %s." % desc)
        lmodel(Mo, w)
        w("/-- The pieces `(Hⱼ, [Cⱼₗ])` of the singular locus of %s. -/" % nm)
        w("noncomputable def pieces : List (List Expr × List (List Expr)) :=")
        w(wrap(lst(["(%s, %s)" % (wexprs(p['H'], idx), lst([wexprs(cm['C'], idx) for cm in p['comps']]))
                    for p in Mo['pieces']]), "  "))
        w("")
        w(HBD)
        w("/-- The certificate for the singular locus of %s. -/" % nm)
        w("noncomputable def C : UnionCert where")
        w("  pieces := pieces")
        w(wrap("compCofs := %s" % lst([lst([lst([wpow(q, idx) for q in cm['mem']]) for cm in p['comps']])
                                      for p in Mo['pieces']]), "  "))
        w(wrap("lev0 := %s" % lst([wpow(q, idx) for q in Mo['lev0']]), "  "))
        w(wrap("levs := %s" % lst([lst([wpow(q, idx) for q in lv]) for lv in Mo['levs']]), "  "))
        w("")
        w(HB)
        w("/-- The certificate for %s checks. -/" % nm)
        w("theorem C_ok : C.ok M = true := by decide +kernel\n")
        w(wrap("/-- **The singular locus of %s** over every field of characteristic 0, on the affine "
               "cone, is the union of %s. -/" % (nm, desc), ""))
        w("theorem sing_iff {K : Type*} [Field K] [CharZero K] (l : List K) :")
        w("    M.IsSing (ctxOf l) ↔")
        w("      ∃ P ∈ pieces, ∃ Cm ∈ P.2, ∀ g ∈ P.1 ++ Cm, g.denote (ctxOf l) = 0 :=")
        w("  UnionCert.isSing_iff C_ok _")
        main = ['sing_iff']
    elif kind == 'dim':
        lheader(Mo, w, "The singular locus of %s has dimension 1" % nm,
                "The singular locus contains the line `V(%s)` and misses the linear space `V(%s)` of "
                "codimension 2, so it has dimension 1." % (pstr(Mo['P']), pstr(Mo['ls'])))
        lmodel(Mo, w)
        w(HBD)
        w("/-- The certificate for the singular locus of %s. -/" % nm)
        w("noncomputable def C : DimCert where")
        w(wrap("ls := %s" % wexprs(Mo['ls'], idx), "  "))
        w(wrap("strata := %s" % lst([wpow(q, idx) for q in Mo['strata']]), "  "))
        w(wrap("P := %s" % wexprs(Mo['P'], idx), "  "))
        w(wrap("pCofs := %s" % lst([wpow(q, idx) for q in Mo['pmem']]), "  "))
        w("")
        w(HB)
        w("/-- The certificate for %s checks. -/" % nm)
        w("theorem C_ok : C.ok M = true := by decide +kernel\n")
        w(wrap("/-- **The line `V(%s)` lies in the singular locus of %s** (characteristic 0). -/" %
               (pstr(Mo['P']), nm), ""))
        w("theorem line_sing {K : Type*} [Field K] [CharZero K] (l : List K)")
        w("    (hP : ∀ p ∈ C.P, p.denote (ctxOf l) = 0) : M.IsSing (ctxOf l) :=")
        w("  DimCert.isSing_of C_ok _ hP\n")
        w(wrap("/-- **No singular point of %s lies on `V(%s)`** (characteristic 0), so the singular "
               "locus has dimension at most 1. -/" % (nm, pstr(Mo['ls'])), ""))
        w("theorem not_sing {K : Type*} [Field K] [CharZero K] {l : List K} (hl : l.length = %d)" % n)
        w("    (h0 : ∃ i, ∃ hi : i < l.length, l[i] ≠ 0) (hls : ∀ e ∈ C.ls, e.denote (ctxOf l) = 0) :")
        w("    ¬ M.IsSing (ctxOf l) :=")
        w("  DimCert.not_isSing C_ok hl h0 hls")
        main = ['line_sing', 'not_sing']
    elif kind == 'miss':
        zs = ", ".join(Mo['vnames'][z] for z in Mo['Z'])
        sf = Mo.get('surf')
        extra = ("Part G: `V(F)` meets the linear space `%s = 0` only in `0`, so `dim X ≤ %d` for the "
                 "projective variety `X`." % (zs.replace(', ', ' = '), len(Mo['Z']) - 1))
        if sf:
            extra += (" Cert. G: the singular locus contains the Veronese surface, the image of "
                      "`(α : β : γ) ↦ (%s)`, which is injective on `ℙ²` (`sing_surface`, `pt_inj`)."
                      % ", ".join(str(p).replace('a', 'α').replace('b', 'β').replace('c', 'γ')
                                  for p in sf['phi']))
        lheader(Mo, w, ("The naive model of %s misses a linear space" % nm.replace(' naive', ''))
                + (" and is singular along a surface" if sf else ""), extra,
                imp="Surface" if sf else "Loci")
        w(HBD)
        w("/-- The certificate for the naive model of %s. -/" % nm.replace(' naive', ''))
        w("noncomputable def C : MissCert where")
        w("  n := %d" % n)
        w(wrap("F := %s" % wexprs(Mo['F'], idx), "  "))
        w("  Z := %s" % lst([str(z) for z in Mo['Z']]))
        w(wrap("certs := %s" % lst([wpow(q, idx) for q in Mo['certs']]), "  "))
        w("")
        w(HB)
        w("/-- The certificate checks. -/")
        w("theorem C_ok : C.ok = true := by decide +kernel\n")
        w(wrap("/-- **The naive model of %s misses the linear space `%s = 0`** (characteristic 0): a "
               "common zero of `F` with these coordinates `0` is `0`. -/" % (nm.replace(' naive', ''),
                                                                         zs.replace(', ', ' = ')), ""))
        w("theorem misses {K : Type*} [Field K] [CharZero K] {l : List K} (hl : l.length = %d)" % n)
        w("    (hF : ∀ f ∈ C.F, f.denote (ctxOf l) = 0) (hZ : ∀ z ∈ C.Z, ∀ hz : z < l.length, l[z] = 0) :")
        w("    ∀ i (hi : i < l.length), l[i] = 0 :=")
        w("  MissCert.eq_zero_list C_ok hl hF hZ")
        main = ['misses']
        if sf: main += write_surface(Mo, sf, w)
    elif kind == 'chart':
        zs = " = ".join(Mo['vnames'][z] for z in Mo['Z'])
        gdesc = []
        for pc, ct in zip(Mo['pieces'], Mo['certs']):
            if ct['kind'] == 'grid':
                gdesc.append("`%s`" % ", ".join("%s = 0" % m for m in ct['ms']))
        lheader(Mo, w, "The singular points of %s" % nm,
                "Cert. E: a chart of the `(ℤ/2)³`-cover of `(ℙ¹)³` (Computation 3.7)%s. The singular "
                "points lie on the pieces %s." % (
                    ", on the stratum `%s = 0` (these coordinates at infinity)" % zs if Mo['Z'] else
                    ", where all three coordinates of `(ℙ¹)³` are finite",
                    ", ".join("`%s = 0`" % " = ".join(Mo['vnames'][i] for i in pc) for pc in Mo['pieces'])))
        lmodel(Mo, w)
        w(HBD)
        w("/-- The certificate for %s. -/" % nm)
        w("noncomputable def C : ChartCert where")
        w("  Z := %s" % lst([str(z) for z in Mo['Z']]))
        w("  pieces := %s" % lst([lst([str(i) for i in pc]) for pc in Mo['pieces']]))
        w(wrap("cover := %s" % lst([wpow(q, idx) for q in Mo['cover']]), "  "))
        cs = []
        for ct in Mo['certs']:
            if ct['kind'] == 'empty': cs.append("PieceCert.empty %s" % wpow(ct['C'], idx))
            else: cs.append("PieceCert.grid ⟨%s, %s, %s⟩" % (wexprs(ct['ms'], idx),
                            lst([wpow(q, idx) for q in ct['pows']]), lst([wpow(q, idx) for q in ct['mem']])))
        w(wrap("certs := %s" % lst(cs), "  "))
        w("")
        w(HB)
        w("/-- The certificate for %s checks. -/" % nm)
        w("theorem C_ok : C.ok M = true := by decide +kernel\n")
        if gdesc:
            w(wrap("/-- **The singular points of %s**%s, over every field of characteristic 0: the "
                   "points of the grids `C.grids`, that is %s. -/" % (
                       nm, " with `%s = 0`" % zs if Mo['Z'] else "", " and ".join(gdesc)), ""))
            w("theorem sing_iff {K : Type*} [Field K] [CharZero K] {l : List K} (hl : l.length = %d)" % n)
            w("    (hZ : ∀ z ∈ C.Z, ∀ hz : z < l.length, l[z] = 0) :")
            w("    M.IsSing (ctxOf l) ↔ ∃ G ∈ C.grids, ∀ m ∈ G, m.denote (ctxOf l) = 0 :=")
            w("  ChartCert.isSing_iff_list C_ok hl hZ")
            main = ['sing_iff']
        else:
            w(wrap("/-- **%s has no singular point**%s, over every field of characteristic 0. -/" % (
                nm, " with `%s = 0`" % zs if Mo['Z'] else ""), ""))
            w("theorem smooth {K : Type*} [Field K] [CharZero K] {l : List K} (hl : l.length = %d)" % n)
            w("    (hZ : ∀ z ∈ C.Z, ∀ hz : z < l.length, l[z] = 0) : ¬ M.IsSing (ctxOf l) := by")
            w("  rw [ChartCert.isSing_iff_list C_ok hl hZ]")
            w("  rintro ⟨G, hG, -⟩")
            w("  simp [C, ChartCert.grids, PieceCert.ms] at hG")
            main = ['smooth']
    w("\nend Arithmetica.Cert.%s" % leanname(nm))
    with open(path, 'w') as f:
        f.write("\n".join(L) + "\n")
    return main

def is_chart(R):
    return str(R[4].type()) == 't_VEC'

LOCI = [('curvecerts', gen_curves), ('unioncerts', gen_union), ('dimcerts', gen_dim),
        ('misscerts', gen_miss)]

# ------------------------------------------------------------------ main
args = sys.argv[1:]
maxb = None; listonly = False; names = []
while args:
    a = args.pop(0)
    if a == '--max-bytes': maxb = int(args.pop(0))
    elif a == '--list': listonly = True
    else: names.append(a)
os.makedirs(OUT, exist_ok=True)
done = []
for R in TC:
    name = str(R[0])
    if names and name not in names: continue
    if str(R[4]) not in ('proj', 'dc'): continue
    if any(str(S[2]) not in ('empty', 'points', 'grid') for S in R[5]): continue
    size = len(str(R))
    if maxb is not None and size > maxb: continue
    if listonly: print("%-14s %8d" % (name, size)); continue
    t0 = time.time()
    Mo = gen_model(R)
    path = os.path.join(OUT, Mo['lname'] + '.lean')
    write_model(Mo, path)
    print("%-14s -> %s  (%d bytes, %.1fs)" % (name, os.path.relpath(path, ROOT), os.path.getsize(path), time.time() - t0), flush=True)
    done.append((name, Mo['lname'], os.path.getsize(path),
                 ['smooth' if all(not st['orbits'] for st in Mo['strata']) else 'sing_iff']))

# the other kinds: the charts of V.3 and V.4 (typecerts with a chart mode), and the other lists
others = [(R, gen_chart) for R in TC if is_chart(R)]
for lname_, gen in LOCI:
    others += [(R, gen) for R in pari('Vec')(pari(lname_))]
for R, gen in others:
    name = str(R[0])
    if names and name not in names: continue
    size = len(str(R))
    if maxb is not None and size > maxb: continue
    if listonly: print("%-14s %8d" % (name, size)); continue
    t0 = time.time()
    Mo = gen(R)
    path = os.path.join(OUT, leanname(name) + '.lean')
    main = write_loci(Mo, path)
    print("%-14s -> %s  (%d bytes, %.1fs)" % (name, os.path.relpath(path, ROOT), os.path.getsize(path), time.time() - t0), flush=True)
    done.append((name, leanname(name), os.path.getsize(path), main))

# With no models named: the aggregators. Files over LARGE bytes need up to 21 GB and 100 s each in
# the kernel; they are not part of the default build (Lake would check them in parallel).
LARGE = 500000
if not names and maxb is None and not listonly:
    small = [d for d in done if d[2] <= LARGE]; large = [d for d in done if d[2] > LARGE]
    def agg(fname, ds, doc):
        with open(os.path.join(ROOT, 'lean', 'Arithmetica', 'Cert', fname), 'w') as f:
            for d in ds: f.write("import Arithmetica.Cert.Models.%s\n" % d[1])
            f.write("\n" + doc)
    agg('Models.lean', small, "/-! The certificates of the models checked by the default build (generated by\n"
        "`arithmetica-lean-certs.sage`). -/\n")
    agg('ModelsLarge.lean', large, "/-! The certificates of the large models (generated by\n"
        "`arithmetica-lean-certs.sage`): up to 21 GB and 100 s each in the kernel, so they are not part\n"
        "of the default build. `check-large-certs.sh` builds them one at a time. -/\n")
    with open(os.path.join(ROOT, 'lean', 'AxiomsLarge.lean'), 'w') as f:
        f.write("import Arithmetica.Cert.ModelsLarge\n\n/-! Axioms of the large certificate models; run by "
                "`check-large-certs.sh`. -/\n\n")
        for d in large:
            for th in d[3]: f.write("#print axioms Arithmetica.Cert.%s.%s\n" % (d[1], th))
    print("aggregators: %d default, %d large" % (len(small), len(large)))
