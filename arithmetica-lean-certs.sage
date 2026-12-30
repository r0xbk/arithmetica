# Writes the singularity certificates of results/arithmetica-inventory-types-data.gp as Lean files
# lean/Arithmetica/Cert/Models/<name>.lean, checked by the kernel (plan item 15).
#
#   sage arithmetica-lean-certs.sage [--list] [--max-bytes N] [MODEL ...]
#
# With no models: every model of characteristic 0 whose strata are of the kinds "empty" and
# "points" (the "proj" and "dc" modes). --max-bytes skips models whose data exceed N bytes.
#
# For each stratum x_0 = .. = x_{k-1} = 0, x_k = 1 the data give generators (the substituted
# generators of the singular locus, and x_0, .., x_k), cofactors, and for the strata with points a
# linear form L, an eliminant m(a) and orbits (q(a), point p(a), certificates over Q[a]/q). This
# script rewrites them as exact identities over Z in the generators that Lean computes itself
# (F and the c x c minors of the Jacobian matrix, in the order of List.sublistsLen, with the
# stratum substituted), with explicit quotients by q(a): see lean/Arithmetica/Cert/Strata.lean.
# Every identity is verified here in exact arithmetic before it is written.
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
def term(cf, ex, idx):
    fs = []
    for i, k in zip(idx, ex):
        if k == 1: fs.append("(.var %d)" % i)
        elif k > 1: fs.append("(.pow (.var %d) %d)" % (i, k))
    cf = ZZ(cf)
    if not fs: return "(.num %s)" % cf if cf >= 0 else "(.num (%s))" % cf
    t = fs[0]
    for f in fs[1:]: t = "(.mul %s %s)" % (t, f)
    if cf == 1: return t
    if cf == -1: return "(.neg %s)" % t
    return "(.mul %s %s)" % ("(.num %s)" % cf if cf >= 0 else "(.num (%s))" % cf, t)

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
    cs = [ZZ(c) for c in f.list()]
    if not cs: return "(.num 0)"
    def num(c): return "(.num %s)" % c if c >= 0 else "(.num (%s))" % c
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
    return "\n".join(out)

def intscale(polys):
    """The least positive integer D with D * p integral for all p."""
    D = 1
    for p in polys:
        if p != 0:
            for c in p.coefficients(): D = lcm(D, QQ(c).denominator())
    return D

# ------------------------------------------------------------------ one model
def gen_model(R):
    name = str(R[0]); vnames = [str(v) for v in R[1]]; n = len(vnames)
    assert 'a' not in vnames
    c = int(R[3]); mode = str(R[4])
    P = PolynomialRing(QQ, vnames + ['a'], order='degrevlex')
    X = P.gens()[:n]; A = P.gens()[n]
    U = PolynomialRing(QQ, 'a'); ua = U.gen()
    def sp(s): return P(str(s))
    def tou(f):  # a polynomial in a only, as an element of Q[a]
        f = P(f); assert all(all(e[i] == 0 for i in range(n)) for e in f.exponents()), f
        return U({e[n]: QQ(cf) for e, cf in f.dict().items()})
    def fromu(f):
        return sum(QQ(cf) * A^i for i, cf in enumerate(U(f).list()))
    # the model: F scaled to integer coefficients
    F = [sp(f) for f in R[2]]
    F = [f * intscale([f]) for f in F]
    J = matrix(P, [[f.derivative(x) for x in X] for f in F])
    cols = list(reversed(list(itertools.combinations(range(n), c))))
    gens = F + [J.matrix_from_columns(list(cl)).det() for cl in cols]
    N = len(gens)
    idxX = list(range(n)); idxXA = list(range(n + 1))
    strata_lean = []
    for S in R[5]:
        k = int(S[0]) - 1; kind = str(S[2])
        assert kind in ('empty', 'points'), kind
        sub = {X[i]: 0 for i in range(k)}; sub[X[k]] = 1
        T = [g.subs(sub) for g in gens]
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
            qi = q * intscale([fromu(q)]); qi = qi / gcd(qi.coefficients()); qi = qi * sign(qi.leading_coefficient())
            assert q.monic() in fac, (name, k, q)
            orbits.append(dict(q=qi, e=fac[q.monic()], o=o))
        assert len(orbits) == len(fac)
        prodq = prod(fromu(od['q']).subs({A: L})^od['e'] for od in orbits)
        lam = prod(od['q']^od['e'] for od in orbits) / mu
        lam = QQ(lam)  # the product of the q's is lam * m
        C = [lam * ci for ci in tocofs(mc)]
        assert sum(ci * ti for ci, ti in zip(C, T)) == prodq, (name, k, 'eliminant')
        D = intscale(C)
        st = dict(k=k, L=mexpr(L, idxX), D=D, cofs=[D * ci for ci in C], orbits=[])
        Jp = T + [L - A]
        for od in orbits:
            o = od['o']; q = od['q']; qa = fromu(q)
            if q.degree() == 1:
                Kf = QQ; root = -q[0] / q[1]
                def toK(p): return PolynomialRing(QQ, vnames)(P(p).subs({A: root}))
                def liftK(lmb): return P(QQ(lmb))
            else:
                Kf = NumberField(q, 'al'); al = Kf.gen()
                RK = PolynomialRing(Kf, vnames)
                def toK(p, RK=RK, al=al):
                    p = P(p)
                    return sum(cf * al^ex[n] * prod(RK.gen(i)^ex[i] for i in range(n))
                               for ex, cf in p.dict().items())
                def liftK(lmb): return fromu(U(lmb.polynomial()))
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
                assert all(cf in ZZ for cf in Rg.list()), (name, k, 'membership not integral')
                memR.append(Rg)
            st['orbits'].append(dict(q=q, e=od['e'], dd=dd, pf=[Pp[i] for i in range(k + 1, n)],
                                     coords=coords, memR=memR, deg=q.degree(),
                                     pt=[str(f) for f in Pp]))
        strata_lean.append(st)
    return dict(name=name, lname=leanname(name), vnames=vnames, n=n, c=c, F=F, mode=mode,
                strata=strata_lean, idxX=idxX, idxXA=idxXA, P=P)

# ------------------------------------------------------------------ writing the Lean file
# what a model is, where the name alone does not say it (see arithmetica-inventory.typ)
REMARKS = {
    'V.8': 'This is the `(2,2,2)` model of the "+"-only variant of V.8 (§ "Fano threefolds of '
           'degree 8" of the article).',
    'II.34 cone': 'This is the surface `S` cut out by the initial forms at the point '
                  '`(0 : 0 : 0 : 1 : 0 : 0 : 0)` of the `(2,2,2)` model of II.34, whose cone is the '
                  'tangent cone there (Cert. D).',
}
for _m in ('II.35', 'III.1', 'V.8'):
    REMARKS[_m + ' cone'] = REMARKS['II.34 cone'].replace('II.34', _m + (' ("+"-only variant)' if _m == 'V.8' else ''))

# the kernel's evaluation of a large identity takes more than the default heartbeats
HB = "set_option maxHeartbeats 0 in\n-- the kernel evaluates the identities: no heartbeat limit"
HBD = "set_option maxHeartbeats 0 in\n-- a large definition: no heartbeat limit for elaborating it"

def write_model(Mo, path):
    n = Mo['n']; ln = Mo['lname']; P = Mo['P']
    vn = Mo['vnames']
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
    w(wrap("Generated by `arithmetica-lean-certs.sage` from `results/arithmetica-inventory-types-data.gp`; "
           "the kernel checks every identity (`decide +kernel`), and `sing_iff` lists the singular "
           "points over every field of characteristic 0.", ""))
    w("-/\n")
    w("open Lean.Grind.CommRing\n")
    w("set_option maxRecDepth 100000\n")
    w("namespace Arithmetica.Cert.%s\n" % ln)
    w("/-- The model %s. -/" % Mo['name'])
    w("noncomputable def M : Model where")
    w("  n := %d" % n)
    w(wrap("F := %s" % lst([mexpr(f, Mo['idxX']) for f in Mo['F']]), "  "))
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
            w(wrap("/-- Orbit %d on the stratum %d of %s: `q = %s`. -/" % (j, k, Mo['name'], od['q']), ""))
            w("noncomputable def %s : Orbit where" % on)
            w(wrap("q := %s" % uexpr(od['q']), "  "))
            w("  e := %d" % od['e'])
            w("  dd := %d" % od['dd'])
            w(wrap("pf := %s" % lst([uexpr(f) for f in od['pf']]), "  "))
            w(wrap("coords := %s" % lst(["⟨%d, %d, %s, %s⟩" % (cc['e'], cc['D'],
                lst([mexpr(cf, Mo['idxXA']) for cf in cc['cofs']]), mexpr(cc['R'], Mo['idxXA']))
                for cc in od['coords']]), "  "))
            w(wrap("memR := %s" % lst([uexpr(r) for r in od['memR']]), "  "))
            w("")
        w("/-- The certificate for the stratum %d of %s. -/" % (k, Mo['name']))
        w("noncomputable def %s : StratumCert where" % s)
        w("  k := %d" % k)
        w(wrap("L := %s" % st['L'], "  "))
        w("  D := %d" % st['D'])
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
        w("/-- **%s is smooth** over every field of characteristic 0 (`V(F) ⊆ ℙ^%d`): no nonzero" % (Mo['name'], n - 1))
        w("point is singular. -/")
        w("theorem smooth {K : Type*} [Field K] [CharZero K] {l : List K} (hl : l.length = %d)" % n)
        w("    (h0 : ∃ i, ∃ hi : i < l.length, l[i] ≠ 0) : ¬ M.IsSing (ctxOf l) :=")
        w("  Model.not_isSing_of_certs M_ok certs certs_cover")
        w("    (fun C hC => ⟨(certs_ok C hC).1, by")
        w("      simp only [certs, List.mem_cons, List.not_mem_nil, or_false] at hC")
        w("      rcases hC with %s <;> rfl⟩) hl h0" % " | ".join(["rfl"] * len(names)))
    else:
        lines = []
        for st in Mo['strata']:
            for j, od in enumerate(st['orbits']):
                ln_ = "- `(%s)` with `%s = 0` (`S%d_o%d`)" % (" : ".join(od['pt']), od['q'], st['k'], j)
                if len(ln_) > 300: ln_ = "- `q = %s` (`S%d_o%d`)" % (od['q'], st['k'], j)
                if len(ln_) > 300: ln_ = "- an orbit of degree %d (`S%d_o%d`)" % (od['deg'], st['k'], j)
                lines.append(ln_)
        w(wrap("/-- **The singular points of %s** over every field of characteristic 0: the nonzero "
               "multiples of the points `P(a)` below, at the roots `a` of `q` (the degrees of the `q` "
               "add up to %d):" % (Mo['name'], npts), ""))
        for ln_ in lines: w(wrap(ln_, "", cont="  "))
        w("-/")
        w("theorem sing_iff {K : Type*} [Field K] [CharZero K] {l : List K} (hl : l.length = %d)" % n)
        w("    (h0 : ∃ i, ∃ hi : i < l.length, l[i] ≠ 0) :")
        w("    M.IsSing (ctxOf l) ↔ ∃ C ∈ certs, ∃ o ∈ C.orbits, ∃ α c : K, c ≠ 0 ∧ ev1 o.q α = 0 ∧")
        w("      ∀ i (hi : i < %d), l[i] = c * ev1 (C.ptE o i) α :=" % n)
        w("  Model.isSing_iff_of_certs M_ok certs certs_cover certs_ok hl h0")
    w("\nend Arithmetica.Cert.%s" % ln)
    with open(path, 'w') as f:
        f.write("\n".join(L) + "\n")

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
    if int(R[6]) != 0 or str(R[4]) not in ('proj', 'dc'): continue
    if any(str(S[2]) not in ('empty', 'points') for S in R[5]): continue
    size = len(str(R))
    if maxb is not None and size > maxb: continue
    if listonly: print("%-14s %8d" % (name, size)); continue
    t0 = time.time()
    Mo = gen_model(R)
    path = os.path.join(OUT, Mo['lname'] + '.lean')
    write_model(Mo, path)
    print("%-14s -> %s  (%d bytes, %.1fs)" % (name, os.path.relpath(path, ROOT), os.path.getsize(path), time.time() - t0), flush=True)
    done.append((name, Mo['lname'], os.path.getsize(path),
                 'smooth' if all(not st['orbits'] for st in Mo['strata']) else 'sing_iff'))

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
        for d in large: f.write("#print axioms Arithmetica.Cert.%s.%s\n" % (d[1], d[3]))
    print("aggregators: %d default, %d large" % (len(small), len(large)))
