\\ Companion to arithmetica-inventory.typ: independent check (PARI/gp) of the singular-locus certificates
\\ written by arithmetica-inventory-types.sing, and the classification of every singular point.
\\ Run from the repository root (a few seconds):
\\     gp -q -s 4G arithmetica-inventory-types.gp < /dev/null > results/arithmetica-inventory-types.txt
\\
\\ Nothing is taken from Singular except the certificates: the generators of S (F and the c x c minors of
\\ the Jacobian) are recomputed here and compared with those in the certificates (up to nonzero constants),
\\ and every identity is checked exactly, over Q, a number field Q[a]/q, F_p or F_p[a]/q.
\\ The local type at a point p is found by exact truncated power series:
\\  - if the Jacobian at p has rank c, p is smooth; if it has rank < c - 1, the embedding dimension is
\\    n - rank (in the affine chart with n variables), and the point is not a hypersurface singularity;
\\  - otherwise c - 1 equations with independent linear parts are solved by the implicit function
\\    theorem (fixed-point iteration, one degree per step), leaving a hypersurface germ h;
\\  - Morse/splitting lemma: if the quadratic part of h has corank r, h ~ (nondegenerate quadric) + g,
\\    where g is h restricted to the critical manifold of the nondegenerate directions (exact up to the
\\    truncation order N, since the error is O(m^2N));
\\  - corank 0: A1; corank 1 and g of order k + 1: A_k; corank 2: D4 if the 3-jet of g is a cubic with
\\    three distinct factors (3-determined), E7~ (simple elliptic) if the 3-jet is 0 and the 4-jet is a
\\    quartic with four distinct factors (4-determined).  Anything else is reported as "?".
\\ In characteristic p the A_k normal form needs p != 2 and p not dividing k + 1.

\\ All variables must exist before the number-field generator aa, which must have the lowest priority.
VARS0 = [x, y, z, t, u, v, w, p, b, h, s, x1, x2, x3, x4, a, c, d, r, q, o, u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, al8, be8, ga8, tt8, ss8, s8];
YY8 = [yy8_1, yy8_2, yy8_3, yy8_4, yy8_5, yy8_6, yy8_7, yy8_8];
AAV = varlower("aa");
\\ the parameter of a curve (generic points): lower still
SV = varlower("sv", AAV);
read("results/arithmetica-inventory-types-data.gp");

\\ Local classification of an isolated singular point of a complete intersection, over a number field
\\ (coefficients may be polmods), by exact truncated power series.
\\ Input: f = vector of polynomials in vars (affine chart), point p (vector, possibly polmods), order N.
\\ Output: [type string, details].

\\ truncate a polynomial in vars to total degree <= N
trunc_deg(g, vars, N) =
{
  my(t = 'tt8, h = substvec(g, vars, vector(#vars, i, t * vars[i])), r = 0);
  for (d = 0, min(N, poldegree(h, t)), r += polcoef(h, d, t));
  r;
}
\\ homogeneous part of degree d
hpart(g, vars, d) = { my(t = 'tt8); polcoef(substvec(g, vars, vector(#vars, i, t * vars[i])), d, t); }
\\ linear part as a row vector, quadratic part as a symmetric matrix
linpart(g, vars) = vector(#vars, i, polcoef(hpart(g, vars, 1), 1, vars[i]));
quadmat(g, vars) =
{
  my(q = hpart(g, vars, 2), n = #vars);
  \\ q is homogeneous of degree 2, so these coefficients are constants (no polcoef without a variable here:
  \\ the constants may be polynomials in the curve parameter sv)
  matrix(n, n, i, j, if (i == j, polcoef(q, 2, vars[i]), polcoef(polcoef(q, 1, vars[i]), 1, vars[j]) / 2));
}
\\ solve the system G = 0 (k equations, linear parts independent in the variables sol) for the variables
\\ sol as power series in the remaining variables, by fixed-point iteration, up to degree N
ift(G, vars, sol, N) =
{
  my(k = #sol, idx = vector(k, i, select(v -> v == sol[i], vars, 1)[1]), rest, A, Ainv, X, L, R);
  \\ linear parts of G in the solved variables
  A = matrix(k, k, i, j, polcoef(hpart(G[i], vars, 1), 1, sol[j]));
  Ainv = A^(-1);
  X = vector(k);                                 \\ current approximations sol_i = X_i(rest)
  for (it = 1, N,
    my(S = substvec(G, sol, X));                 \\ G with the current approximations
    \\ Newton-like update: X <- X - Ainv * (residual), truncated
    my(res = vector(k, i, trunc_deg(S[i], vars, N)));
    X = vector(k, i, trunc_deg(X[i] - sum(j = 1, k, Ainv[i, j] * res[j]), vars, N));
    if (res == vector(k), break));
  X;
}
\\ classify a hypersurface germ h(y) (order >= 2) in the variables ys
classify_hyp(h, ys, N) =
{
  my(n = #ys, Q = quadmat(h, ys), r = matrank(Q));
  if (r == n, return(["A1", "nondegenerate quadratic part"]));
  \\ a basis adapted to Q: kernel vectors and a complement
  my(K = matker(Q), B = matsupplement(K), newv = YY8[1..n]);
  \\ new coordinates: y = B * newv (kernel coordinates first)
  my(sub = vector(n, i, sum(j = 1, n, B[i, j] * newv[j])), hh = trunc_deg(substvec(h, ys, sub), newv, N));
  my(c = n - r, kerv = newv[1..c], nondeg = newv[c+1..n]);
  \\ critical manifold: d hh / d nondeg = 0, solved for nondeg as series in kerv
  my(G = vector(r, i, deriv(hh, nondeg[i])), X = ift(G, newv, nondeg, N));
  my(g = trunc_deg(substvec(hh, nondeg, X), newv, N));
  if (c == 1,
    my(t = kerv[1], ordg = -1);
    for (d = 2, N, if (polcoef(g, d, t) != 0, ordg = d; break));
    if (ordg < 0, return(["?", Str("residual vanishes up to degree ", N)]));
    return([Str("A", ordg - 1), Str("corank 1, residual of order ", ordg)]));
  if (c == 2,
    my(g3 = hpart(g, kerv, 3), g4 = hpart(g, kerv, 4));
    if (g3 != 0,
      my(bin = subst(subst(g3, kerv[2], 1), kerv[1], 'ss8));
      \\ D4 iff the binary cubic has three distinct roots in P^1 (degree drop = root at infinity)
      my(dc = if (poldegree(bin, 'ss8) == 3, poldisc(bin), if (poldegree(bin, 'ss8) == 2, poldisc(bin), 0)));
      if (dc != 0 && poldegree(bin, 'ss8) >= 2, return(["D4", "corank 2, residual cubic with three distinct factors"]));
      return(["?", "corank 2, degenerate cubic"]));
    if (g4 != 0,
      my(bin = subst(subst(g4, kerv[2], 1), kerv[1], 'ss8), dg = poldegree(bin, 'ss8));
      my(ok = if (dg == 4, poldisc(bin) != 0, if (dg == 3, poldisc(bin) != 0, 0)));
      if (ok, return(["E7~", "corank 2, residual 3-jet zero, quartic with four distinct factors (simple elliptic)"]));
      return(["?", "corank 2, degenerate quartic"]));
    return(["?", "corank 2, residual of order >= 5"]));
  ["?", Str("corank ", c)];
}
\\ classify an isolated singular point p of the complete intersection f = 0 (f a vector of polynomials)
classify_ci(f, vars, p, N) =
{
  my(n = #vars, c = #f, g = substvec(f, vars, vector(n, i, vars[i] + p[i])));
  if (vecmax(apply(e -> e != 0, vector(c, i, substvec(g[i], vars, vector(n))))), return(["not on the variety", ""]));
  g = vector(c, i, trunc_deg(g[i], vars, N));
  \\ choose c-1 equations and c-1 variables with an invertible linear part
  my(J = matrix(c, n, i, j, linpart(g[i], vars)[j]), rk = matrank(J));
  if (rk == c, return(["smooth", "Jacobian of full rank"]));
  if (rk < c - 1, return([Str("emb.dim ", n - rk), Str("not a hypersurface singularity: Jacobian rank ", rk)]));
  my(rows = matindexrank(J)[1], cols = matindexrank(J)[2]);
  my(other = select(i -> !setsearch(Set(rows), i), vector(c, i, i))[1]);
  my(sol = vector(#cols, i, vars[cols[i]]), rest = select(v -> !setsearch(Set(sol), v), vars));
  my(X = ift(vector(#rows, i, g[rows[i]]), vars, sol, N));
  my(h = trunc_deg(substvec(g[other], sol, X), vars, N));
  if (hpart(h, rest, 1) != 0, return(["?", "linear part does not vanish"]));
  classify_hyp(h, rest, N);
}

\\ ---------------------------------------------------------------- the checks
\\ evaluate a string from the certificate file with the parameter a = Mod(aa, q)
\\ the generator of K = Q[a]/q: a rational number if q is linear, else a polmod
genK(q) = if (poldegree(q, 'a) == 1, -polcoef(q, 0, 'a) / polcoef(q, 1, 'a), Mod(AAV, subst(q, 'a, AAV)));
\\ the current characteristic (0 or a prime p); strings from the certificates are read with coefficients in F_p
CHARP = 0;
red(P) = if (CHARP, P * Mod(1, CHARP), P);
evK(str, q) = { my(P = red(eval(str))); if (q == 0, P, subst(P, 'a, genK(q))); }
\\ failure messages (suppressed in the negative tests)
QUIET = 0;
failp(s1, s2 = "", s3 = "", s4 = "", s5 = "") = if (!QUIET, print(s1, s2, s3, s4, s5));
\\ leading coefficient of a polynomial in several variables (a number or a polmod)
lcoef(g) = { while (type(g) == "t_POL", g = pollead(g)); g; }
\\ in characteristic p the normal forms need: A_k: p != 2 and p does not divide k + 1 (Morse lemma,
\\ (k+1)-th root of a unit series); D4, E7~: p > 3 (not used in characteristic p here)
charcheck(t) =
{
  my(ch = Vec(t[1]));
  if (CHARP == 0 || t[1] == "smooth" || t[1] == "?" || (#ch > 7 && concat(ch[1..7]) == "emb.dim"), return(t));
  if (ch[1] == "A", my(k = eval(concat(ch[2..#ch])));
    if (CHARP != 2 && (k + 1) % CHARP != 0, return(t)));
  if ((t[1] == "D4" || t[1] == "E7~") && CHARP > 3, return(t));
  ["?", Str(t[1], " not valid in characteristic ", CHARP)];
}
\\ is g zero or a nonzero constant multiple of some J[m]?  (exact; either way (J, g) = (J))
isgen(g, J) =
{
  if (g == 0, return(1));
  for (m = 1, #J, if (J[m] != 0, my(lam = lcoef(g) / lcoef(J[m])); if (g == lam * J[m], return(1))));
  0;
}
\\ the generators of the singular-locus ideal, computed here: F and the c x c minors of the Jacobian
singideal(F, vars, c) =
{
  my(J = matrix(#F, #vars, i, j, deriv(F[i], vars[j])), L = List(F));
  forsubset([#vars, c], cols, listput(L, matdet(matrix(#F, c, i, j, J[i, cols[j]]))));
  Vec(L);
}
\\ the same generators on the stratum x_1 = .. = x_{k-1} = 0, x_k = 1 (k = 0: no substitution), without
\\ zeros, with x_1, .., x_k appended (the certificates put x_k = 0 and remember that it stands for 1)
stratumideal(S, vars, k) =
{
  if (k == 0, return(select(g -> g != 0, S)));
  my(T = substvec(S, vars[1..k], concat(vector(k - 1), [1])));
  concat(select(g -> g != 0, T), vars[1..k]);
}
\\ do two generator lists agree up to sign?
samegens(A, B) = { foreach(A, g, if (!isgen(g, B), return(0))); foreach(B, g, if (!isgen(g, A), return(0))); 1; }
checkmodel(R) =
{
  CHARP = R[7];
  my(name = R[1], vars = R[2], F = red(R[3]), c = R[4], mode = R[5], strata = R[6], n = #vars, bad = 0, orbits = List());
  my(Sing = singideal(F, vars, c));
  \\ the strata must be complete: 1..n for the projective modes, one entry per piece (or one) for a chart
  my(ks = apply(S -> S[1], strata));
  if (type(mode) == "t_STR", if (ks != vector(n, k, k), bad++; failp("  FAILED: strata missing")),
    if (ks != vector(max(1, #mode[2])), bad++; failp("  FAILED: entries missing")));
  for (s = 1, #strata, my(S = strata[s], k = S[1], gens = red(S[2]));
    my(Strue = stratumideal(Sing, vars, k));
    if (type(mode) == "t_VEC", Strue = concat(Strue, vector(#mode[1], i, vars[mode[1][i]]));
      if (#mode[2], Strue = concat(Strue, vector(#mode[2][s], i, vars[mode[2][s][i]]))));
    if (!samegens(gens, Strue), bad++; failp("  FAILED: stratum ", k, ": generators differ from F + minors"));
    if (S[3] == "empty",
      if (sum(j = 1, #gens, red(S[4][j]) * gens[j]) != 1, bad++; failp("  FAILED: stratum ", k, " not empty"));
      next);
    if (S[3] == "grid",
      \\ every point of V(Sk) has x_i among the roots of m_i; enumerate the grid in the splitting field
      my(ms = vector(n, i, red(eval(S[4][i][1]))), T, rts, pts = List());
      for (i = 1, n, if (ms[i] == 0 || #setminus(Set(variables(ms[i])), Set([vars[i]])), bad++; failp("  FAILED: m_", i, " is not a nonzero polynomial in x_", i); next(2)));
      for (i = 1, n, if (ms[i]^S[4][i][2] != sum(j = 1, #gens, red(S[4][i][3][j]) * gens[j]), bad++; failp("  FAILED: grid certificate, x_", i)));
      if (CHARP == 0,
        \\ the splitting field of all m_i, and their roots in it
        T = polredbest(nfsplitting(prod(i = 1, n, subst(ms[i], vars[i], 'a)))); T = subst(T, variable(T), AAV);
        rts = vector(n, i, my(mi = subst(ms[i], vars[i], 'a)); if (poldegree(mi, 'a) == 1, [-polcoef(mi, 0, 'a) / polcoef(mi, 1, 'a)], nfroots(T, mi))),
        \\ F_{p^d} with d the lcm of the degrees of the irreducible factors, and the roots in it
        my(d = lcm(concat([1], concat(vector(n, i, apply(poldegree, factor(ms[i])[, 1]~))))), g1 = ffgen(CHARP^d, 'gg8)^0);
        rts = vector(n, i, my(fa = factor(subst(ms[i], vars[i], 'a) * g1)[, 1]); apply(l -> -polcoef(l, 0) / polcoef(l, 1), select(l -> poldegree(l) == 1, fa~))));
      for (i = 1, n, if (#rts[i] != poldegree(ms[i], vars[i]), bad++; failp("  FAILED: m_", i, " is not squarefree or does not split")));
      forvec(ix = vector(n, i, [1, #rts[i]]), my(pt = vector(n, i, rts[i][ix[i]]));
        if (vecmax(apply(g -> g != 0, substvec(gens, vars, pt))) == 0, listput(pts, pt)));
      foreach(pts, pt, my(chartv, f, pc, t);
        if (k == 0, chartv = vars; f = F; pc = pt,
          chartv = vector(n - 1, i, if (i < k, vars[i], vars[i + 1])); f = substvec(F, [vars[k]], [1]);
          pc = vector(n - 1, i, if (i < k, 0, pt[i + 1])));
        t = classify_ci(f, chartv, pc, 4); if (t[1] == "?", t = classify_ci(f, chartv, pc, 14));
        t = charcheck(t);
        listput(orbits, [1, t[1], vector(n, i, if (i == k && k > 0, 1, pt[i])), t[2], s]));
      next);
    my(L = red(eval(S[4][1])), m = red(eval(S[4][2])), mc = red(eval(S[4][3])));
    if (m == 0 || variables(m) != ['a], bad++; failp("  FAILED: the eliminant is not a nonzero polynomial in a"); next);
    if (subst(m, 'a, L) != sum(j = 1, #gens, mc[j] * gens[j]), bad++; failp("  FAILED: eliminant identity, stratum ", k));
    \\ the orbits must cover all irreducible factors of m
    my(qs = Set(apply(f -> f / pollead(f), factor(m)[,1])), covered = Set(apply(o -> my(q = red(eval(o[1]))); q / pollead(q), S[5])));
    if (qs != covered, bad++; failp("  FAILED: orbits ", covered, " do not cover the factors ", qs));
    if (#covered != #S[5], bad++; failp("  FAILED: repeated orbit"));
    foreach(S[5], o, my(q = red(eval(o[1])), p = vector(n, i, evK(o[2][i], q)), aK = genK(q));
      my(J = concat(gens, [L - aK]), JS = if (#o[3], evK(o[4], q), J));
      \\ the generators Singular used must be among the stratum generators and L - a (up to sign)
      foreach(JS, g, if (!isgen(g, J), bad++; failp("  FAILED: unexpected generator ", g)));
      \\ p lies on the stratum ideal and has L = a
      if (vecmax(apply(g -> g != 0, substvec(J, vars, p))) != 0, bad++; failp("  FAILED: point not on the ideal"));
      \\ (x_i - p_i)^e in J for the free variables
      for (i = k + 1, n, my(e = o[3][i - k][1], cof = evK(o[3][i - k][2], q));
        if ((vars[i] - p[i])^e != sum(j = 1, #JS, cof[j] * JS[j]), bad++; failp("  FAILED: point certificate, x_", i)));
      \\ classify in the chart x_k = 1
      my(chartv, f, pc, t);
      if (k == 0, chartv = vars; f = F; pc = p,
        chartv = vector(n - 1, i, if (i < k, vars[i], vars[i + 1])); f = substvec(F, [vars[k]], [1]);
        pc = vector(n - 1, i, if (i < k, 0, p[i + 1])));
      if (mode == "dc",
        \\ the double cover s^2 = B: classify s^2 - b at the point
        my(bt = trunc_deg(substvec(f[1], chartv, vector(#chartv, i, chartv[i] + pc[i])), chartv, 14));
        t = classify_hyp(s8^2 - bt, concat([s8], chartv), 14),
        \\ order 4 decides A1-A3, D4 and E7~; go to order 14 only if that is not enough
        t = classify_ci(f, chartv, pc, 4);
        if (t[1] == "?", t = classify_ci(f, chartv, pc, 14)));
      t = charcheck(t);
      listput(orbits, [poldegree(q), t[1], vector(n, i, if (i == k, 1, p[i])), t[2], s])));
  \\ pieces: the coordinate subspaces of the pieces cover Sing, and no certified point lies in two pieces
  if (type(mode) == "t_VEC" && #mode[2],
    my(PCS = mode[2], cov = mode[3], SZ = concat(stratumideal(Sing, vars, 0), vector(#mode[1], i, vars[mode[1][i]])));
    if (!samegens(cov[1], SZ), bad++; failp("  FAILED: covering ideal"));
    if (#strata != #PCS, bad++; failp("  FAILED: one entry per piece"));
    my(ntup = prod(i = 1, #PCS, #PCS[i]));
    if (#cov[2] != ntup || #Set(apply(T -> T[1], cov[2])) != ntup, bad++; failp("  FAILED: covering products missing"));
    foreach(cov[2], T, my(pr = prod(i = 1, #PCS, vars[PCS[i][T[1][i]]]));
      if (pr^T[2] != sum(j = 1, #SZ, T[3][j] * cov[1][j]), bad++; failp("  FAILED: covering product")));
    foreach(orbits, o, for (s2 = 1, #PCS, if (s2 != o[5] && vecmax(apply(i -> o[3][i] != 0, PCS[s2])) == 0,
      bad++; failp("  FAILED: a point lies in two pieces")))));
  [bad, Vec(orbits)];
}
summary(orbits) =
{
  my(M = Map(), keys);
  foreach(orbits, o, my(cnt); mapput(M, o[2], if (mapisdefined(M, o[2], &cnt), cnt + o[1], o[1])));
  keys = Mat(M); strjoin(vector(#keys~, i, Str(keys[i, 2], keys[i, 1])), " + ");
}
\\ lowest-degree homogeneous part
initform(g, vars) = { my(d = 0); while (hpart(g, vars, d) == 0, d++); hpart(g, vars, d); }
\\ the tangent-cone checks; uses the verified singular-point lists RES[name]
checkcone(C, RES) =
{
  my(R = select(r -> r[1] == C[1], Vec(typecerts))[1], T = select(r -> r[1] == C[4], Vec(typecerts))[1]);
  my(k = C[2], M = C[3], vars = R[2], n = #vars, chartv = vector(n - 1, i, if (i < k, vars[i], vars[i + 1])));
  my(f = substvec(R[3], [vars[k]], [1]), G = M * f~, bad = 0, rT = mapget(RES, C[4]));
  if (matdet(M) == 0, bad++; failp("  FAILED: M not invertible"));
  if (T[2] != chartv, bad++; failp("  FAILED: cone variables"));
  for (i = 1, #G, if (initform(G[i], chartv) != T[3][i], bad++; failp("  FAILED: initial form ", i)));
  if (rT[1] != 0 || #rT[2] != 0, bad++; failp("  FAILED: Proj of the cone is not certified smooth"));
  my(degs = apply(g -> poldegree(substvec(g, chartv, vector(#chartv, i, 'tt8 * chartv[i])), 'tt8), T[3]));
  printf("%-8s point e_%d: tangent cone cut out by forms of degrees %s, its Proj smooth: %s\n", C[1], k, Str(degs), if (bad, "FAILED", "verified"));
  bad;
}
\\ dim Sing = 1: V(S) misses l1 = l2 = 0, and S c P for the ideal P of a line
checkdim(R) =
{
  my(name = R[1], vars = R[2], F = R[3], c = R[4], Srec = R[5], ls = R[6], strata = R[7], P = R[8][1], cP = R[8][2]);
  my(n = #vars, bad = 0, Sing = singideal(F, vars, c));
  if (!samegens(Srec, Sing), bad++; failp("  FAILED: S differs from F + minors"));
  if (apply(S -> S[1], strata) != vector(n, k, k), bad++; failp("  FAILED: strata missing"));
  foreach(strata, S, my(k = S[1], gens = S[2], lk = substvec(ls, vars[1..k], concat(vector(k - 1), [1])));
    if (!samegens(gens, concat(stratumideal(Sing, vars, k), lk)), bad++; failp("  FAILED: stratum ", k, ": generators"));
    if (sum(j = 1, #gens, S[3][j] * gens[j]) != 1, bad++; failp("  FAILED: stratum ", k, " meets l1 = l2 = 0")));
  \\ P must be the ideal of a line: five independent linear forms in eight variables (here n - 2 of them)
  if (vecmax(apply(g -> poldegree(substvec(g, vars, vector(n, i, 'tt8 * vars[i])), 'tt8), P)) != 1
      || matrank(matrix(#P, n, i, j, polcoef(P[i], 1, vars[j]))) != n - 2, bad++; failp("  FAILED: P is not a line"));
  for (j = 1, #Srec, if (Srec[j] != sum(l = 1, #P, cP[j][l] * P[l]), bad++; failp("  FAILED: S not in P")));
  if (!QUIET, printf("%-11s certificates %s;  dim Sing = 1, and Sing contains the line V(%s)\n", name, if (bad, "FAILED", "verified"), strjoin(apply(g -> Str(g), P), ", ")));
  bad;
}
\\ The models, transcribed independently of Singular (name, variables, equations).  Every certificate must
\\ be about one of these (or about a V.3/V.4 chart or a tangent cone, which are checked separately).
{
MODELS = [
  ["II.20", [x,y,z,u,v], [x^2+y*z-u^2, y^2+x*z-v^2]],
  ["II.21", [x,y,z,u,v], [x^2-y*z-u^2, y^2-x*z-v^2]],
  ["II.22", [x,y,z,u,v], [x^2+(x+y)*z-u^2, y^2+(x+y)*z-v^2]],
  ["II.23", [x,y,z,u,v], [x^2-(x+y)*z-u^2, y^2-(x+y)*z-v^2]],
  ["II.24", [x,y,z,u,v], [(x+y)^2+x*z-u^2, (x+y)^2+y*z-v^2]],
  ["II.25", [x,y,z,u,v], [(x+y)^2-x*z-u^2, (x+y)^2-y*z-v^2]],
  ["II.30", [x,y,z,u,v], [x*y+(x+y)*z-u^2, x*y-(x+y)*z-v^2]],
  ["IV.13", [u,v,z,w,t], [u^2+v^2-z^2-w^2, u^2-v^2+z^2-t^2]],
  ["IV.32 a=6", [x,y,z,u,v], [x*y+6*z^2-(x+y)*z-u^2, x*y-6*z^2+(x+y)*z-v^2]],
  ["IV.32 a=11", [x,y,z,u,v], [x*y+11*z^2-(x+y)*z-u^2, x*y-11*z^2+(x+y)*z-v^2]],
  ["VI.3", [p,b,h,z,u], [p^2+b^2-h^2, p*b+10*z^2-2*u^2]],
  ["VI.4", [p,b,h,z,u], [p^2+b^2-h^2, p*b-12*z^2-2*u^2]],
  ["VI.5", [p,b,h,z,u], [p^2+b^2-h^2, 20*z^2-p*b-2*u^2]],
  ["II.31", [x,y,z,u,v,w], [(x+y)*z-w^2, x*y+(x+y)*z-u^2, x*y-(x+y)*z-v^2]],
  ["III.14", [x,y,z,u,v,w], [x*y+z^2-u^2, y*z+x^2-v^2, z*x+y^2-w^2]],
  ["III.17", [x,y,z,u,v,w], [x*y+x*z+y*z-u^2, x*y+x*z-v^2, x*y+y*z-w^2]],
  ["III.18", [x,y,z,u,v,w], [x*y-x*z-u^2, x*y-y*z-v^2, x*y-x*z-y*z-w^2]],
  ["VI.12", [p,b,h,z,u,v], [p^2+b^2-h^2, p*b+2*p*z-2*u^2, p*b+2*b*z-2*v^2]],
  ["VI.13", [p,b,h,z,u,v], [p^2+b^2-h^2, p*b-2*p*z-2*u^2, p*b-2*b*z-2*v^2]],
  ["VI.14", [p,b,h,z,u,v], [p^2+b^2-h^2, p*b-2*h*z-2*u^2, p*b-2*p*z-2*v^2]],
  ["VI.15", [p,b,h,z,u,v], [p^2+b^2-h^2, p*b+2*h*z-2*u^2, p*b+2*p*z-2*v^2]],
  ["IV.18", [x,y,z,u,v], [x^3+y*z^2-u^3, y^2+x*z-v^2]],
  ["V.1 a=12", [u,v,w,t], [(u^2+12*t^2)*(w^2+12*t^2)-(v^2+12*t^2)^2]],
  ["V.1 a=7", [u,v,w,t], [(u^2+7*t^2)*(w^2+7*t^2)-(v^2+7*t^2)^2]],
  ["V.2 a=20", [u,v,w,t], [(u^2-20*t^2)*(w^2-20*t^2)-(v^2-20*t^2)^2]],
  ["VI.24", [u,v,w,z], [u^6+(v^3-v*z^2)^2-(w^3+w*z^2)^2]],
  ["IV.26", [u,v,z], [(z^3+v^3-u^3)^2+4*u^3*z^3]],
  ["IV.28", [u,v,z], [(u^3-v^3)^2-8*(u^3+v^3)*z^3]],
  ["V.29", [u,v,z], [u^4+v^4+z^4]],
  ["II.32", [x,y,z,t,u,v,w], [x^2+y*t-u^2, y^2+z*t-v^2, z^2+x*t-w^2]],
  ["II.33", [x,y,z,t,u,v,w], [x^2-y*t-u^2, y^2-z*t-v^2, z^2-x*t-w^2]],
  ["II.34", [x,y,z,t,u,v,w], [x^2+(x+y+z)*t-u^2, y^2+(x+y+z)*t-v^2, z^2+(x+y+z)*t-w^2]],
  ["II.35", [x,y,z,t,u,v,w], [x^2-(x+y+z)*t-u^2, y^2-(x+y+z)*t-v^2, z^2-(x+y+z)*t-w^2]],
  ["III.1", [x,y,z,t,u,v,w], [(x+y+z)*t-x^2-u^2, (x+y+z)*t-y^2-v^2, (x+y+z)*t-z^2-w^2]],
  ["III.12", [x,y,z,t,u,v,w], [x*y+z*t-u^2, y*z+x*t-v^2, z*x+y*t-w^2]],
  ["III.13", [x,y,z,t,u,v,w], [x*y-z*t-u^2, y*z-x*t-v^2, z*x-y*t-w^2]],
  ["V.8", [x,y,z,t,u,v,w], [x*y+(x+y+z)*t-u^2, y*z+(x+y+z)*t-v^2, z*x+(x+y+z)*t-w^2]],
  ["V.27 a=15", [x,y,z,t,u,v,w], [x^2+y^2+15*t^2-u^2, y^2+z^2+15*t^2-v^2, z^2+x^2+15*t^2-w^2]],
  ["V.28 a=13", [x,y,z,t,u,v,w], [x^2+y^2-13*t^2-u^2, y^2+z^2-13*t^2-v^2, z^2+x^2-13*t^2-w^2]],
  ["V.15", [u,v,w,s,t], [u^3+v^3+w^3-3*s^3-s*t^2]],
  ["V.16", [u,v,w,s,t], [u^3+v^3+w^3-3*s^3+s*t^2]],
  ["V.17", [u,v,w,s,t], [u^3+v^3+w^3+3*s^3-s*t^2]],
  ["III.2", [x,y,z,t,u,v,w], [(x+y+z)^2+x*t-u^2, (x+y+z)^2+y*t-v^2, (x+y+z)^2+z*t-w^2]],
  ["III.3", [x,y,z,t,u,v,w], [(x+y+z)^2-x*t-u^2, (x+y+z)^2-y*t-v^2, (x+y+z)^2-z*t-w^2]],
  ["III.4", [x,y,z,t,u,v,w], [x*t-(x+y+z)^2-u^2, y*t-(x+y+z)^2-v^2, z*t-(x+y+z)^2-w^2]],
  ["III.10 a=12", [x,y,z,t,u,v,w], [x*y+12*t^2-u^2, y*z+12*t^2-v^2, z*x+12*t^2-w^2]],
  ["III.11 a=10", [x,y,z,t,u,v,w], [x*y-10*t^2-u^2, y*z-10*t^2-v^2, z*x-10*t^2-w^2]],
  ["III.15", [x,y,z,t,u,v,w], [x*y+(x+y)*t-u^2, y*z+(y+z)*t-v^2, z*x+(z+x)*t-w^2]],
  ["III.16", [x,y,z,t,u,v,w], [x*y-(x+y)*t-u^2, y*z-(y+z)*t-v^2, z*x-(z+x)*t-w^2]],
  ["IV.19", [x,y,z,t,u,v,w], [x*y+t^2-u^2, y*z+t^2-v^2, z*x+t^2-w^2]],
  ["IV.16", [x,y,z,t,s,u,v,w], [(x+y+z)*t-s^2, x^2+y*t-u^2, y^2+z*t-v^2, z^2+x*t-w^2]],
  ["IV.17", [x,y,z,t,s,u,v,w], [(x+y+z)*t-s^2, x^2-y*t-u^2, y^2-z*t-v^2, z^2-x*t-w^2]],
  ["IV.22", [a,b,c,t,p], [(a^2-p)*(b^2-p)*(c^2-p)-p*t^4]],
  ["IV.23", [a,b,c,t,p], [(p-a^2)*(p-b^2)*(p-c^2)-p*t^4]],
  ["IV.20 naive", [a,b,c,d,t,u1,u2,u3,u4,u5,u6], [a*b+t^2-u1^2, a*c+t^2-u2^2, a*d+t^2-u3^2, b*c+t^2-u4^2, b*d+t^2-u5^2, c*d+t^2-u6^2]],
  ["V.3 naive", [x,y,z,t,r,q,o,u,v,w], [x*t+5*t^2-r^2, y*t+5*t^2-q^2, z*t+5*t^2-o^2, x*y+5*t^2-u^2, y*z+5*t^2-v^2, z*x+5*t^2-w^2]],
  ["III.19 naive", [x1,x2,x3,x4,t,u1,u2,u3,u4,v1,v2,v3,v4], [(x1+x2+x3+x4)^2+x1*t-u1^2, (x1+x2+x3+x4)^2-x1*t-v1^2, (x1+x2+x3+x4)^2+x2*t-u2^2, (x1+x2+x3+x4)^2-x2*t-v2^2, (x1+x2+x3+x4)^2+x3*t-u3^2, (x1+x2+x3+x4)^2-x3*t-v3^2, (x1+x2+x3+x4)^2+x4*t-u4^2, (x1+x2+x3+x4)^2-x4*t-v4^2]],
  ["V.7 naive", [x,y,z,t,u1,u2,u3,v1,v2,v3], [x^2+(x+y+z)*t-u1^2, x^2-(x+y+z)*t-v1^2, y^2+(x+y+z)*t-u2^2, y^2-(x+y+z)*t-v2^2, z^2+(x+y+z)*t-u3^2, z^2-(x+y+z)*t-v3^2]],
  ["V.8 naive", [x,y,z,t,u1,u2,u3,v1,v2,v3], [x*y+(x+y+z)*t-u1^2, x*y-(x+y+z)*t-v1^2, y*z+(x+y+z)*t-u2^2, y*z-(x+y+z)*t-v2^2, z*x+(x+y+z)*t-u3^2, z*x-(x+y+z)*t-v3^2]],
  ["V.4 naive", [x,y,z,t,r,q,o,u,v,w], [x*t-6*t^2-r^2, y*t-6*t^2-q^2, z*t-6*t^2-o^2, x*y-6*t^2-u^2, y*z-6*t^2-v^2, z*x-6*t^2-w^2]],
  ["V.1 a=12 mod 11", [u,v,w,t], [(u^2+12*t^2)*(w^2+12*t^2)-(v^2+12*t^2)^2]],
  ["III.17 mod 11", [x,y,z,u,v,w], [x*y+x*z+y*z-u^2, x*y+x*z-v^2, x*y+y*z-w^2]],
  ["V.1 a=12 mod 5", [u,v,w,t], [(u^2+12*t^2)*(w^2+12*t^2)-(v^2+12*t^2)^2]],
  ["III.17 mod 5", [x,y,z,u,v,w], [x*y+x*z+y*z-u^2, x*y+x*z-v^2, x*y+y*z-w^2]]
];
}

\\ every record's model must be the transcribed one (the variables, and the equations up to order and scalars)
checkmodels() =
{
  my(bad = 0, nchk = 0, M = Map(), recs = List());
  foreach(MODELS, m, mapput(M, m[1], m));
  foreach(typecerts, R, listput(recs, [R[1], R[2], R[3], if (#R >= 7, R[7], 0)]));
  foreach([curvecerts, dimcerts, unioncerts, misscerts], L, foreach(L, R, listput(recs, [R[1], R[2], R[3], 0])));
  foreach(recs, r, my(m, nm = r[1], parts = strsplit(nm, " "));
    if (#parts >= 3 && parts[#parts - 1] == "chart", next);       \\ V.3/V.4 charts: recomputed in the summary
    if (parts[#parts] == "cone", next);                            \\ tangent cones: checked against initial forms
    if (!mapisdefined(M, nm, &m), bad++; failp("  FAILED: no transcribed model for ", nm); next);
    CHARP = r[4]; nchk++;
    if (r[2] != m[2] || !samegens(red(r[3]), red(m[3])), bad++; failp("  FAILED: the equations of ", nm, " differ from the transcription")));
  CHARP = 0;
  printf("Model equations: %d records agree with the independent transcription%s.\n", nchk, if (bad, " -- FAILED", ""));
  bad;
}

\\ Sing = union of V(H_j + C_jl): (1) S c (H_j, C_jl); (2) products of one generator from each H_j have a power
\\ in (S); (3) for each j, products of one generator from each C_jl have a power in (S, H_j).  The identities
\\ are global (no strata): pi^e = sum c_i S_i forces pi = 0 on V(S).
checkunion(R) =
{
  my(name = R[1], vars = R[2], F = R[3], cc = R[4], Srec = R[5], pcs = R[6], lev = R[7], bad = 0);
  my(Sing = singideal(F, vars, cc));
  if (!samegens(Srec, Sing), bad++; failp("  FAILED: S differs from F + minors"));
  foreach(pcs, P, foreach(P[2], C, my(Q = concat(P[1], C[1]));
    for (i = 1, #Srec, if (Srec[i] != sum(m = 1, #Q, C[2][i][m] * Q[m]), bad++; failp("  FAILED: S not in a component")))));
  if (#lev != 1 + #pcs, bad++; failp("  FAILED: levels missing"));
  for (lv = 1, #lev, my(T = lev[lv][1], L, ntup);
    L = if (lv == 1, apply(P -> P[1], pcs), apply(C -> C[1], pcs[lv - 1][2]));
    if (!samegens(T, if (lv == 1, Srec, concat(Srec, pcs[lv - 1][1]))), bad++; failp("  FAILED: level ideal"));
    ntup = prod(i = 1, #L, #L[i]);
    if (#lev[lv][2] != ntup || #Set(apply(E -> E[1], lev[lv][2])) != ntup, bad++; failp("  FAILED: products missing"));
    foreach(lev[lv][2], E, my(pr = prod(i = 1, #L, L[i][E[1][i]]));
      if (pr^E[2] != sum(m = 1, #T, E[3][m] * T[m]), bad++; failp("  FAILED: product not in the radical"))));
  if (!QUIET,
    printf("%-11s certificates %s;  Sing = union of the following, by pieces:\n", name, if (bad, "FAILED", "verified"));
    foreach(pcs, P, foreach(P[2], C, printf("      V(%s)\n", strjoin(apply(g -> Str(g), concat(P[1], C[1])), ", ")))));
  bad;
}


\\ dim X <= m - 1: every variable outside the coordinate subspace Z (m coordinates) has a power in (F, Z), so
\\ V(F) does not meet V(Z).  Krull: every component has dimension >= N - (number of equations).
checkmiss(R) =
{
  my(name = R[1], vars = R[2], F = R[3], Z = R[4], ent = R[5], bad = 0, J = concat(F, Z), N = #vars - 1);
  my(others = select(i -> !setsearch(Set(Z), vars[i]), [1..#vars]));
  if (apply(E -> E[1], ent) != others, bad++; failp("  FAILED: variables missing"));
  foreach(ent, E, if (vars[E[1]]^E[2] != sum(j = 1, #J, E[3][j] * J[j]), bad++; failp("  FAILED: power of ", vars[E[1]])));
  my(dmax = #Z - 1, dmin = N - #F);
  if (!QUIET, printf("%-11s certificates %s;  X misses V(%s), so dim X <= %d; Krull gives >= %d%s\n", name,
    if (bad, "FAILED", "verified"), strjoin(apply(g -> Str(g), Z), ", "), dmax, dmin, if (dmax == dmin, ": a complete intersection", "")));
  bad + (dmax != dmin);
}

\\ a surface in Sing X: phi = a map A^3 -> A^(N+1) in al8, be8, ga8 (here a Veronese map) with F(phi) = 0, a nonzero
\\ vector v with v * J(phi) = 0 (so the Jacobian has rank < number of equations along the image), and a Jacobian
\\ of phi of rank 3 (so the image of P^2 is a surface)
surfinsing(name, F, vars, phi) =
{
  my(bad = 0, AB = [al8, be8, ga8], J = matrix(#F, #vars, i, j, substvec(deriv(F[i], vars[j]), vars, phi)), K, v);
  if (substvec(F, vars, phi) != vector(#F), bad++);
  K = matker(J~); if (#K == 0, bad++, v = K[, 1]~; if (v == 0 || v * J != vector(#vars), bad++));
  if (matrank(matrix(#phi, 3, i, j, deriv(phi[i], AB[j]))) != 3, bad++);
  if (!QUIET, printf("%-11s Sing X contains the surface %s: %s\n", name, Str(phi), if (bad, "FAILED", "verified")));
  bad;
}
\\ Transversal type along a curve of singular points, at its generic point: F in the chart vars[k] = 1, the
\\ point P (over Q(sv) or Q(i)(sv)) on the curve, and the slice vars' = P' through it, transversal to the curve.
\\ The computation is exact over the function field, so the type holds at all but finitely many points.
transtype(name, F, vars, k, P, sl, expect) =
{
  my(n = #vars, chartv = vector(n - 1, i, if (i < k, vars[i], vars[i + 1])), f = substvec(F, [vars[k]], [1]), bad = 0, t);
  \\ P is a singular point
  if (substvec(f, chartv, P) != 0 || substvec(vector(n - 1, i, deriv(f, chartv[i])), chartv, P) != vector(n - 1), bad++);
  \\ the slice is transversal: the tangent of the curve has a nonzero component sl
  if (deriv(lift(P[sl]), SV) == 0, bad++);
  my(rest = select(v -> v != chartv[sl], chartv), Pr = vector(n - 2, i, P[if (i < sl, i, i + 1)]));
  my(g = substvec(f, [chartv[sl]], [P[sl]]));
  t = classify_ci([g], rest, Pr, 4); if (t[1] == "?", t = classify_ci([g], rest, Pr, 14));
  if (t[1] != expect, bad++);
  printf("%-6s transversal type at the generic point of the curve through %s: %s (%s)%s\n", name, Str(P), t[1], t[2], if (bad, " -- FAILED", ""));
  bad;
}
\\ Singular locus = a union of curves V(P_1) u ... u V(P_r)
checkcurves(R) =
{
  my(name = R[1], vars = R[2], F = R[3], c = R[4], Srec = R[5], comps = R[6], G = R[7], strata = R[8], prods = R[9]);
  my(n = #vars, bad = 0, Sing = singideal(F, vars, c));
  if (!samegens(Srec, Sing), bad++; failp("  FAILED: S differs from F + minors"));
  \\ (1) S c P_i, so V(P_i) c Sing
  foreach(comps, C, my(P = C[1]);
    for (j = 1, #Srec, if (Srec[j] != sum(l = 1, #P, C[2][j][l] * P[l]), bad++; failp("  FAILED: S not in P"))));
  \\ (2) every g in G vanishes on Sing, stratum by stratum
  if (apply(S -> S[1], strata) != vector(n, k, k), bad++; failp("  FAILED: strata missing"));
  foreach(strata, S, my(k = S[1], gens = S[2]);
    if (!samegens(gens, stratumideal(Sing, vars, k)), bad++; failp("  FAILED: stratum ", k, ": generators"));
    for (j = 1, #G, my(gk = substvec(G[j], vars[1..k], concat(vector(k - 1), [1])), e = S[3][j][1], cof = S[3][j][2]);
      if (gk^e != sum(l = 1, #gens, cof[l] * gens[l]), bad++; failp("  FAILED: power of g_", j, " in stratum ", k))));
  \\ (3) V(G) c V(P_1) u ... u V(P_r): every product of generators, one from each P_i, lies in (G)
  my(r = #comps, ntup = prod(i = 1, r, #comps[i][1]));
  if (#prods != ntup, bad++; failp("  FAILED: products missing"));
  foreach(prods, T, my(pr = prod(i = 1, r, comps[i][1][T[1][i]]));
    if (pr != sum(l = 1, #G, T[2][l] * G[l]), bad++; failp("  FAILED: product not in G")));
  if (#Set(apply(T -> T[1], prods)) != ntup, bad++; failp("  FAILED: repeated product"));
  if (!QUIET,
    printf("%-11s certificates %s;  Sing = union of %d curve(s):\n", name, if (bad, "FAILED", "verified"), r);
    foreach(comps, C, printf("      V(%s)\n", strjoin(apply(g -> Str(g), C[1]), ", "))));
  bad;
}
{
  my(RES = Map(), badc = 0);
  foreach(typecerts, R, my(t0 = getwalltime(), r = checkmodel(R));
    mapput(RES, R[1], r);
    printf("%-8s certificates %s;  singular points: %s   [%d ms]\n", R[1], if (r[1] == 0, "verified", "FAILED"), summary(r[2]), getwalltime() - t0);
    foreach(r[2], o, printf("      %d point(s) of type %s (%s), e.g. %s\n", o[1], o[2], o[4], iferr(Str(lift(o[3])), E, Str(o[3])))));
  \\ V.3, V.4: the charts are recomputed here; their eight strata partition (P^1)^3, so the counts add up
  foreach([["V.3 a=5", 5, 1], ["V.4 a=6", 6, -1], ["V.3 a=2", 2, 1]], A,
    my(nm = A[1], parts = select(r -> #r[1] > #nm && strsplit(r[1], " chart")[1] == nm, Vec(typecerts)), all = [], b0 = 0);
    for (c1 = 0, 1, for (c2 = 0, 1, for (c3 = 0, 1,
      my(cn = Str(nm, " chart ", c1, c2, c3), r = select(r -> r[1] == cn, parts), X = [x1, x2, x3], XS, Fb, eq);
      XS = vector(3, i, if ([c1, c2, c3][i] == 0, [X[i], 1], [1, X[i]]));
      Fb(P, Q) = (P[1]^2 - A[3]*A[2]*P[2]^2) * (Q[1]^2 - A[3]*A[2]*Q[2]^2) + A[3]*A[2]*P[2]^2*Q[2]^2;
      eq = [Fb(XS[1], XS[2]) - u^2, Fb(XS[2], XS[3]) - v^2, Fb(XS[3], XS[1]) - w^2];
      if (#r != 1 || r[1][3] != eq || r[1][2] != [x1, x2, x3, u, v, w] || r[1][5][1] != select(i -> [c1, c2, c3][i], [1, 2, 3]),
        b0++; failp("  FAILED: chart ", cn, " missing or not the right chart")))));
    if (#parts == 8,
      foreach(parts, r, my(q = mapget(RES, r[1])); b0 += q[1]; all = concat(all, q[2]));
      printf("%-8s all eight strata: certificates %s;  singular points: %s\n", nm, if (b0, "FAILED", "verified"), summary(all))));
  if (type(conecerts) == "t_LIST", foreach(conecerts, C, badc += checkcone(C, RES)));
  if (type(curvecerts) == "t_LIST", foreach(curvecerts, R, badc += checkcurves(R)));
  if (type(dimcerts) == "t_LIST", foreach(dimcerts, R, badc += checkdim(R)));
  if (type(unioncerts) == "t_LIST", foreach(unioncerts, R, badc += checkunion(R)));
  \\ IV.22, IV.23 in the chart c = 1, coordinates (a, b, t, p): the curves t = 0, a = b, b^2 = p at infinity, and
  \\ p = b = 0, a c = i t^2 (IV.22) resp. a c = t^2 (IV.23); the other curves follow by the symmetries
  \\ a, b, c -> permutations and sign changes, and i -> -i
  my(I = Mod(AAV, AAV^2 + 1), F22 = (a^2-p)*(b^2-p)*(c^2-p)-p*t^4, F23 = (p-a^2)*(p-b^2)*(p-c^2)-p*t^4);
  badc += transtype("IV.22", F22, [a,b,c,t,p], 3, [SV, SV, 0, SV^2], 1, "A3");
  badc += transtype("IV.22", F22, [a,b,c,t,p], 3, [I*SV^2, 0, SV, 0], 3, "A1");
  badc += transtype("IV.23", F23, [a,b,c,t,p], 3, [SV, SV, 0, SV^2], 1, "A3");
  badc += transtype("IV.23", F23, [a,b,c,t,p], 3, [SV^2, 0, SV, 0], 3, "A1");
  if (type(misscerts) == "t_LIST", foreach(misscerts, R, badc += checkmiss(R)));
  \\ Veronese surfaces in the singular loci of the naive models (for V.3 and V.4 at infinity, t = 0)
  my(M = Map()); foreach(MODELS, m, mapput(M, m[1], m));
  my(m20 = mapget(M, "IV.20 naive"), m3 = mapget(M, "V.3 naive"), m4 = mapget(M, "V.4 naive"));
  badc += surfinsing("IV.20 naive", m20[3], m20[2], [al8^2, be8^2, ga8^2, 0, 0, al8*be8, al8*ga8, 0, -be8*ga8, 0, 0]);
  badc += surfinsing("V.3 naive", m3[3], m3[2], [al8^2, be8^2, ga8^2, 0, 0, 0, 0, al8*be8, be8*ga8, -ga8*al8]);
  badc += surfinsing("V.4 naive", m4[3], m4[2], [al8^2, be8^2, ga8^2, 0, 0, 0, 0, al8*be8, be8*ga8, -ga8*al8]);
  badc += checkmodels();
  printf("All checks: %s\n", if (badc, "FAILED", "passed (each record above reports its own certificates)"));
}
\\ Negative tests: tampered certificates must be rejected.
{
  my(T = Vec(typecerts), R, ok = 0, ntest = 0, i17 = select(r -> r[1] == "III.17", T)[1], v3 = select(r -> r[1] == "V.3 a=5 chart 000", T)[1]);
  QUIET = 1;
  \\ 1. an orbit of singular points left out
  R = i17; R[6][1][5] = R[6][1][5][1..#R[6][1][5] - 1]; ntest++; ok += (checkmodel(R)[1] > 0);
  \\ 2. a wrong coordinate of a point
  R = i17; R[6][1][5][1][2][4] = Str("1+", R[6][1][5][1][2][4]); ntest++; ok += (checkmodel(R)[1] > 0);
  \\ 3. the eliminant replaced by 0, with zero cofactors
  R = i17; R[6][1][4][2] = "0"; R[6][1][4][3] = Str(vector(#R[6][1][2])); ntest++; ok += (checkmodel(R)[1] > 0);
  \\ 4. a wrong univariate polynomial in a grid certificate
  R = v3; R[6][1][4][2][1] = "x2^2-7"; ntest++; ok += (checkmodel(R)[1] > 0);
  \\ 5. a curve left out of a singular locus
  R = select(r -> r[1] == "III.10 a=12", Vec(curvecerts))[1]; R[6] = R[6][1..2]; ntest++; ok += (checkcurves(R) > 0);
  \\ 6. a stratum generator changed (the checker recomputes F and the minors)
  R = i17; R[6][2][2][1] = R[6][2][2][1] + y; ntest++; ok += (checkmodel(R)[1] > 0);
  \\ 7. a component left out of the union for IV.22 (the curves p = c = 0, a^2 b^2 + t^4 = 0)
  R = select(r -> r[1] == "IV.22", Vec(unioncerts))[1]; R[6][2][2] = R[6][2][2][1..2]; ntest++; ok += (checkunion(R) > 0);
  \\ 8. a coordinate left out of the subspace that X should miss
  R = select(r -> r[1] == "V.3 naive", Vec(misscerts))[1]; R[4] = R[4][1..3]; ntest++; ok += (checkmiss(R) > 0);
  \\ 9. a surface that does not lie on X
  my(m3 = select(m -> m[1] == "V.3 naive", MODELS)[1]);
  ntest++; ok += (surfinsing("", m3[3], m3[2], [al8^2 + be8^2, be8^2, ga8^2, 0, 0, 0, 0, al8*be8, be8*ga8, -ga8*al8]) > 0);
  QUIET = 0;
  printf("Negative tests: %d of %d tampered certificates rejected.\n", ok, ntest);
}
quit;
