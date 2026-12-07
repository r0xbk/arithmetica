\\ Companion to arithmetica-inventory.typ: the gp computations of the inventory of
\\ Diophantus' Arithmetica.  Run from the repository root:
\\     gp -q -s 1G arithmetica-inventory.gp < /dev/null > results/arithmetica-inventory-gp.txt
\\ (a few seconds).
\\
\\ Part 1: chi(O) of the elliptic surfaces of VI.17-VI.23 (minimal Weierstrass models).
\\ Part 2: genus-one curves VI.6-VI.11 and IV.24 (discriminants).
\\ Part 3: the pencil of quadrics of IV.32 for general a.
\\ Part 4: extremal elliptic fibrations on V.1 and III.17 (Computation 3.12).
\\ Part 5: IV.20 as a (Z/2)^6-cover of (P^1)^4: canonicity and h^q(O) (Computation 3.13).
\\ Part 6: V.5 and V.6 are of general type (Computation 3.14).
\\ Part 7: V.1 and III.17 modulo 11 and 5: point counts (Remark after Computation 3.12).
\\ Part 8: rationality of the degree-8 Fano threefolds II.32, III.12, V.27 (Computation 3.15).

\\ ---------------------------------------------------------------- Part 1
\\ chi of the minimal elliptic surface y^2 = x^3 + A x + B over Q(T) (A, B in Q[T]):
\\ at each place, minimal ord(Delta) = ord(Delta) - 12 min(ord A \ 4, ord B \ 6);
\\ chi = (sum of minimal ord(Delta)) / 12.  chi = 1: rational, 2: K3, >= 3: kappa = 1.
val(f, p) = if (f == 0, 10^6, valuation(f, p));
chiAB(A, B, T) =
{
  my(D = 4*A^3 + 27*B^2, F, tot = 0, p, eA, eB, eD, k, NN, oA, oB, oD, fib = []);
  if (D == 0, error("singular"));
  F = factor(D)[,1];
  for (i = 1, #F, p = F[i];
    eA = val(A, p); eB = val(B, p); eD = valuation(D, p);
    k = min(eA \ 4, eB \ 6);
    tot += poldegree(p, T) * (eD - 12*k);
    fib = concat(fib, [[p, eD - 12*k]]));
  \\ the place at infinity: write A, B with respect to weights 4N, 6N
  NN = max(if (A == 0, 0, ceil(poldegree(A, T)/4)), if (B == 0, 0, ceil(poldegree(B, T)/6)));
  NN = max(NN, ceil(poldegree(D, T)/12));
  oA = if (A == 0, 10^6, 4*NN - poldegree(A, T));
  oB = if (B == 0, 10^6, 6*NN - poldegree(B, T));
  oD = 12*NN - poldegree(D, T);
  k = min(oA \ 4, oB \ 6);
  tot += oD - 12*k;
  fib = concat(fib, [["oo", oD - 12*k]]);
  [tot / 12, fib];
}
\\ s^2 = a4 t^4 + ... + a0 (coefficients in Q[T]): invariants I, J; Jacobian y^2 = x^3 - 27 I x - 27 J
chiquartic(q, t, T) =
{
  my(a = vector(5, i, polcoef(q, 5 - i, t)), I, J);
  my(a4 = a[1], a3 = a[2], a2 = a[3], a1 = a[4], a0 = a[5]);
  I = 12*a4*a0 - 3*a3*a1 + a2^2;
  J = 72*a4*a2*a0 + 9*a3*a2*a1 - 27*a4*a1^2 - 27*a0*a3^2 - 2*a2^3;
  chiAB(-27*I, -27*J, T);
}
show(name, r) = print(name, ":  chi = ", r[1], "   (", if (r[1] == 1, "rational elliptic surface", if (r[1] == 2, "K3 surface", "elliptic surface of Kodaira dimension 1")), ")   minimal ord(Delta) at the places: ", apply(x -> x[2], r[2]));

print("=== Part 1: elliptic surfaces of Book VI ===");
show("VI.17  y^2 = x^3 + 4 t^3 (t+1)^3 (t^2+1)^2 (t-1)", chiAB(0, 4*t^3*(t+1)^3*(t^2+1)^2*(t-1), t));
show("VI.19  y^2 = x^3 + 4 t^3 (t-1)^3 (t+1)^5", chiAB(0, 4*t^3*(t-1)^3*(t+1)^5, t));
show("VI.22  y^2 = x^3 + 16 t^5 (t+1)^5 (t-1)", chiAB(0, 16*t^5*(t+1)^5*(t-1), t));
show("VI.18  s^2 = 16 t^2(t+1)^2 w^6 - 8(t-1)(t^2+1)", chiquartic(16*t^2*(t+1)^2*w^6 - 8*(t-1)*(t^2+1), t, w));
show("VI.20  s^2 = 2(t+1)(2t^2(t+1)w^6 - (t-1)^2)", chiquartic(2*(t+1)*(2*t^2*(t+1)*w^6 - (t-1)^2), t, w));
show("VI.21  s^2 = t(t+1)(t(t+1)w^6 - t + 1)", chiquartic(t*(t+1)*(t*(t+1)*w^6 - t + 1), t, w));
show("VI.23  s^2 = m^4 + (2+16(c^3+c)^2) m^2 + 1", chiquartic(t^4 + (2 + 16*(w^3+w)^2)*t^2 + 1, t, w));

\\ ---------------------------------------------------------------- Part 2
\\ triangle p = k(t^2-1), b = 2kt, h = k(t^2+1), area A = k^2 t(t^2-1).  "A + L = a" with L
\\ linear in k is a quadratic c k^2 + l k - a = 0 in k, rational iff l^2 + 4 a c is a square:
\\ a quartic in t, of genus one when its discriminant is non-zero.
print("=== Part 2: genus-one curves ===");
c = t*(t^2-1);
chk(name, l) = {
  my(q = l^2 + 4*a*c, d = poldisc(q, t));
  print(name, ":  s^2 = ", q, ";  disc_t = ", factor(d));
}
chk("VI.6  A+p=a  ", t^2-1);
chk("VI.7  A-p=a  ", -(t^2-1));
chk("VI.8  A+p+b=a", t^2-1+2*t);
chk("VI.9  A-p-b=a", -(t^2-1+2*t));
chk("VI.10 A+h+p=a", 2*t^2);
chk("VI.10 A+h+b=a", t^2+1+2*t);
chk("VI.11 A-h-p=a", -(2*t^2));
chk("VI.11 A-h-b=a", -(t^2+1+2*t));
\\ IV.24: x(a - x) = t^3 - t, i.e. (x - a/2)^2 = a^2/4 - t^3 + t
print("IV.24  disc of t^3 - t - a^2/4: ", factor(poldisc(t^3 - t - a^2/4, t)));
\\ IV.25: x + y + z = 4, xyz = ((x-y) + (y-z) + (x-z))^3 = 8(x-z)^3 (x > y > z); eliminating y
\\ and homogenising with w: F = xz(4w - x - z) - 8(x-z)^3, a plane cubic through (0:0:1).
F = x*z*(4*w - x - z) - 8*(x - z)^3;
{
  my(g = [deriv(F,x), deriv(F,z), deriv(F,w)]);
  g = subst(subst(subst(g, x, 0), z, 0), w, 1);
  print("IV.25  F = ", F, ";  gradient at (0:0:1): ", g, ";  quadratic part there: 4*x*z (non-degenerate: a node, so F = 0 is rational)");
}

\\ ---------------------------------------------------------------- Part 3
\\ IV.32: x + y + z = a, xy + z = u^2, xy - z = v^2; with z -> z (homogenising), the surface
\\ Q1 = xy + a z^2 - (x+y) z - u^2 = 0 = Q2 = xy - a z^2 + (x+y) z - v^2 in P^4 (x:y:z:u:v)
\\ is smooth iff det(l A + m B) has five distinct roots (A, B the Gram matrices).
print("=== Part 3: IV.32 for general a ===");
A = [0,1/2,-1/2,0,0; 1/2,0,-1/2,0,0; -1/2,-1/2,a,0,0; 0,0,0,-1,0; 0,0,0,0,0];
B = [0,1/2,1/2,0,0; 1/2,0,1/2,0,0; 1/2,1/2,-a,0,0; 0,0,0,0,0; 0,0,0,0,-1];
d = matdet(l*A + m*B);
print("det(l A + m B) = ", factor(d));
print("discriminant of det(l A + B) in l: ", factor(poldisc(subst(d, m, 1), l)));

\\ ---------------------------------------------------------------- Part 4
\\ Kodaira types of the minimal model of y^2 = x^3 + A x + B over Qbar(T), A, B in Q[T]:
\\ for each place, [place, degree, type, rank of the root lattice, its discriminant].
ktype(a, b, d) =
{
  if (d == 0, return(["I0", 0, 1]));
  if (a == 0 && b == 0, return([Str("I", d), d - 1, d]));
  if (d == 2, return(["II", 0, 1]));
  if (d == 3, return(["III", 1, 2]));
  if (d == 4, return(["IV", 2, 3]));
  if (d == 6 && a >= 2 && b >= 3, return(["I0*", 4, 4]));
  if (a == 2 && b == 3, return([Str("I", d - 6, "*"), d - 2, 4]));
  if (d == 8, return(["IV*", 6, 3]));
  if (d == 9, return(["III*", 7, 2]));
  if (d == 10, return(["II*", 8, 1]));
  error("unknown type ", [a, b, d]);
}
fibtypes(A, B, T) =
{
  my(D = 4*A^3 + 27*B^2, F = factor(D)[,1], res = List(), p, a, b, d, k, NN, ty);
  for (i = 1, #F, p = F[i];
    a = val(A, p); b = val(B, p); d = valuation(D, p);
    k = min(a \ 4, b \ 6); ty = ktype(a - 4*k, b - 6*k, d - 12*k);
    listput(res, [p, poldegree(p, T), ty[1], ty[2], ty[3]]));
  NN = max(max(ceil(poldegree(A, T)/4), ceil(poldegree(B, T)/6)), ceil(poldegree(D, T)/12));
  a = if (A == 0, 10^6, 4*NN - poldegree(A, T)); b = if (B == 0, 10^6, 6*NN - poldegree(B, T));
  d = 12*NN - poldegree(D, T); k = min(a \ 4, b \ 6);
  ty = ktype(a - 4*k, b - 6*k, d - 12*k);
  listput(res, ["oo", 1, ty[1], ty[2], ty[3]]);
  Vec(res);
}
showfib(name, A, B, T) =
{
  my(r = fibtypes(A, B, T), rk = 0, dd = 1, e = 0);
  print(name, ":  chi = ", chiAB(A, B, T)[1]);
  for (i = 1, #r, my(f = r[i]); rk += f[2]*f[4]; dd *= f[5]^f[2];
    if (f[3] != "I0", print("    ", f[3], " at ", f[1], if (f[2] > 1, Str("  (", f[2], " places)"), ""))));
  print("    rank of the fibre root lattice: ", rk, if (rk == 18, "  (extremal: rho = 20, MW finite)", ""),
        ";  product of the discriminants: ", factor(dd));
}
\\ x-coordinate of 2R on y^2 = x^3 + A x + B
dbl(xr, A, B) = (xr^4 - 2*A*xr^2 - 8*B*xr + A^2) / (4*(xr^3 + A*xr + B));
\\ y^2 = f(T) has a solution y in Qbar[T] iff f is a constant times a square in Q[T]
sqQbar(f) = issquare(f / pollead(f));

print("=== Part 4: V.1 and III.17 ===");
\\ III.17: yz = u^2 - v^2, xz = u^2 - w^2, xy = v^2 + w^2 - u^2, so III.17 is birational to the double
\\ plane s^2 = (v^2+w^2-u^2)(u^2-v^2)(u^2-w^2), s = xyz.  Lines v = m u through its node (0:0:1),
\\ u = 1, after removing the square factor u^2: s^2 = q(w), with the section w = 1, s = 0.
q17 = (1 - m^2)*(m^2 + w^2 - 1)*(1 - w^2);

{
  my(a4 = polcoef(q17,4,w), a3 = polcoef(q17,3,w), a2 = polcoef(q17,2,w), a1 = polcoef(q17,1,w), a0 = polcoef(q17,0,w));
  my(I = 12*a4*a0 - 3*a3*a1 + a2^2, J = 72*a4*a2*a0 + 9*a3*a2*a1 - 27*a4*a1^2 - 27*a0*a3^2 - 2*a2^3);
  AB17 = [-27*I, -27*J];
}
showfib("III.17, lines v = m u", AB17[1], AB17[2], m);
\\ V.1 over Qbar (t -> t/sqrt(-a)): (u^2-t^2)(w^2-t^2) = (v^2-t^2)^2.  Planes u - w = l (v - u) through
\\ the line u = v = w; residual plane cubic (t = 1) in the coordinates (u, v); the line u = t,
\\ v = -t is disjoint from u = v = w, so it is a section.
F1 = (u^2-1)*(w^2-1) - (v^2-1)^2;
cb = numerator(subst(F1, w, u - l*(v - u)) / (v - u));
{
  my(E = ellinit(ellfromeqn(subst(subst(cb, u, x), v, y))), A = -27*E.c4, B = -54*E.c6, d);
  d = lcm(denominator(content(A)), denominator(content(B)));
  AB1 = [A * d^4, B * d^6];
}
showfib("V.1, planes through u = v = w", AB1[1], AB1[2], l);
\\ torsion sections, checked by duplication
{
  my(A = AB17[1], B = AB17[2], xP = -15*m^4 + 27*m^2 - 12, x2 = dbl(xP, A, B));
  print("III.17: P with x = ", xP, ":  y^2 = ", factor(xP^3 + A*xP + B), ",  y in Qbar[m]: ", sqQbar(xP^3 + A*xP + B));
  print("    x(2P) = ", x2, ",  2P is 2-torsion (x^3+Ax+B = 0 there): ", subst(x^3 + A*x + B, x, x2) == 0);
  my(qd = (x^3 + A*x + B) / (x - x2));
  print("    the other 2-torsion x-values: discriminant ", factor(poldisc(qd, x)), " is a square in Qbar[m]: ", sqQbar(poldisc(qd, x)));
  foreach([-1, 0, 1], t0, my(c = subst(x^3 + A*x + B, m, t0), g = gcd(c, deriv(c, x)));
    print("    m = ", t0, ": singular point of the fibre at x = ", -polcoef(g, poldegree(g) - 1)/(poldegree(g)*pollead(g)), ", x_P = ", subst(xP, m, t0)));
  my(ci = x^3 + polcoef(A, 8, m)*x + polcoef(B, 12, m));
  my(g = gcd(ci, deriv(ci, x)));
  print("    m = oo: singular point at x = ", -polcoef(g, poldegree(g) - 1)/(poldegree(g)*pollead(g)), ", leading coefficient of x_P = ", polcoef(xP, 4, m));
}
{
  my(A = AB1[1], B = AB1[2], xR = 12*l^4 + 144*l^3 + 336*l^2 + 240*l + 48, x2 = dbl(xR, A, B), x4 = dbl(x2, A, B));
  print("V.1: R with x = ", xR, ":  y^2 = ", factor(xR^3 + A*xR + B), ",  y in Qbar[l]: ", sqQbar(xR^3 + A*xR + B));
  print("    x(2R) = ", x2, ", x(4R) = ", x4, ", 4R is 2-torsion: ", subst(x^3 + A*x + B, x, x4) == 0, "  => R has order 8");
}

\\ ---------------------------------------------------------------- Part 5
\\ IV.20: x_i x_j + 1 = t_ij^2 (1 <= i < j <= 4) is a (Z/2)^6-cover W' of Y = (P^1)^4, branched along
\\ D_ij = {x_i x_j = -1} and H_i = {x_i = oo}; K_W' = pi^*(K_Y + B/2) = 0.  In the coordinates
\\ z = (x - I)/(x + I), x_i x_j + 1 = -2 (z_i + z_j) / ((1 - z_i)(1 - z_j)), so D_ij = {z_i + z_j = 0} and
\\ H_i = {z_i = 1}: at every point the branch divisor is a central arrangement with normals e_i + e_j
\\ (where p_i = -p_j, with -0 = 0, -oo = oo) and e_i (where p_i = 1).  For a flat F, E_F has
\\ discrepancy a = codim F - 1 - #{hyperplanes containing F}/2 over (Y, B/2), and the divisor over it on
\\ W' has discrepancy r (a + 1) - 1, with r = 2 iff some f_ij has odd order along E_F.
print("=== Part 5: IV.20 ===");
{
  my(X(z) = I*(1+z)/(1-z));
  print("x1 x2 + 1 in the z-coordinates: ", factor(X(z1)*X(z2) + 1));
}
pairs4 = [[1,2],[1,3],[1,4],[2,3],[2,4],[3,4]];
negv(v) = if (v == 0 || v == 99, v, -v);
mindisc(p) =
{
  my(hyp = List(), worst = 100, wF = 0, n, C, M, k, cnt, a, odd, d);
  for (t = 1, 6, my(i = pairs4[t][1], j = pairs4[t][2]);
    if (p[i] == negv(p[j]), listput(hyp, [vector(4, l, (l == i) + (l == j)), 0, t])));
  for (i = 1, 4, if (p[i] == 1, listput(hyp, [vector(4, l, l == i), 1, i])));
  n = #hyp; if (n == 0, return([100, 0]));
  for (s = 1, 2^n - 1,
    M = Mat(); for (t = 1, n, if (bittest(s, t - 1), M = concat(M, hyp[t][1]~)));
    k = matrank(M);
    C = vector(n, t, matrank(concat(M, hyp[t][1]~)) == k);
    if (s != sum(t = 1, n, C[t] * 2^(t-1)), next);     \\ each flat once
    cnt = vecsum(C); a = k - 1 - cnt/2; odd = 0;
    for (t = 1, 6, my(i = pairs4[t][1], j = pairs4[t][2], o = 0);
      for (u = 1, n, if (C[u],
        if (hyp[u][2] == 0 && hyp[u][3] == t, o++);
        if (hyp[u][2] == 1 && (hyp[u][3] == i || hyp[u][3] == j), o--)));
      if (o % 2, odd = 1));
    d = (1 + odd) * (a + 1) - 1;
    if (d < worst || (d == worst && k > wF[1]), worst = d; wF = [k, cnt, odd]));
  [worst, wF];
}
{
  \\ z_i in {1, -1, 0, oo, a, -a, b, -b}, encoded 1, -1, 0, 99, 2, -2, 3, -3 (a, b generic)
  my(vals = [1, -1, 0, 99, 2, -2, 3, -3], nbad = 0, minexc = 100, ex = 0);
  forvec(v = vector(4, i, [1, 8]),
    my(p = vector(4, i, vals[v[i]]), r = mindisc(p));
    if (r[1] < 0, nbad++);
    if (r[1] != 100 && r[2][1] >= 2 && r[1] < minexc, minexc = r[1]; ex = [p, r[2]]));
  print("IV.20: 4096 point types, non-canonical: ", nbad,
        ";  smallest discrepancy of an exceptional divisor: ", minexc,
        " (e.g. z = ", ex[1], ", flat of codim ", ex[2][1], " in ", ex[2][2], " hyperplanes, ",
        if (ex[2][3], "ramified", "unramified"), ")");
}
{
  \\ h^q(O_W'): the eigensheaf of sqrt(prod_{(ij) in S} f_ij) is O(-d), d_i = ceil(deg_S(i)/2)
  my(h = vector(5));
  for (s = 0, 63,
    my(deg = vector(4));
    for (t = 1, 6, if (bittest(s, t - 1), deg[pairs4[t][1]]++; deg[pairs4[t][2]]++));
    my(d = vector(4, i, ceil(deg[i]/2)));
    forvec(q = vector(4, i, [0, 1]),
      h[vecsum(q) + 1] += prod(k = 1, 4, if (q[k] == 0, d[k] == 0, max(d[k] - 1, 0)))));
  print("IV.20: h^q(O_W'), q = 0..4: ", h);
}
\\ the two fibrations: over m = abcd, D_m : (x^2-1)(y^2-1) = m (Jacobian E_m)
{
  my(q = (w^2 - 1)*(w^2 + m - 1), a4 = 1, a2 = m - 2, a0 = 1 - m);
  my(Iq = 12*a4*a0 + a2^2, Jq = 72*a4*a2*a0 - 2*a2^3);
  showfib("IV.20: E_m = Jac((x^2-1)(y^2-1) = m)", -27*Iq, -27*Jq, m);
}

\\ ---------------------------------------------------------------- Part 6
print("=== Part 6: V.5 and V.6 ===");
\\ V.5 in P = xy/z, Q = yz/x, R = zx/y: a (Z/2)^8-cover of (P^1)^3 by the square roots of
\\ PQ, QR, P^2+1, Q^2+1, R^2+1, P(PQR+Q+R), Q(PQR+P+R), R(PQR+P+Q).  Over (P,Q) the base is
\\ C(P,Q)(sqrt(PQ), sqrt(P^2+1), sqrt(Q^2+1)) = Km(E x E), E: t^2 = s^4 + 1 (s^2 = P).
{
  my(a4 = 1, a0 = 1, I = 12*a4*a0, J = 72*a4*0*a0 - 2*0);
  print("V.5: E: t^2 = s^4 + 1 has j = ", ellinit([-27*I, -27*J]).j);
  \\ the fibre over (P,Q): generators as polynomials in R (mod squares and functions of P, Q)
  my(gen = [R, R^2 + 1, (P*Q + 1)*R + Q, (P*Q + 1)*R + P, R*(P*Q*R + P + Q)], pts = List(), M);
  \\ prime divisors of P^1_R over C(P,Q): irreducible factors over Q(P,Q) (generically split over Qbar into
  \\ simple points) and the point at infinity
  for (k = 1, #gen, my(f = factor(gen[k])[,1]); for (l = 1, #f, if (poldegree(f[l], R) > 0 && !setsearch(Set(pts), f[l]), listput(pts, f[l]))));
  my(np = #pts);
  M = matrix(#gen, np + 1, k, l, if (l <= np, valuation(gen[k], pts[l]) % 2, poldegree(gen[k], R) % 2));
  my(nb = sum(l = 1, np, poldegree(pts[l], R) * (vecsum(M[,l]) > 0)) + (vecsum(M[,np+1]) > 0));
  print("V.5: fibre over (P,Q): rank over F_2 = ", matrank(M * Mod(1,2)), " of ", #gen, " generators; ",
        nb, " branch points, so 2g - 2 = 2^5 (-2) + ", nb, " 2^4, g = ", (2^5*(-2) + nb*2^4)/2 + 1);
  my(r1 = -Q/(P*Q + 1), r2 = -P/(P*Q + 1), r3 = -(P + Q)/(P*Q));
  print("V.5: the moving branch points r1, r2, r3 = ", [r1, r2, r3],
        ";  Jacobian det of (P,Q) -> (r1, r2): ", factor(numerator(deriv(r1,P)*deriv(r2,Q) - deriv(r1,Q)*deriv(r2,P))));
}
\\ V.6 over Qbar: X -> -X etc. gives the generators X+2, Y+2, Z+2, g = XY+X+Y, h = XY+Z (cyclic) on
\\ (P^1)^3; K_Y + B/2 = O(3/2,3/2,3/2).  The special points (Part I of the .sing) fall into 14 types
\\ up to S3.  At each: the arrangement check (min discrepancy on the cover; valid where no two components
\\ share a tangent plane), and the lct of the tangent cone (a lower bound for the lct of B there).
{
  my(gens6 = 9);
  ch000 = [["PX","PY","PZ","G3","G1","G2","H3","H1","H2"],
    [u+2, v+2, w+2, u*v+u+v, v*w+v+w, w*u+w+u, u*v+w, v*w+u, w*u+v], matid(9)];
  ch100 = [["IX","PX","PY","PZ","G3","G1","G2","H3","H1","H2"],
    [u, 1+2*u, v+2, w+2, v+1+u*v, v*w+v+w, w+u*w+1, v+u*w, u*v*w+1, w+u*v],
    [-1,1,0,0,0,0,0,0,0,0; 0,0,1,0,0,0,0,0,0,0; 0,0,0,1,0,0,0,0,0,0;
     -1,0,0,0,1,0,0,0,0,0; 0,0,0,0,0,1,0,0,0,0; -1,0,0,0,0,0,1,0,0,0;
     -1,0,0,0,0,0,0,1,0,0; -1,0,0,0,0,0,0,0,1,0; -1,0,0,0,0,0,0,0,0,1]];
  ch110 = [["IX","IY","PX","PY","PZ","G3","G1","G2","H3","H1","H2"],
    [u, v, 1+2*u, 1+2*v, w+2, 1+u+v, w+1+v*w, w+u*w+1, 1+u*v*w, u*w+v, v*w+u],
    [-1,0,1,0,0,0,0,0,0,0,0; 0,-1,0,1,0,0,0,0,0,0,0; 0,0,0,0,1,0,0,0,0,0,0;
     -1,-1,0,0,0,1,0,0,0,0,0; 0,-1,0,0,0,0,1,0,0,0,0; -1,0,0,0,0,0,0,1,0,0,0;
     -1,-1,0,0,0,0,0,0,1,0,0; -1,-1,0,0,0,0,0,0,0,1,0; -1,-1,0,0,0,0,0,0,0,0,1]];
  ch111 = [["IX","IY","IZ","PX","PY","PZ","G3","G1","G2","H3","H1","H2"],
    [u, v, w, 1+2*u, 1+2*v, 1+2*w, 1+u+v, 1+v+w, 1+w+u, w+u*v, u+v*w, v+w*u],
    [-1,0,0,1,0,0,0,0,0,0,0,0; 0,-1,0,0,1,0,0,0,0,0,0,0; 0,0,-1,0,0,1,0,0,0,0,0,0;
     -1,-1,0,0,0,0,1,0,0,0,0,0; 0,-1,-1,0,0,0,0,1,0,0,0,0; -1,0,-1,0,0,0,0,0,1,0,0,0;
     -1,-1,-1,0,0,0,0,0,0,1,0,0; -1,-1,-1,0,0,0,0,0,0,0,1,0; -1,-1,-1,0,0,0,0,0,0,0,0,1]];
  types6 = [["O (0,0,0)", ch000, [0,0,0], 1], ["A (1,0,0)", ch000, [1,0,0], 3], ["A' (-1,0,0)", ch000, [-1,0,0], 3],
    ["B (-2,0,0)", ch000, [-2,0,0], 3], ["C (-2,-2,-2)", ch000, [-2,-2,-2], 1], ["D (-1,-2,-2)", ch000, [-1,-2,-2], 3],
    ["E (-4,-2,-2)", ch000, [-4,-2,-2], 3], ["F (oo,0,0)", ch100, [0,0,0], 3], ["G (oo,-2,-2)", ch100, [0,-2,-2], 3],
    ["H (oo,oo,-1)", ch110, [0,0,-1], 3], ["I (oo,oo,0)", ch110, [0,0,0], 3], ["J (oo,oo,1)", ch110, [0,0,1], 3],
    ["K (oo,oo,-2)", ch110, [0,0,-2], 3], ["L (oo,oo,oo)", ch111, [0,0,0], 1]];
}
pointdata(t) =
{
  my(ch = t[2], p = t[3], names = ch[1], polys = ch[2], E = ch[3], idx = List(), N = List(), tang = 0, n);
  my(sub(f) = subst(subst(subst(f, u, u + p[1]), v, v + p[2]), w, w + p[3]));
  for (c = 1, #polys, my(f = sub(polys[c])); if (subst(subst(subst(f,u,0),v,0),w,0) == 0,
    listput(idx, c); listput(N, [polcoef(polcoef(polcoef(f,1,u),0,v),0,w), polcoef(polcoef(polcoef(f,0,u),1,v),0,w), polcoef(polcoef(polcoef(f,0,u),0,v),1,w)])));
  n = #idx;
  for (i = 1, n, for (j = i+1, n, if (matrank(Mat([N[i]~, N[j]~])) < 2, tang = 1)));
  my(worst = 100, tc = 1);
  for (s = 1, 2^n - 1,
    my(M = Mat()); for (t2 = 1, n, if (bittest(s, t2-1), M = concat(M, N[t2]~)));
    my(k = matrank(M), C = vector(n, t2, matrank(concat(M, N[t2]~)) == k), cnt = vecsum(C));
    tc = min(tc, k / cnt);
    if (s != sum(t2 = 1, n, C[t2]*2^(t2-1)), next);
    my(a = k - 1 - cnt/2, odd = 0);
    for (g = 1, 9, if (sum(t2 = 1, n, C[t2] * E[g, idx[t2]]) % 2, odd = 1));
    worst = min(worst, (1 + odd)*(a + 1) - 1));
  [vector(n, i, names[idx[i]]), worst, tc, tang];
}
{
  for (i = 1, #types6, my(r = pointdata(types6[i]));
    printf("V.6 %-14s x%d  %-36s arrangement min discrepancy %3s%s;  tangent-cone lct %s\n",
      types6[i][1], types6[i][4], Str(r[1]), Str(r[2]), if (r[4], " (not valid: shared tangent plane)", ""), r[3]));
  \\ the count: sections of O(N,N,N), N = 3n/2, vanishing to order n/2 along the three lines at infinity,
  \\ to order n/2 at O, C and the 15 points of types B, D, E, F, G (tangent-cone lct >= 3/5), and to
  \\ order n at the 13 special points on the lines (tangent-cone lct 1/2); A, A' are canonical
  my(N = 3/2, lines = 3 * (1/2)^2/2 * N, pts = (2 + 15) * (1/2)^3/6 + 13 * 1/6);
  print("V.6 count (coefficients of n^3): sections ", N^3, ", conditions <= ", lines, " (lines) + ", pts,
        " (points) = ", lines + pts, ", so P_n >= ", N^3 - lines - pts, " n^3 + O(n^2)");
}

\\ ---------------------------------------------------------------- Part 7
\\ #X(F_p) of the singular models; for a K3 with rational double points #X(F_p) = 1 + HW mod p, where
\\ HW is the Hasse-Witt invariant: the reduction is ordinary iff #X(F_p) != 1 mod p.
print("=== Part 7: V.1 and III.17 modulo p ===");
cntV1(p) =
{
  my(n = 0);
  forvec(c = vector(4, i, [0, p-1]),
    my(k = 1); while (k <= 4 && c[k] == 0, k++); if (k > 4 || c[k] != 1, next);
    if (((c[1]^2 + 12*c[4]^2)*(c[3]^2 + 12*c[4]^2) - (c[2]^2 + 12*c[4]^2)^2) % p == 0, n++));
  n;
}
cntIII17(p) =
{
  my(n = 0);
  forvec(c = vector(6, i, [0, p-1]),
    my(k = 1); while (k <= 6 && c[k] == 0, k++); if (k > 6 || c[k] != 1, next);
    my(x = c[1], y = c[2], z = c[3], u = c[4], v = c[5], w = c[6]);
    if ((x*y + x*z + y*z - u^2) % p == 0 && (x*y + x*z - v^2) % p == 0 && (x*y + y*z - w^2) % p == 0, n++));
  n;
}
{
  foreach([11, 5], p, my(a = cntV1(p), b = cntIII17(p));
    printf("p = %d:  #V.1(F_%d) = %d = %d mod %d (%s);  #III.17(F_%d) = %d = %d mod %d (%s)\n", p,
      p, a, a % p, p, if (a % p == 1, "supersingular", "ordinary"), p, b, b % p, p, if (b % p == 1, "supersingular", "ordinary")));
}

\\ ---------------------------------------------------------------- Part 8
print("=== Part 8: the Fano threefolds of degree 8 ===");
\\ II.32 contains the planes t = 0, u = e1 x, v = e2 y, w = e3 z.  Projection from the plane with all signs +:
\\ (x : ... : w) -> (t : a : b : c) = (t : u - x : v - y : w - z); the inverse solves three linear equations.
\\ (Fresh variable names: earlier parts assign to a, c, t, A, ...)
{
  my(Q32 = [x8^2 + y8*t8 - u8^2, y8^2 + z8*t8 - v8^2, z8^2 + x8*t8 - w8^2]);
  my(onplane = substvec(Q32, [t8, u8, v8, w8], [0, x8, y8, z8]));
  my(M = [-2*a8, t8, 0; 0, -2*b8, t8; t8, 0, -2*c8], s = matsolve(M, [a8^2; b8^2; c8^2]));
  my(back = substvec(Q32, [x8, y8, z8, u8, v8, w8], [s[1,1], s[2,1], s[3,1], s[1,1] + a8, s[2,1] + b8, s[3,1] + c8]));
  print("II.32: the plane lies on X: ", onplane == [0,0,0], ";  det of the inverse system = ", factor(matdet(M)),
        ";  the inverse lands on X: ", back == [0,0,0]);
}
\\ III.12 in the coordinates A = x+y+z+t, B = x+y-z-t, C = x-y+z-t, D = x-y-z+t is diagonal.
{
  my(x = (A8+B8+C8+D8)/4, y = (A8+B8-C8-D8)/4, z = (A8-B8+C8-D8)/4, tt = (A8-B8-C8+D8)/4);
  print("III.12: 8(xy+zt), 8(xz+yt), 8(xt+yz) = ", [8*(x*y + z*tt), 8*(x*z + y*tt), 8*(x*tt + y*z)], "  (A, B, C, D = A8, B8, C8, D8)");
}
\\ The 7 associated points (columns of the coefficient matrices) and their collinear triples.
colltriples(P) = { my(n = #P, T = List()); for (i = 1, n, for (j = i+1, n, for (k = j+1, n, if (matdet(Mat([P[i]~, P[j]~, P[k]~])) == 0, listput(T, [i,j,k]))))); Vec(T); }
{
  my(V27 = [[1,0,1],[1,1,0],[0,1,1],[1,1,1],[-1,0,0],[0,-1,0],[0,0,-1]],
     H12 = [[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1],[-8,0,0],[0,-8,0],[0,0,-8]]);
  foreach([["V.27 (x,y,z,t,u,v,w)", V27], ["III.12 (A,B,C,D,u,v,w)", H12]], e,
    my(c = colltriples(e[2]));
    print(e[1], ": collinear triples ", c, ";  triples through each point ", vector(7, i, #select(T -> setsearch(Set(T), i), c))));
}
\\ V.27 with a = 1 (over Qbar): the dP4 fibration by the P^4's Lambda_l in Q1 - Q2, and the conic bundle
\\ on its generic fibre cut out by the planes of the rank-4 cone Q1|Lambda_l.
{
  my(c = (1 - l8^2)/4, x = (p8 + l8*q8)/2, z = (p8 - l8*q8)/2, u = (l8*p8 + q8)/2, v = (l8*p8 - q8)/2);
  my(Q1 = x^2 + y8^2 + t8^2 - u^2, Q2 = y8^2 + z^2 + t8^2 - v^2, Q3 = z^2 + x^2 + t8^2 - w8^2);
  my(Y = (m8*(p8 - q8) - c*(p8 + q8)/m8)/2, T = (m8*(p8 - q8) + c*(p8 + q8)/m8)/(2*I), Aq = substvec(Q3, [y8, t8], [Y, T]) + w8^2);
  my(dA = poldisc(subst(Aq, q8, 1), p8));
  print("V.27: Q1 - Q2 on Lambda_l = ", Q1 - Q2, ";  Q1 on the planes = ", substvec(Q1, [y8, t8], [Y, T]));
  print("V.27: conic w8^2 = A(p,q); its discriminant factors as ", factor(numerator(dA)));
  print("V.27: at m = (1+l)/2: A = ", subst(Aq, m8, (1 + l8)/2), " = (p + l q)^2/4: ", subst(Aq, m8, (1 + l8)/2) == (p8 + l8*q8)^2/4);
}
quit;
