\\ Companion to arithmetica-methods.typ: exact checks of the maps obtained from Diophantus' solutions.
\\ Run from the repository root:
\\     gp -q -s 1G arithmetica-methods.gp < /dev/null > results/arithmetica-methods-gp.txt
\\
\\ For each problem: X is given by equations E in the problem's unknowns; phi is a vector of rational functions
\\ in the parameters that the rules (i) and (ii) of the note introduce.  The checks:
\\  - phi lands on X: E(phi) = 0 identically;
\\  - the rank of the Jacobian matrix of phi over Q(parameters): equal to dim X iff phi is dominant (X is
\\    irreducible), and otherwise the dimension of the image;
\\  - for a birational phi, an inverse psi with psi(phi) = identity (so phi is generically injective, and
\\    being dominant, birational);
\\  - Diophantus' own numbers are phi at his values of the parameters.

\\ variables: the problem's unknowns, then the parameters
\\ zs2, zs1 (the unknown parameters of a fibre) come first: highest priority; zg1, zg2 (a generic point) last
VARS0 = [zs2, zs1, A, B, C, p, b, h, r, z, u, v, w, c, x, y, la, mu, nu, s, t, k, m, n, ka, si, ta, a, zg1, zg2];

\\ E(phi) = 0?
onX(E, vars, phi) = substvec(E, vars, phi) == vector(#E);
\\ rank of the Jacobian matrix of phi with respect to the parameters
phirank(phi, pars) = matrank(matrix(#phi, #pars, i, j, deriv(phi[i], pars[j])));
\\ psi(phi) = the parameters?
inverseok(psi, vars, phi, pars) = substvec(psi, vars, phi) == pars;

\\ The degree of a map phi with two parameters, computed exactly at the generic point P = phi(zg1, zg2):
\\ the parameters (zs1, zs2) with phi(zs1, zs2) = P.  A resultant eliminates zs2; for every irreducible factor F
\\ of it over Q(zg1, zg2), zs1 = a root of F (in the field Q(zg1, zg2)[zs1]/F), zs2 is the common root of the
\\ equations, and the point is counted (deg F times) only if every coordinate of phi equals P there.
fibredeg(phi, pars) =
{
  my(P = substvec(phi, pars, [zg1, zg2]), F = substvec(phi, pars, [zs1, zs2]), eqs, R, cnt = 0, found = 0);
  eqs = vector(#F, i, numerator(F[i] - P[i]));
  for (i = 1, #eqs, for (j = i + 1, #eqs, if (!found,
    R = polresultant(eqs[i], eqs[j], zs2);
    if (R != 0 && poldegree(R, zs1) > 0, found = [i, j]))));
  if (!found, error("fibredeg: no pair of equations with a nonzero resultant"));
  my(fa = factor(R)[, 1]);
  foreach(fa~, f, if (poldegree(f, zs1) > 0,
    my(sK = Mod(zs1, f), gg = 0);
    for (i = 1, #eqs, gg = gcd(gg, subst(eqs[i], zs1, sK)));
    if (poldegree(gg, zs2) == 1,
      my(tK = -polcoef(gg, 0, zs2) / polcoef(gg, 1, zs2), ok = 1);
      for (i = 1, #F, my(d = subst(subst(denominator(F[i]), zs1, sK), zs2, tK));
        if (d == 0, ok = 0, if (subst(subst(numerator(F[i]), zs1, sK), zs2, tK) / d != P[i], ok = 0)));
      if (ok, cnt += poldegree(f, zs1)),
      if (poldegree(gg, zs2) > 1, error("fibredeg: several zs2 for one zs1")))));
  cnt;
}

report(name, E, vars, phi, pars, dimX, psi, dio, dioval) =
{
  my(r = phirank(phi, pars), ok = onX(E, vars, phi));
  printf("%s: phi lands on X: %s;  rank %d (dim X = %d): %s", name, if (ok, "yes", "NO"), r, dimX,
    if (r == dimX, "dominant", Str("image of dimension ", r)));
  if (psi != 0, printf(";  inverse: %s", if (inverseok(psi, vars, phi, pars), "verified (birational)", "FAILS")));
  if (dio != 0, printf(";  Diophantus' parameters %s give %s", Str(dio), Str(substvec(phi, pars, dio)[1..#dioval]));
    if (substvec(phi, pars, dio)[1..#dioval] != dioval, printf(" -- EXPECTED %s", Str(dioval))));
  print();
}

\\ ---------------------------------------------------------------- II.20
\\ x^2 + y and y^2 + x squares; A = first number, B = second, A^2 + B = u^2, B^2 + A = v^2.
\\ Diophantus: A = x, B = 2x + 1 (so A^2 + B = (x + 1)^2), then 4x^2 + 5x + 1 = (2x - 2)^2.
\\ Rule (i): B = 2 la x + la^2, and v = 2 la x + mu.  (The preprint, Section 2.)
{
  my(E = [A^2 + B - u^2, B^2 + A - v^2], vars = [A, B, u, v]);
  \\ the preprint prints the denominator as 4 la^3 - 2 la mu + 1: a slip, since (2 la x + mu)^2 = 4 la^2 x^2 + 4 la mu x + mu^2
  my(x0 = (mu^2 - la^4) / (4*la^3 - 4*la*mu + 1));
  my(phi = [x0, 2*la*x0 + la^2, x0 + la, 2*la*x0 + mu]);
  report("II.20", E, vars, phi, [la, mu], 2, [u - A, v - 2*(u - A)*A], [1, -2], [3/13, 19/13]);
}

\\ ---------------------------------------------------------------- II.21
\\ x^2 - y and y^2 - x squares; A^2 - B = u^2, B^2 - A = v^2.
\\ Diophantus: A = x + 1, B = 2x + 1 (so A^2 - B = x^2), then 4x^2 + 3x = 9x^2, x = 3/5: numbers 8/5, 11/5.
\\ In general A = x + la, B = 2 la x + la^2 gives A^2 - B = x^2 and
\\     B^2 - A = 4 la^2 x^2 + (4 la^3 - 1) x + la^4 - la.
\\ His square 9x^2 = (mu x)^2 works because the constant term vanishes at la = 1.
\\ Level L (reading (a)): la = 1 kept, the square (mu x)^2 with mu free: lines through the point x = 0 of one conic.
\\ Level T (reading (b)): la free, and the square (2 la x + nu)^2 cancels the x^2 term, as in II.20.
{
  my(E = [A^2 - B - u^2, B^2 - A - v^2], vars = [A, B, u, v]);
  my(xb = 3 / (mu^2 - 4));
  my(phib = [xb + 1, 2*xb + 1, xb, mu*xb]);
  report("II.21, level L", E, vars, phib, [mu], 2, 0, [3], [8/5, 11/5]);
  \\ the image of (a) is the conic A - u = 1 of the conic bundle A - u = la
  print("II.21, level L: the image lies on the conic A - u = 1: ", if (substvec(A - u, vars, phib) == 1, "yes", "NO"));
  my(xa = (nu^2 - la^4 + la) / (4*la^3 - 1 - 4*la*nu));
  my(phia = [xa + la, 2*la*xa + la^2, xa, 2*la*xa + nu]);
  report("II.21, level T", E, vars, phia, [la, nu], 2, [A - u, v - 2*(A - u)*u], 0, 0);
  \\ Level R (reading (c)): rule (ii) for the implicit condition of the second step, la^4 - la = s^2.  With la = 1/t and
  \\ t = -T this is Y^2 = T^3 + 1 (Y = s t^2).  Rank 0 (2-descent: upper bound 0), torsion Z/6, so
  \\ la = -1/T runs over the T-coordinates of the six torsion points (T = oo gives la = 0).
  my(Ec = ellinit([0, 0, 0, 0, 1]), rk = ellrank(Ec), g0 = elltors(Ec)[3][1], tors = vector(6, k, ellmul(Ec, g0, k)));
  my(las = Set(apply(P -> if (P == [0], 0, if (P[1] == 0, "oo", -1/P[1])), tors)));
  printf("II.21, level R: la^4 - la = s^2 is Y^2 = T^3 + 1: rank between %d and %d, torsion %s; la in %s\n", rk[1], rk[2], Str(elltors(Ec)[2]), Str(las));
  \\ positivity: A = x + la, B = 2 la x + la^2 both > 0?  For la = -1/2: A = x - 1/2, B = 1/4 - x.
  printf("II.21, level R: la = -1/2 gives A + B = %s, with A > 0 forcing B < -1/4\n", Str((x - 1/2) + (1/4 - x)));
}
\\ ---------------------------------------------------------------- II.22
\\ A^2 + (A + B) and B^2 + (A + B) squares.  Diophantus: A = x, B = x + 1 (so A^2 + A + B = (x + 1)^2), then
\\ x^2 + 4x + 2 = (x - 2)^2, x = 1/4: numbers 1/4, 5/4.
\\ Level L: A^2 + A + B = (x + la)^2 gives B = (2 la - 1) x + la^2; the second square is ((2 la - 1) x + mu)^2,
\\ with the leading coefficient that cancels the x^2 term (his (x - 2)^2 at la = 1, mu = -2).
{
  my(E = [A^2 + A + B - u^2, B^2 + A + B - v^2], vars = [A, B, u, v]);
  my(x0 = (mu^2 - la^4 - la^2) / (2*(2*la - 1)*(la^2 - mu) + 2*la));
  my(phi = [x0, (2*la - 1)*x0 + la^2, x0 + la, (2*la - 1)*x0 + mu]);
  report("II.22", E, vars, phi, [la, mu], 2, [u - A, v - (2*(u - A) - 1)*A], [1, -2], [1/4, 5/4]);
}

\\ ---------------------------------------------------------------- II.23
\\ A^2 - (A + B) and B^2 - (A + B) squares.  Diophantus: A = x, B = x + 1 (so B^2 - A - B = x^2), then
\\ x^2 - 2x - 1 = (x - 3)^2, x = 5/2: numbers 5/2, 7/2.
\\ Level L: B^2 - A - B = (B - la)^2 gives B = (x + la^2) / (2 la - 1) (his x + 1 at la = 1); the second square
\\ is (x + mu)^2 (his (x - 3)^2 at mu = -3).
{
  my(E = [A^2 - A - B - u^2, B^2 - A - B - v^2], vars = [A, B, u, v]);
  my(x0 = -(mu^2 + la^2 / (2*la - 1)) / (1 + 1 / (2*la - 1) + 2*mu));
  my(B0 = (x0 + la^2) / (2*la - 1));
  my(phi = [x0, B0, x0 + mu, B0 - la]);
  report("II.23", E, vars, phi, [la, mu], 2, [B - v, u - A], [1, -3], [5/2, 7/2]);
}

\\ ---------------------------------------------------------------- II.24
\\ (A + B)^2 + A and (A + B)^2 + B squares.  Diophantus: 1 + 3 and 1 + 8 are squares; numbers 3x^2, 8x^2 with sum x,
\\ so 11 x^2 = x, x = 1/11: numbers 3/121, 8/121.
\\ Level L, rule (ii) for the stated condition: 3 = s^2 - 1, 8 = t^2 - 1 (s, t = 2, 3); numbers (s^2 - 1) x^2,
\\ (t^2 - 1) x^2 with sum x.
{
  my(E = [(A + B)^2 + A - u^2, (A + B)^2 + B - v^2], vars = [A, B, u, v]);
  my(x0 = 1 / (s^2 + t^2 - 2));
  my(phi = [(s^2 - 1)*x0^2, (t^2 - 1)*x0^2, s*x0, t*x0]);
  report("II.24", E, vars, phi, [s, t], 2, [u / (A + B), v / (A + B)], [2, 3], [3/121, 8/121]);
}

\\ ---------------------------------------------------------------- II.25
\\ (A + B)^2 - A and (A + B)^2 - B squares.  Diophantus: 16 - 12 and 16 - 7 are squares; numbers 12x^2, 7x^2, square
\\ of the sum 16x^2, so 19 x^2 = 4x, x = 4/19: numbers 192/361, 112/361.
\\ Level L: 16 = k^2 is free (rule (i)), 12 = k^2 - s^2 and 7 = k^2 - t^2 (rule (ii), stated); numbers
\\ (k^2 - s^2) x^2, (k^2 - t^2) x^2 with sum k x.  Scaling (k, s, t) does not change the numbers, so k = 1, and
\\ Diophantus' (k, s, t) = (4, 2, 3) becomes (s, t) = (1/2, 3/4).
{
  my(E = [(A + B)^2 - A - u^2, (A + B)^2 - B - v^2], vars = [A, B, u, v]);
  my(x0 = 1 / (2 - s^2 - t^2));
  my(phi = [(1 - s^2)*x0^2, (1 - t^2)*x0^2, s*x0, t*x0]);
  report("II.25", E, vars, phi, [s, t], 2, [u / (A + B), v / (A + B)], [1/2, 3/4], [192/361, 112/361]);
}

\\ ---------------------------------------------------------------- II.30
\\ A B + (A + B) and A B - (A + B) squares.  Diophantus: m^2 + n^2 +- 2mn are squares; m, n = 2, 3; product 13 x^2,
\\ sum 12 x^2; the product being 13 x^2, the numbers are x, 13x; so 14 x = 12 x^2, x = 7/6: numbers 7/6, 91/6.
\\ Level L: m, n free, and the split of the product into factors free: numbers ka x, (m^2 + n^2) x / ka, with sum
\\ 2 m n x^2.  Scaling (m, n, ka) does not change the numbers, so n = 1, and Diophantus' (m, n, ka) = (2, 3, 1)
\\ becomes (m, ka) = (2/3, 1/3).
{
  my(E = [A*B + A + B - u^2, A*B - A - B - v^2], vars = [A, B, u, v]);
  my(x0 = (ka + (m^2 + 1) / ka) / (2*m));
  my(phi = [ka*x0, (m^2 + 1)*x0 / ka, (m + 1)*x0, (m - 1)*x0]);
  report("II.30", E, vars, phi, [m, ka], 2, [(u + v) / (u - v), 2*A / (u - v)], [2/3, 1/3], [7/6, 91/6]);
}

\\ ---------------------------------------------------------------- IV.13
\\ A + 1, B + 1, A + B + 1 and B - A + 1 squares (r, s, w, z).
\\ Diophantus: A = 9x^2 + 6x = (3x + 1)^2 - 1 ("any square less 1"); the factors 9x + 6 and x of A give
\\ B + 1 = (4x + 3)^2 and A + B + 1 = (5x + 3)^2; then B - A + 1 = 7x^2 + 18x + 9 = (3 - 3x)^2, x = 18:
\\ numbers 3024, 5624.
\\ Level L: the last step cancels the constant term, which needs the square to be (al x + 1)^2; al is absorbed
\\ into x (x' = 3x).  Then A = x(x + 2), the factors are ka (x + 2) and x / ka (Diophantus' ka = 3), and the
\\ last square is (ka + nu x)^2 (Diophantus' nu = -1).
{
  my(E = [A + 1 - r^2, B + 1 - s^2, A + B + 1 - w^2, B - A + 1 - z^2], vars = [A, B, r, s, w, z]);
  my(b2 = (ka - 1/ka)^2/4 - 1, b1 = ka^2 - 3, x0 = (2*ka*nu - b1) / (b2 - nu^2));
  my(f = ka*(x0 + 2), g0 = x0 / ka);
  my(phi = [x0^2 + 2*x0, ((f - g0)/2)^2 - 1, x0 + 1, (f - g0)/2, (f + g0)/2, ka + nu*x0]);
  report("IV.13", E, vars, phi, [ka, nu], 2, [(r - 1) / (w - s), (z - (r - 1) / (w - s)) / (r - 1)], [3, -1], [3024, 5624]);
}

\\ ---------------------------------------------------------------- IV.32
\\ Divide n into three parts P1 + P2 + P3 = n with P1 P2 - P3 = u^2, P1 P2 + P3 = v^2.  (The preprint, Section 7.)
\\ Diophantus (n = 6): second part 2 fails; he needs (P2 + 1)/(P2 - 1) a square ratio, takes 4:1, so P2 = 5/3; the
\\ double equation 260 - 24x, 65 - 24x squares, with 195 = 15 * 13, gives x = 8/3: parts 5/3, 5/3, 8/3.
\\ Level L (the condition is stated): P2 = (t^2 + 1)/(t^2 - 1); with D = P2 (n - P2), t^2 v^2 - u^2 = (t^2 - 1) D,
\\ and t v + u = la (the free split of the double equation).  Diophantus: (t, la) = (2, 5), n = 6.
{
  my(E = [A*B - C - u^2, A*B + C - v^2], vars = [A, B, C, u, v]);   \\ A = n - B - C is substituted below
  my(y0 = (t^2 + 1)/(t^2 - 1), D = y0*(n - y0), u0 = (la - (t^2 - 1)*D/la)/2, v0 = (la + (t^2 - 1)*D/la)/(2*t));
  my(z0 = (D - u0^2)/(y0 + 1));
  my(phi = [n - y0 - z0, y0, z0, u0, v0]);
  my(phi6 = substvec(phi, [n], [6]));
  report("IV.32", E, vars, phi, [t, la], 2, 0, 0, 0);
  printf("IV.32: Diophantus' (n, t, la) = (6, 2, 5) give %s\n", Str(substvec(phi6, [t, la], [2, 5])[1..3]));
  my(t0 = getwalltime(), d = fibredeg(phi, [t, la]));
  printf("IV.32: degree of phi %d (exact, generic point, n symbolic)   [%d ms]\n", d, getwalltime() - t0);
}

\\ ---------------------------------------------------------------- VI.3, VI.4, VI.5
\\ A right triangle (legs p, b, hypotenuse h) with area + a, area - a, a - area a square u^2.
\\ Diophantus forms the auxiliary triangle from (m, 1/m): legs 2, m^2 - 1/m^2 (area m^2 - 1/m^2), and a number N
\\ with a (N^2 - area), a (area - N^2), a (area + N^2) a square; the triangle is then (2, m^2 - 1/m^2, m^2 + 1/m^2) x.
\\  VI.3 (a = 5): N = m + 10/m; 100 m^2 + 505 = (10 m + 5)^2, m = 24/5, N = 413/60.
\\  VI.4 (a = 6): N = m - 3/m; 36 m^2 - 60 = (6 m - 2)^2, m = 8/3.
\\  VI.5 (a = 10): N = 1/m + 5 m; 65 m^2 + 25 = (8 m + 5)^2, m = 80.
\\ The 10, 3, 5 make a square appear (2 a c a square), which the text does not state.  Level L keeps them: then the
\\ construction works only if a is in Diophantus' square class, and one parameter remains.  Level R: c = si^2/(2a),
\\ and the last square has a free second coefficient.
phiVI(kind, S, T) =
{
  my(c, m0, x0, N);
  if (kind == 3, c = S^2/(2*a); m0 = (a*(c^2 + 1) - T^2)/(2*S*T); x0 = a*m0/(S*m0 + T); N = m0 + c/m0);
  if (kind == 4, c = S^2/(2*a); m0 = (a*(c^2 + 1) + T^2)/(2*S*T); x0 = a*m0/(S*m0 - T); N = m0 - c/m0);
  if (kind == 5, c = S^2/(2*a); m0 = 2*T*S/(a*(1 + c^2) - T^2); x0 = a/(T*m0 + S); N = 1/m0 + c*m0);
  [2*x0, (m0^2 - 1/m0^2)*x0, (m0^2 + 1/m0^2)*x0, N*x0];
}
\\ The degree at level R, exactly at the generic point P = phiVI(zg1, zg2), a symbolic.  P determines x = p/2,
\\ m^2 = (b + h)/p and N = u/x; then c (or k) is determined by m and N, si^2 = 2 a c, and the last parameter by x.
\\ So the preimages are among m = +-m0, si = +-sqrt(2 a c); each candidate is tested (the pair with m = -m0 in
\\ the quadratic extension by sqrt(2 a c), which covers both conjugates at once).
fibreVI(kind) =
{
  my(P = phiVI(kind, zg1, zg2), x = P[1]/2, N = P[4]/x, m2 = (P[2] + P[3])/P[1], cnt = 0, m0, c0 = zg1^2/(2*a));
  m0 = if (kind == 5, 2*zg2*zg1/(a*(1 + c0^2) - zg2^2), if (kind == 3, (a*(c0^2 + 1) - zg2^2)/(2*zg1*zg2), (a*(c0^2 + 1) + zg2^2)/(2*zg1*zg2)));
  if (m0^2 != m2, error("m^2 is not (b + h)/p"));
  foreach([m0, -m0], mm, my(c = if (kind == 5, (N*mm - 1)/mm^2, if (kind == 3, mm*(N - mm), mm*(mm - N))), D = 2*a*c, sis);
    sis = if (D == zg1^2, [zg1, -zg1], [Mod(zs1, zs1^2 - D)]);
    foreach(sis, S, my(Tl = if (kind == 3, a*mm/x - S*mm, if (kind == 4, S*mm - a*mm/x, (a/x - S)/mm)));
      if (iferr(phiVI(kind, S, Tl) == P, E, 0), cnt += if (type(S) == "t_POLMOD", 2, 1))));
  cnt;
}
{
  my(Es = [[p^2 + b^2 - h^2, p*b/2 + a - u^2], [p^2 + b^2 - h^2, p*b/2 - a - u^2], [p^2 + b^2 - h^2, a - p*b/2 - u^2]]);
  my(dio = [[5, 10, 5], [6, 6, 2], [10, 10, 16]], vars = [p, b, h, u]);
  for (kd = 3, 5, my(E = Es[kd - 2], phi = phiVI(kd, si, if (kd == 5, ta, nu)), pars = [si, if (kd == 5, ta, nu)], t0 = getwalltime());
    report(Str("VI.", kd, ", level R"), E, vars, phi, pars, 2, 0, 0, 0);
    my(d = dio[kd - 2], tri = substvec(phi, concat([a], pars), d));
    printf("VI.%d: Diophantus' (a, %s, %s) = %s give the triangle %s\n", kd, Str(pars[1]), Str(pars[2]), Str(d), Str(tri[1..3]));
    printf("VI.%d, level R: degree %d (exact, generic point, a symbolic)   [%d ms]\n", kd, fibreVI(kd), getwalltime() - t0);
    \\ level L: Diophantus' a and first coefficient kept, the second coefficient free: a curve
    my(phiL = substvec(phi, [a, pars[1]], [d[1], d[2]]));
    report(Str("VI.", kd, ", level L (a = ", d[1], ")"), substvec(E, [a], [d[1]]), vars, phiL, [pars[2]], 2, 0, [d[3]], tri[1..1]));
}

\\ ================================================================ Batch 2: K3 surfaces
\\ A K3 surface is not unirational, so every map from a rational parameter space has image of dimension <= 1.
print("--- K3 surfaces ---");

\\ III.17: AB + A + B, AB + A, AB + B squares (u, v, w).  Diophantus: A = x, B = 4x - 1 (AB + A = 4x^2); the double
\\ equation 4x^2 + 4x - 1, 4x^2 + 3x - 1 with difference x = 4x . 1/4 gives x = 65/224: numbers 65/224, 9/56.
\\ Level L: B = t^2 x - 1 (the stated condition AB + A = square), v = t x; the split u + w = 2t x, u - w = 1/(2t) is
\\ the one that cancels x^2 (forced).  (The preprint, Section 5.)
{
  my(E = [A*B + A + B - u^2, A*B + A - v^2, A*B + B - w^2], vars = [A, B, u, v, w]);
  my(x0 = (16*t^2 + 1)/(16*t^4 - 8*t^2));
  my(phi = [x0, t^2*x0 - 1, t*x0 + 1/(4*t), t*x0, t*x0 - 1/(4*t)]);
  report("III.17", E, vars, phi, [t], 2, 0, [2], [65/224, 9/56]);
  printf("III.17: the curve is a section of the elliptic fibration v/A = t: %s\n", if (substvec(v/A, vars, phi) == t, "yes", "NO"));
}

\\ III.18: AB - A, AB - B, AB - A - B squares (v, w, u).  Diophantus: A = x + 1, B = 4x (AB - B = 4x^2); difference
\\ 4x = 4x . 1 gives x = 5/4: numbers 9/4, 5.
\\ Level L: B = t^2 x, w = t x; the split v + u = 2t x, v - u = t/2 (forced, as in III.17).
{
  my(E = [A*B - A - v^2, A*B - B - w^2, A*B - A - B - u^2], vars = [A, B, u, v, w]);
  my(x0 = (16 + t^2)/(8*t^2 - 16));
  my(phi = [x0 + 1, t^2*x0, t*x0 - t/4, t*x0 + t/4, t*x0]);
  report("III.18", E, vars, phi, [t], 2, 0, [2], [9/4, 5]);
}

\\ IV.18: x^3 + y = u^3, x + y^2 = v^2.  Diophantus fixes u, takes v = x^3 + u^3, and needs 4u^3 a square, so u = t^2
\\ (the stated condition); then x = 1/(2t^3).  He has u = 4, t = 2.  (The preprint, Section 6.)
{
  my(E = [x^3 + y - u^3, x + y^2 - v^2], vars = [x, y, u, v]);
  my(x0 = 1/(2*t^3));
  my(phi = [x0, t^6 - x0^3, t^2, x0^3 + t^6]);
  report("IV.18", E, vars, phi, [t], 2, 0, [2], [1/16, 262143/4096]);
}

\\ IV.26: AB + A, AB + B cubes.  Diophantus: A = m^3 x ("of the form m^3 x", m = 2), B = x^2 - 1 (AB + A = m^3 x^3);
\\ AB + B = (m x - 1)^3 gives 13x^2 = 14x, x = 14/13: numbers 112/13, 27/169.  Level L: m free.
{
  my(E = [A*B + A - u^3, A*B + B - v^3], vars = [A, B, u, v]);
  my(x0 = (m^3 + 3*m)/(3*m^2 + 1));
  my(phi = [m^3*x0, x0^2 - 1, m*x0, m*x0 - 1]);
  report("IV.26", E, vars, phi, [m], 2, 0, [2], [112/13, 27/169]);
}

\\ IV.27: AB - A, AB - B cubes.  Diophantus first tries 8x, x^2 - 1 ("impossible": a negative value), then A = m^3 x + 1,
\\ B = x^2 (AB - B = m^3 x^3); AB - A = (m x - 1)^3, x = 14/13: numbers 125/13, 196/169.  Level L: m free.
{
  my(E = [A*B - A - v^3, A*B - B - u^3], vars = [A, B, u, v]);
  my(x0 = (m^3 + 3*m)/(3*m^2 + 1));
  my(phi = [m^3*x0 + 1, x0^2, m*x0, m*x0 - 1]);
  report("IV.27", E, vars, phi, [m], 2, 0, [2], [125/13, 196/169]);
}

\\ IV.28: AB + (A + B), AB - (A + B) cubes.  Diophantus: the cubes on z + 1, z - 1; (1/4 difference)^2 - 1/2 sum must be
\\ a square: 9z^4 - 4z^3 + 6z^2 - 12z + 1 = (3z^2 - 6z + 1)^2, z = 9/8; then sum and product, and the numbers.
\\ Level L: sides z + k, z - k (the symmetric choice is needed for the constant term to be a square); the square
\\ (3k z^2 - 6z/k + k^3)^2 is the one that leaves a linear equation, z = 9/(8k^2).
{
  my(E = [A*B + A + B - u^3, A*B - A - B - v^3], vars = [A, B, u, v]);
  my(z0 = 9/(8*k^2), c1 = (z0 + k)^3, c2 = (z0 - k)^3, S = (c1 - c2)/2, d = (3*k*z0^2 - 6*z0/k + k^3)/2);
  my(phi = [S/2 + d, S/2 - d, z0 + k, z0 - k]);
  report("IV.28", E, vars, phi, [k], 2, 0, [1], [91/64, 27/8]);
}

\\ V.1: A, B, C in geometric progression (AC = B^2), each minus a a square.  Diophantus (a = 12): a square exceeding 12
\\ by a square, 42 1/4 (II.10); A = 42 1/4, C = x^2, B = 6 1/2 x; the double equation x^2 - 12, 6 1/2 x - 12 with the
\\ factors x, x - 6 1/2 gives 6 1/2 x - 12 = 169/16, x = 361/104.
\\ Level L: s0^2 - a = r0^2 generically (II.10): s0 = (ka + a/ka)/2; the split is forced; x = (s0^2/4 + a)/s0.
{
  my(E = [A*C - B^2, A - a - r^2, B - a - s^2, C - a - w^2], vars = [A, B, C, r, s, w]);
  my(s0 = (ka + a/ka)/2, r0 = (ka - a/ka)/2, x0 = (s0^2/4 + a)/s0);
  my(phi = [s0^2, s0*x0, x0^2, r0, s0/2, x0 - s0/2]);
  report("V.1", E, vars, phi, [ka], 2, 0, 0, 0);
  printf("V.1: Diophantus' (a, ka) = (12, 12) give %s\n", Str(substvec(phi, [a, ka], [12, 12])[1..3]));
}

\\ V.2: the same with + a.  Diophantus (a = 20): 16 + 20 = 36 gives 4x + 20 = 4, "absurd" (the 4 must exceed 20);
\\ he backtracks to a square s0^2 > 4a with s0^2 + 20 a square: (m + 9)^2 + 20 = (m - 11)^2, m = 1/2, s0 = 19/2, so the
\\ numbers are 90 1/4, 9 1/2 x, x^2, and 9 1/2 x + 20 = (19/4)^2 gives x = 41/152.
\\ Level L: s0^2 + a = r0^2 generically: s0 = (a/ka - ka)/2 (Diophantus' ka = r0 - s0 = 1); x = (s0^2/4 - a)/s0.
\\ (The condition s0^2 > 4a is a positivity condition, recorded but not used.)
{
  my(E = [A*C - B^2, A + a - r^2, B + a - s^2, C + a - w^2], vars = [A, B, C, r, s, w]);
  my(s0 = (a/ka - ka)/2, r0 = (a/ka + ka)/2, x0 = (s0^2/4 - a)/s0);
  my(phi = [s0^2, s0*x0, x0^2, r0, s0/2, x0 - s0/2]);
  report("V.2", E, vars, phi, [ka], 2, 0, 0, 0);
  printf("V.2: Diophantus' (a, ka) = (20, 1) give %s\n", Str(substvec(phi, [a, ka], [20, 1])[1..3]));
}

\\ III.14: AB + C^2, BC + A^2, CA + B^2 squares (homogeneous; C = 1).  Diophantus: A = x, B = 4x + 4, C = 1 make two
\\ conditions squares, (2x + 1)^2 and (x + 2)^2; then x + (4x + 4)^2 = (4x - 5)^2, x = 9/73: numbers 9, 328, 73.
\\ The second number is forced (both squares of linear forms need al^3 = 8); level L: the last square (4x + nu)^2.
{
  my(E = [A*B + 1 - u^2, B + A^2 - v^2, A + B^2 - w^2], vars = [A, B, u, v, w]);
  my(x0 = (nu^2 - 16)/(33 - 8*nu));
  my(phi = [x0, 4*x0 + 4, 2*x0 + 1, x0 + 2, 4*x0 + nu]);
  report("III.14", E, vars, phi, [nu], 2, 0, [-5], [9/73, 328/73]);
}

\\ VI.17: a right triangle with area + hypotenuse a square and perimeter a cube.  Diophantus: area x, hypotenuse
\\ s^2 - x, legs 2, x (the leg 2 is forced: the x must cancel in the perimeter, which becomes s^2 + 2); s^2 + 2 a cube:
\\ (m + 1)^2 + 2 = (m - 1)^3 gives m = 4, s = 5, cube 27; then (25 - x)^2 = x^2 + 4, x = 621/50.
\\ s^2 + 2 = c^3 is an elliptic curve of rank 1; Diophantus' method gives only (s, c) = (5, 3).  So a single point.
{
  my(E = [p^2 + b^2 - h^2, p*b/2 + h - u^2, p + b + h - c^3], vars = [p, b, h, u, c]);
  my(x0 = 621/50, P = [2, x0, 25 - x0, 5, 3]);
  printf("VI.17: Diophantus' point %s lies on X: %s\n", Str(P[1..3]), if (substvec(E, vars, P) == vector(3), "yes", "NO"));
  my(Ec = ellinit([0, 0, 0, 0, -2]), rk = ellrank(Ec));
  printf("VI.17: s^2 = c^3 - 2: rank between %d and %d, torsion %s; (3, 5) on it: %s\n", rk[1], rk[2], Str(elltors(Ec)[2]), ellisoncurve(Ec, [3, 5]));
}

\\ VI.19: area + one leg a square, perimeter a cube.  Diophantus: the triangle formed from the odd number 2x + 1, divided
\\ by x + 1: legs (2x + 1)/(x + 1), 2x, hypotenuse (2x^2 + 2x + 1)/(x + 1); area + leg = 2x + 1, perimeter = 4x + 2;
\\ a cube double of a square, "of course 8", so 4x + 2 = 8, x = 3/2.  Level L: the cube (2k^2)^3 = 2 (2k^3)^2.
{
  my(E = [p^2 + b^2 - h^2, p*b/2 + p - u^2, p + b + h - c^3], vars = [p, b, h, u, c]);
  my(x0 = 2*k^6 - 1/2);
  my(phi = [(2*x0 + 1)/(x0 + 1), 2*x0, (2*x0^2 + 2*x0 + 1)/(x0 + 1), 2*k^3, 2*k^2]);
  report("VI.19", E, vars, phi, [k], 2, 0, [1], [8/5, 3]);
}

\\ VI.22: perimeter a cube, perimeter + area a square.  Diophantus: perimeter P = 64 (both a square and a cube), area m;
\\ the triangle is rational iff m^2 - (3/2) P^2 m + P^4/16 is a square, and m + P must be a square.  The double
\\ equation (the second multiplied by P^3/16) has difference m (m - K), K = (3/2) P^2 + P^3/16; the split with factors
\\ m, m - K gives m = 7680, impossible; the split mu m, (m - K)/mu with mu = 2K/P^2 (so that the constants agree) gives
\\ the area.  Level L: P = k^6 (the stated condition); Diophantus has k = 2.
{
  my(E = [p^2 + b^2 - h^2, p + b + h - c^3, p + b + h + p*b/2 - u^2], vars = [p, b, h, c, u]);
  my(P = k^6, K = 3/2*P^2 + P^3/16, mu0 = 2*K/P^2, de = (mu0 - 1/mu0)/2);
  my(m0 = (P^3/16 - P^2/2*de)/de^2, u2 = de*m0 + P^2/4, u1 = (mu0*m0 + (m0 - K)/mu0)/2);
  my(S2 = (P^2 + 4*m0)/(2*P), rt = 2*u1/P);
  my(phi = [(S2 + rt)/2, (S2 - rt)/2, (P^2 - 4*m0)/(2*P), k^2, 4*u2/k^9]);
  report("VI.22", E, vars, phi, [k], 2, 0, 0, 0);
  printf("VI.22: Diophantus' k = 2 gives the area %s and the triangle %s\n", Str(substvec(m0, [k], [2])), Str(substvec(phi, [k], [2])[1..3]));
}

\\ ================================================================ Batch 3: other surfaces
print("--- other surfaces ---");

\\ Lemma I to VI.12: a right triangle (lesser leg p, greater b) with b - p, b and area + p squares (r, s, w).
\\ Diophantus: the triangle formed from x, 2x (legs 4x^2, 3x^2), which makes b and b - p squares; then
\\ 6x^4 + 3x^2 = x^2 (6x^2 + 3) must be a square: "one such number is 1, and there are an infinite number of others".
\\ Level L (the condition is stated): 6x^2 + 3 = y^2 through (1, 3): y = 3 + la (x - 1).
{
  my(E = [p^2 + b^2 - h^2, b - p - r^2, b - s^2, p*b/2 + p - w^2], vars = [p, b, h, r, s, w]);
  my(x0 = (la^2 - 6*la + 6)/(la^2 - 6), y0 = 3 + la*(x0 - 1));
  my(phi = [3*x0^2, 4*x0^2, 5*x0^2, x0, 2*x0, x0*y0]);
  report("Lemma I to VI.12", E, vars, phi, [la], 2, 0, 0, 0);
  printf("Lemma I to VI.12: Diophantus' x = 1 (la = oo) gives the triangle (3, 4, 5): %s\n", if (substvec(E, vars, [3, 4, 5, 1, 2, 3]) == vector(4), "on X", "NOT on X"));
}

\\ VI.12: area + either leg a square.  Diophantus: the auxiliary triangle (3, 4, 5) of Lemma I, so the triangle (3x, 4x, 5x);
\\ 6x^2 + 4x = m^2 x^2 gives x = 4/(m^2 - 6), and then 6x^2 + 3x is a square iff 12 m^2 + 24 is one, which Lemma II
\\ solves (12 + 24 = 36): m = 5, x = 4/19, triangle (12/19, 16/19, 20/19).
\\ Level L: Lemma II's method, 3 m^2 + 6 = (3 - ka (m - 1))^2 (Diophantus' ka = 3), so m = (ka^2 + 6 ka + 3)/(ka^2 - 3).
{
  my(E = [p^2 + b^2 - h^2, p*b/2 + p - u^2, p*b/2 + b - v^2], vars = [p, b, h, u, v]);
  my(m0 = (ka^2 + 6*ka + 3)/(ka^2 - 3), x0 = 4/(m0^2 - 6));
  my(phi = [4*x0, 3*x0, 5*x0, m0*x0, 2*(3 - ka*(m0 - 1))/(m0^2 - 6)]);
  report("VI.12", E, vars, phi, [ka], 2, 0, [3], [16/19, 12/19]);
}

\\ VI.13: area minus either leg a square.  Diophantus: the triangle (3x, 4x, 5x) of Lemma I; 6x^2 - 4x = m^2 x^2 gives
\\ x = 4/(6 - m^2), and then 12 m^2 + 24 must be a square: m = 1, x = 4/5, triangle (12/5, 16/5, 4); "or, if we do not
\\ wish to use the value 1 for m, let m = y + 1" (Lemma II).  Level L: m as in VI.12 (Diophantus' m = 1 is ka = oo).
{
  my(E = [p^2 + b^2 - h^2, p*b/2 - p - u^2, p*b/2 - b - v^2], vars = [p, b, h, u, v]);
  my(m0 = (ka^2 + 6*ka + 3)/(ka^2 - 3), x0 = 4/(6 - m0^2));
  my(phi = [4*x0, 3*x0, 5*x0, m0*x0, 2*(3 - ka*(m0 - 1))/(6 - m0^2)]);
  report("VI.13", E, vars, phi, [ka], 2, 0, 0, 0);
  printf("VI.13: Diophantus' triangle (12/5, 16/5, 4) is on X: %s\n", if (substvec(E, vars, [16/5, 12/5, 4, 4/5, 2*3/5]) == vector(3), "yes", "NO"));
}

\\ VI.14: area minus the hypotenuse and minus a leg squares.  With the triangle (h x, p x, b x) and area - p x = m^2 x^2,
\\ the other condition needs m^2 h p - (pb/2) p (h - p) to be a square.  Diophantus forms the triangle from the similar
\\ plane numbers 4, 1 (generally ka^2, 1): (8, 15, 17), with m = 6 = ka (ka^2 - 1); x = 1/(ka^2 - 1) = 1/3, and the
\\ triangle (8/3, 5, 17/3).  Level L: ka free.
VI1415(ka0, z0) = \\ the triangle from (ka0^2, 1) with legs p = 2 ka0^2 (the one in the first condition), b, and z0
{
  my(hh = ka0^4 + 1, pp = 2*ka0^2, bb = ka0^4 - 1, AA = pp*bb/2);
  [hh, pp, bb, AA];
}
{
  my(E = [p^2 + b^2 - h^2, p*b/2 - h - u^2, p*b/2 - p - v^2], vars = [p, b, h, u, v]);
  my(T = VI1415(ka, 0), m0 = ka*(ka^2 - 1), x0 = T[2]/(T[4] - m0^2));
  my(w = sqrt(0));
  my(phi = [T[2]*x0, T[3]*x0, T[1]*x0, 0, m0*x0]);
  \\ area - h x is a square: (A p^2 - h p (A - m^2))/(A - m^2)^2; its numerator m^2 h p - A p (h - p) is a square
  my(N = m0^2*T[1]*T[2] - T[4]*T[2]*(T[1] - T[2]), rN = issquare(N, &w));
  phi[4] = if (rN, w/(T[4] - m0^2), 0);
  printf("VI.14: m^2 h p - A p (h - p) is the square of a polynomial in ka: %s\n", if (rN, "yes", "NO"));
  report("VI.14, level L", E, vars, phi, [ka], 2, 0, [2], [8/3, 5]);
}

\\ VI.14, level T: the Lemma to VI.15 (moving along the conic m^2 h p - A p (h - p) = square from the known point) is
\\ Diophantus' own method; with it the second coefficient k is free here too, and x = p/(A - z^2).
{
  my(E = [p^2 + b^2 - h^2, p*b/2 - h - u^2, p*b/2 - p - v^2], vars = [p, b, h, u, v]);
  my(T = VI1415(ka, 0), hp = T[1]*T[2], z0 = ka*(ka^2 - 1), w0 = 2*ka^2*(ka^2 - 1));
  my(mu0 = -2*(k*w0 + hp*z0)/(hp - k^2), z1 = mu0 + z0, x0 = T[2]/(T[4] - z1^2));
  my(phi = [T[2]*x0, T[3]*x0, T[1]*x0, (k*mu0 - w0)/(T[4] - z1^2), z1*x0]);
  report("VI.14, level T", E, vars, phi, [ka, k], 2, 0, 0, 0);
  my(P = substvec(phi, [ka, k], [zg1, zg2]), cnt = 0);
  if ((P[3] + P[2])/P[1] != zg1^2, error("VI.14: ka^2 is not (h + b)/p"));
  foreach([zg1, -zg1], kk, my(Tk = VI1415(kk, 0), xk = P[1]/Tk[2], zk = P[5]/xk);
    my(muk = zk - kk*(kk^2 - 1), w0k = 2*kk^2*(kk^2 - 1), kk2 = (P[4]*(Tk[4] - zk^2) + w0k)/muk);
    if (substvec(phi, [ka, k], [kk, kk2]) == P, cnt++));
  printf("VI.14, level T: degree %d (exact, generic point)\n", cnt);
}

\\ VI.15: area plus the hypotenuse and plus a leg squares.  Now the square z^2 must exceed the area; with (8, 15, 17)
\\ and z = 6 too small, the Lemma to VI.15 finds a larger one on 136 z^2 - 4320 = square: z = mu + 6, the square
\\ (k mu - 24)^2 with k = 16 gives mu = 20, z = 26; then 60x^2 + 8x = 676 x^2, x = 1/77: triangle (8/77, 15/77, 17/77).
\\ Level L: the triangle "as before" (ka free, as in VI.14), the known point z0 = ka (ka^2 - 1) with its square root w0,
\\ and the Lemma's free k.
{
  my(E = [p^2 + b^2 - h^2, p*b/2 + h - u^2, p*b/2 + p - v^2], vars = [p, b, h, u, v]);
  my(T = VI1415(ka, 0), hp = T[1]*T[2], Q = (zz) -> zz^2*hp - T[4]*T[2]*(T[1] - T[2]));
  my(z0 = ka*(ka^2 - 1), w0, ok = issquare(Q(z0), &w0));
  if (subst(w0, ka, 2) < 0, w0 = -w0);   \\ the root with Diophantus' sign: 24 at ka = 2
  printf("VI.15: z0 = ka (ka^2 - 1) is a point of the conic, with square root w0 = %s: %s\n", Str(w0), if (ok, "yes", "NO"));
  my(mu0 = -2*(k*w0 + hp*z0)/(hp - k^2), z1 = mu0 + z0, x0 = T[2]/(z1^2 - T[4]));
  my(r1 = (k*mu0 - w0)/(z1^2 - T[4]));   \\ area + h x = (k mu - w0)^2 / (z^2 - A)^2
  my(phi = [T[2]*x0, T[3]*x0, T[1]*x0, r1, z1*x0]);
  report("VI.15, level L", E, vars, phi, [ka, k], 2, 0, [2, 16], [8/77, 15/77]);
  \\ the degree, at the generic point P = phi(zg1, zg2): P determines ka^2 = (h + b)/p, then x = p/(2 ka^2), z = (last
  \\ coordinate)/x, and k from the line through (z0, w0).  So the preimages are among ka = +-ka0; test both.
  my(t0 = getwalltime(), P = substvec(phi, [ka, k], [zg1, zg2]), cnt = 0);
  if ((P[3] + P[2])/P[1] != zg1^2, error("VI.15: ka^2 is not (h + b)/p"));
  foreach([zg1, -zg1], kk, my(Tk = VI1415(kk, 0), hpk = Tk[1]*Tk[2], xk = P[1]/Tk[2], zk = P[5]/xk);
    my(z0k = kk*(kk^2 - 1), w0k = subst(w0, ka, kk), muk = zk - z0k);
    my(kk2 = (P[4]*(zk^2 - Tk[4]) + w0k)/muk);
    if (substvec(phi, [ka, k], [kk, kk2]) == P, cnt++));
  printf("VI.15, level L: degree %d (exact, generic point)   [%d ms]\n", cnt, getwalltime() - t0);
}

\\ VI.18: area + hypotenuse a cube, perimeter a square.  Diophantus: area x, legs x, 2, hypotenuse c^3 - x, so the
\\ perimeter is c^3 + 2, a square: c = m - 1 and (3m/2 + 1)^2, the tangent at the known point (c, s) = (-1, 1) of
\\ s^2 = c^3 + 2, give m = 21/4, c = 17/4; then (c^3 - x)^2 = x^2 + 4.  A single point (the tangent step, once).
{
  my(E = [p^2 + b^2 - h^2, p*b/2 + h - c^3, p + b + h - s^2], vars = [p, b, h, c, s]);
  my(c0 = 17/4, s0 = 71/8, x0 = (c0^6 - 4)/(2*c0^3), P = [x0, 2, c0^3 - x0, c0, s0]);
  printf("VI.18: Diophantus' point (legs %s, 2) lies on X: %s\n", Str(x0), if (substvec(E, vars, P) == vector(3), "yes", "NO"));
  my(Ec = ellinit([0, 0, 0, 0, 2]), rk = ellrank(Ec), P0 = [-1, 1]);
  printf("VI.18: s^2 = c^3 + 2 has rank between %d and %d; the tangent at (-1, 1) meets it again in %s\n", rk[1], rk[2], Str(ellmul(Ec, P0, -2)));
}

\\ VI.20: area + one leg a cube, perimeter a square.  As in VI.19 (the triangle from 2x + 1, divided by x + 1):
\\ 2x + 1 a cube and 4x + 2 a square; "a square which is double of a cube; this is 16": 4x + 2 = 16, x = 7/2.
\\ Level L: (4k^3)^2 = 2 (2k^2)^3, so 4x + 2 = 16 k^6.
{
  my(E = [p^2 + b^2 - h^2, p*b/2 + p - c^3, p + b + h - s^2], vars = [p, b, h, c, s]);
  my(x0 = 4*k^6 - 1/2);
  my(phi = [(2*x0 + 1)/(x0 + 1), 2*x0, (2*x0^2 + 2*x0 + 1)/(x0 + 1), 2*k^2, 4*k^3]);
  report("VI.20", E, vars, phi, [k], 2, 0, [1], [16/9, 7]);
}

\\ VI.21: perimeter a square, perimeter + area a cube.  Diophantus: the triangle from x, 1 (legs 2x, x^2 - 1); the
\\ perimeter 2x^2 + 2x = m^2 x^2 gives x = 2/(m^2 - 2); then 2 m^4/(m^2 - 2)^3 must be a cube, so 2m is a cube; 2m = 8
\\ gives a negative leg, so he takes 2m = z^3 with 2 < m^2 < 4: z = 3/2, m = 27/16, x = 512/217.
\\ Level L: m = z^3/2 (the stated condition), z free.
{
  my(E = [p^2 + b^2 - h^2, p + b + h - s^2, p + b + h + p*b/2 - c^3], vars = [p, b, h, s, c]);
  my(m0 = z^3/2, x0 = 2/(m0^2 - 2));
  my(phi = [2*x0, x0^2 - 1, x0^2 + 1, m0*x0, z*m0/(m0^2 - 2)]);
  report("VI.21", E, vars, phi, [z], 2, 0, [3/2], [1024/217, 215055/47089]);
}

\\ VI.23: h^2 = u^2 + u and h^2/p = c^3 + c.  Diophantus: the legs x, x^2 make both automatic (u = x^2, c = x); it
\\ remains that x^4 + x^2 is a square, x^2 + 1 = (x - 2)^2, x = 3/4.  Level L: (x - la)^2, la free.
{
  my(E = [p^2 + b^2 - h^2, h^2 - u^2 - u, h^2 - p*(c^3 + c)], vars = [p, b, h, u, c]);
  my(x0 = (la^2 - 1)/(2*la));
  my(phi = [x0, x0^2, x0*(la - x0), x0^2, x0]);
  report("VI.23", E, vars, phi, [la], 2, 0, [2], [3/4, 9/16]);
}

\\ VI.24: one leg a cube u^3, the other v^3 - v, the hypotenuse w^3 + w: u^6 + (v^3 - v)^2 = (w^3 + w)^2.  Diophantus:
\\ v = w = x, so the other leg is 2x^2, "a cube = x^3, say": x = 2, the triangle (6, 8, 10).
\\ Level L: the cube (ka x)^3, ka free: x = 2/ka^3, u = 2/ka^2.  (The rational curve of the inventory, §2.3.)
{
  my(E = [u^6 + (v^3 - v)^2 - (w^3 + w)^2], vars = [u, v, w]);
  my(x0 = 2/ka^3);
  my(phi = [2/ka^2, x0, x0]);
  report("VI.24", E, vars, phi, [ka], 2, 0, [1], [2, 2]);
}

\\ test of fibredeg on II.20 (birational, so degree 1)
{
  my(x0 = (mu^2 - la^4) / (4*la^3 - 4*la*mu + 1));
  print("fibredeg test on II.20: degree ", fibredeg([x0, 2*la*x0 + la^2, x0 + la, 2*la*x0 + mu], [la, mu]));
}
quit;
