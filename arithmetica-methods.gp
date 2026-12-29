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

\\ ================================================================ Batch 4: curves
\\ IV.24 and VI.6-11 define curves of genus one X_a (inventory, Comp. G2), IV.25 a rational curve.  On a curve of genus
\\ one every rational map from an affine space is constant, so each construction gives single points.  For each problem:
\\ a Weierstrass model E_a over Q(a), with the given number a symbolic; Diophantus' steps for general a; his point P_D(a)
\\ on E_a; a relation between P_D and the degenerate points (a zero side, or at infinity); and the order of P_D at
\\ Diophantus' value a0 (exact, ellorder).  If P_D(a0) has infinite order then so has P_D over Q(a), since
\\ specialization maps torsion points to torsion points.  ellrank gives 2-descent bounds for the rank at a0.

\\ the relations P = n1 T1 + n2 T2 with |n1|, |n2| <= B between P and the named points Ts = [[name, point], ...],
\\ the simplest first (one term before two, then by |n1| + |n2|)
relsearch(Ec, Ts, P, B) =
{
  my(res = List());
  for (i = 1, #Ts, for (ni = -B, B, if (ni != 0 && ellmul(Ec, Ts[i][2], ni) == P,
    listput(res, [1, abs(ni), Str(ni, " ", Ts[i][1])]))));
  for (i = 1, #Ts, for (j = i + 1, #Ts, for (ni = -B, B, for (nj = -B, B, if (ni != 0 && nj != 0,
    if (elladd(Ec, ellmul(Ec, Ts[i][2], ni), ellmul(Ec, Ts[j][2], nj)) == P,
      listput(res, [2, abs(ni) + abs(nj), Str(ni, " ", Ts[i][1], " + ", nj, " ", Ts[j][1])])))))));
  apply(r -> r[3], vecsort(Vec(res), [1, 2]));
}
\\ P_D on E, the degenerate points on E, the first few relations, and the order and rank at a = a0
curvereport(name, Ec, Ts, P, a0) =
{
  my(okT = 1, R = relsearch(Ec, Ts, P, 2));
  foreach(Ts, T, if (!ellisoncurve(Ec, T[2]), okT = 0));
  printf("%s: E_a = %s;  degenerate points on E_a: %s;  P_D = %s on E_a: %s\n", name, Str(Ec[1..5]), if (okT, "yes", "NO"),
    Str(P), if (ellisoncurve(Ec, P), "yes", "NO"));
  printf("%s: P_D = %s\n", name, if (#R, Str(R[1..min(#R, 3)]), "(no relation with |n_i| <= 2)"));
  my(E0 = ellinit(subst(Ec[1..5], a, a0)), P0 = subst(P, a, a0));
  printf("%s: at a = %d: order of P_D %s, rank between %d and %d, torsion %s\n", name, a0,
    if (ellorder(E0, P0) == 0, "infinite", Str(ellorder(E0, P0))), ellrank(E0)[1], ellrank(E0)[2], Str(elltors(E0)[2]));
}

\\ ---------------------------------------------------------------- IV.24
\\ To divide a into two parts x, a - x whose product is a cube minus its side: x (a - x) = c^3 - c.  Diophantus (a = 6):
\\ the side 2x - 1; "if the coefficient of x were the same on both sides" the equation would be linear: the side mx - 1
\\ with 3m - m = 6, m = 3, so 27 x^3 - 27 x^2 + 6x = 6x - x^2, x = 26/27; the parts 26/27, 136/27.
\\ E_a: Y^2 = C^3 - C + a^2/4 with C = -c, Y = x - a/2.  The side mx - 1 is a line through the point (x, c) = (0, -1),
\\ and Diophantus' m makes it the tangent there.
\\ Level L: the -1 keeps its value (his next step needs the constant term (-1)^3 - (-1) to vanish), m solves the stated
\\ condition.  Level R: the side mx + n with n^3 - n = 0, the implicit condition.
{
  my(Ec = ellinit([0, 0, 0, -1, a^2/4]), toE = (x0, c0) -> [-c0, x0 - a/2]);
  my(m0 = a/2, g = (m0*x - 1)^3 - (m0*x - 1) - (a*x - x^2));   \\ the coefficients of x cancel: g = x^2 (linear)
  if (polcoef(g, 0, x) != 0 || polcoef(g, 1, x) != 0, error("IV.24: the equation is not linear after dividing by x^2"));
  my(x0 = -polcoef(g, 2, x)/polcoef(g, 3, x), c0 = m0*x0 - 1);
  printf("IV.24: x = %s, c = %s on X: %s;  at a = 6: parts %s\n", Str(x0), Str(c0), if (x0*(a - x0) == c0^3 - c0, "yes", "NO"),
    Str(subst([x0, a - x0], a, 6)));
  my(Ts = [["(0, -1)", toE(0, -1)], ["(0, 0)", toE(0, 0)], ["(0, 1)", toE(0, 1)], ["(a, -1)", toE(a, -1)], ["(a, 0)", toE(a, 0)], ["(a, 1)", toE(a, 1)]]);
  curvereport("IV.24", Ec, Ts, toE(x0, c0), 6);
  \\ level R: the tangent at (0, n); the point is -2 (0, n) on E_a
  foreach([0, 1], n0, my(P = ellmul(Ec, toE(0, n0), -2));
    printf("IV.24, level R, side m x + %d: x = %s, c = %s\n", n0, Str(P[2] + a/2), Str(-P[1])));
}

\\ ---------------------------------------------------------------- IV.25
\\ To divide a into three parts whose product is a cube with side the sum of their differences:
\\ A + B + C = a, A B C = 8 (C - A)^3 for A < B < C.  Diophantus (a = 4): the product 8x^3, so C - A = x; the first mx,
\\ the third (m + 1) x, the second 8x/(m(m + 1)), which must lie between them; 8 > m^3 + m^2 holds when (m + 1/3)^3 = 8,
\\ m = 5/3: the parts 25x, 27x, 40x (times 1/15), sum 92x = 4.
\\ Level L: m free (Diophantus himself: "the 2 and 3 are not two numbers at random but consecutive numbers").
{
  my(E = [A + B + C - a, A*B*C - 8*(C - A)^3], vars = [A, B, C]);
  my(x0 = a/(2*m + 1 + 8/(m*(m + 1))), phi = [m*x0, 8*x0/(m*(m + 1)), (m + 1)*x0]);
  report("IV.25", E, vars, phi, [m], 1, [A/(C - A)], 0, 0);
  printf("IV.25: Diophantus (m, a) = (5/3, 4) gives %s\n", Str(substvec(phi, [m, a], [5/3, 4])));
  \\ the order A < B < C: m (m + 1)^2 > 8 > m^2 (m + 1)
  my(r1 = polrootsreal(m*(m + 1)^2 - 8)[1], r2 = polrootsreal(m^2*(m + 1) - 8)[1]);
  printf("IV.25: A < B < C for m in (%.4f, %.4f); Diophantus' m = 5/3 = %.4f\n", r1, r2, 5/3);
}

\\ ---------------------------------------------------------------- VI.6 and VI.7
\\ Area plus (VI.6), or minus (VI.7), one leg is a given number a.  For a triangle (h x, p x, b x) the condition is the
\\ quadratic A x^2 +- p x = a in the scale x, rational iff (p/2)^2 + a A is a square, the same condition for both signs.
\\ Diophantus (a = 7): the legs (m, 1), with p = 1: 1 + 14 m and m^2 + 1 squares, a double equation; the difference
\\ m (m - 14) is split "as usual", (m - 7)^2 = m^2 + 1, m = 24/7.  The triangle (24x, 7x, 25x): 84 x^2 + 7x = 7, x = 1/4.
\\ VI.7 takes the same triangle: 84 x^2 - 7x = 7, x = 1/3.
\\ For general a the split is m (m - 2a), forced (any other factorization m/la, la (m - 2a) leaves an m^2 term unless
\\ la = +-1), and the double equation gives m = (a^2 - 1)/(2a): the triangle formed from a and 1 (Fermat's remark).
\\ E_a: with p = 2kt, b = k(t^2 - 1), h = k(t^2 + 1), the condition is t(t^2 - 1) k^2 +- 2t k - a = 0, so
\\ v = t(t^2 - 1) k +- t satisfies v^2 = t (a t^2 + t - a); X = a t, Y = a v: Y^2 = X^3 + X^2 - a^2 X.
{
  my(Ec = ellinit([0, 1, 0, -a^2, 0]));
  my(m0 = (a^2 - 1)/(2*a), z0 = (a^2 + 1)/(2*a));
  if (m0^2 + 1 != z0^2 || 1 + 2*a*m0 != a^2, error("VI.6: the double equation"));
  my(X6 = [p^2 + b^2 - h^2, p*b/2 + p - a], X7 = [p^2 + b^2 - h^2, p*b/2 - p - a], vars = [p, b, h]);
  \\ (m/2) x^2 +- x - a = 0, discriminant 1 + 2am = a^2: the positive roots x = 2a/(a + 1) (VI.6) and 2a/(a - 1) (VI.7)
  my(x6 = (a - 1)/m0, x7 = (a + 1)/m0, T6 = x6*[1, m0, z0], T7 = x7*[1, m0, z0]);
  printf("VI.6: triangle (p, b, h) = %s on X: %s;  at a = 7: %s\n", Str(T6), if (substvec(X6, vars, T6) == [0, 0], "yes", "NO"), Str(subst(T6, a, 7)));
  printf("VI.7: triangle (p, b, h) = %s on X: %s;  at a = 7: %s\n", Str(T7), if (substvec(X7, vars, T7) == [0, 0], "yes", "NO"), Str(subst(T7, a, 7)));
  \\ to E_a: t = p/(h - b), k = (h - b)/2, v = t(t^2 - 1)k + s t with s = +1 for VI.6, -1 for VI.7
  my(toE = (T, s) -> my(t0 = T[1]/(T[3] - T[2]), k0 = (T[3] - T[2])/2); [a*t0, a*(t0*(t0^2 - 1)*k0 + s*t0)]);
  my(Ts = [["(0, 0)", [0, 0]], ["(a, a)", [a, a]], ["(a, -a)", [a, -a]], ["(-a, a)", [-a, a]], ["(-a, -a)", [-a, -a]]]);
  my(P6 = toE(T6, 1), P7 = toE(T7, -1));
  curvereport("VI.6", Ec, Ts, P6, 7);
  \\ negating the triangle maps X(VI.7) to X(VI.6); it maps v to -v
  my(P7n = toE(-T7, 1));
  printf("VI.7: the negated triangle of VI.7 is the other root of VI.6, the point -P_D: %s\n", if (P7n == ellneg(Ec, P6), "yes", "NO"));
}

\\ ---------------------------------------------------------------- VI.8 and VI.9
\\ Area plus (VI.8), or minus (VI.9), the sum of the legs is a.  The condition: ((p + b)/2)^2 + a A a square.
\\ Diophantus (a = 6): legs (m, 1): m^2 + 14 m + 1 and m^2 + 1 squares; the difference 2m . 7, m = 45/28, the triangle
\\ (45x, 28x, 53x); 630 x^2 + 73 x = 6 (VI.8), 630 x^2 - 73 x = 6 (VI.9).
\\ For general a: the difference 2(a + 1) m = 2m . (a + 1) (forced, as in VI.6), m = (a + 3)(a - 1)/(4(a + 1)).
\\ E_a: with p = k(t^2 - 1), b = 2kt, w = 2 t(t^2 - 1) k + (t^2 + 2t - 1) satisfies w^2 = (t^2 + 2t - 1)^2 + 4 a t (t^2 - 1),
\\ a quartic with a rational point at infinity; q2w gives a Weierstrass model, which is Y^2 = (X - 1)(X^2 - (a + 1)^2).
q2w(f, e) = \\ w^2 = f(t), leading coefficient e^2; s = w - e t^2 - be t;  the model R^2 = S^3 + ..., O = (w ~ -e t^2)
{
  my(c3 = polcoef(f, 3, t), c2 = polcoef(f, 2, t), c1 = polcoef(f, 1, t), c0 = polcoef(f, 0, t));
  if (polcoef(f, 4, t) != e^2, error("q2w: leading coefficient"));
  my(be = c3/(2*e), ga = c2 - be^2, A3 = -8*e, A2 = 4*(be^2 + ga), A1 = 8*e*c0 - 4*be*c1, A0 = c1^2 - 4*ga*c0);
  my(mp = (tt, ww) -> my(s = ww - e*tt^2 - be*tt); [A3*s, A3*(2*(2*e*s - ga)*tt + (2*be*s - c1))]);
  [ellinit([0, A2, 0, A1*A3, A0*A3^2]), mp, [A3*ga/(2*e), A3*(c1 - be*ga/e)]];
}
{
  my(f = (t^2 + 2*t - 1)^2 + 4*a*t*(t^2 - 1), W = q2w(f, 1), Ec = ellchangecurve(W[1], [4, -8, 0, 0]));
  if (Ec[1..5] != [0, -1, 0, -(a + 1)^2, (a + 1)^2], error("VI.8: model"));
  my(toE = (P) -> if (P == [0], [0], ellchangepoint(P, [4, -8, 0, 0])));
  my(m0 = (a + 3)*(a - 1)/(4*(a + 1)), z0 = (a^2 + 2*a + 5)/(4*(a + 1)), y0 = (2*m0 + a + 1)/2);
  if (m0^2 + 1 != z0^2 || m0^2 + 2*(a + 1)*m0 + 1 != y0^2, error("VI.8: the double equation"));
  my(X8 = [p^2 + b^2 - h^2, p*b/2 + p + b - a], X9 = [p^2 + b^2 - h^2, p*b/2 - p - b - a], vars = [p, b, h]);
  \\ (m/2) x^2 +- (m + 1) x - a = 0, discriminant y0^2
  my(x8 = (y0 - (m0 + 1))/m0, x9 = (y0 + (m0 + 1))/m0, T8 = x8*[m0, 1, z0], T9 = x9*[m0, 1, z0]);
  printf("VI.8: triangle (p, b, h) = %s on X: %s;  at a = 6: %s\n", Str(T8), if (substvec(X8, vars, T8) == [0, 0], "yes", "NO"), Str(subst(T8, a, 6)));
  printf("VI.9: triangle (p, b, h) = %s on X: %s;  at a = 6: %s\n", Str(T9), if (substvec(X9, vars, T9) == [0, 0], "yes", "NO"), Str(subst(T9, a, 6)));
  my(tw = (T) -> my(t0 = T[2]/(T[3] - T[1]), k0 = (T[3] - T[1])/2); [t0, 2*t0*(t0^2 - 1)*k0 + (t0^2 + 2*t0 - 1)]);
  my(Ts = List());
  foreach([0, 1, -1], t0, my(w0); if (!issquare(subst(f, t, t0), &w0), error("VI.8: degenerate point"));
    listput(Ts, [Str("t=", t0, ",+"), toE(W[2](t0, w0))]); listput(Ts, [Str("t=", t0, ",-"), toE(W[2](t0, -w0))]));
  listput(Ts, ["oo+", toE(W[3])]); listput(Ts, ["oo- (= O)", [0]]);
  my(q8 = tw(T8), P8 = toE(W[2](q8[1], q8[2])));
  curvereport("VI.8", Ec, Vec(Ts), P8, 6);
  printf("VI.8: the degenerate points: %s\n", Str(apply(T -> Str(T[1], ": ", T[2]), Vec(Ts))));
  my(q9 = tw(-T9), P9 = toE(W[2](q9[1], q9[2])));
  printf("VI.9: the negated triangle of VI.9 is the other root of VI.8 (same t, -w): %s\n", if (q9 == [q8[1], -q8[2]], "yes", "NO"));
}

\\ ---------------------------------------------------------------- VI.10 and VI.11
\\ Area plus (VI.10), or minus (VI.11), the hypotenuse and one leg is a.  The condition: ((h + p)/2)^2 + a A a square.
\\ Diophantus (a = 4): the triangle from 1, m + 1, with p = (m + 1)^2 - 1, so (h + p)/2 = (m + 1)^2:
\\ m^4 + 8 m^3 + 18 m^2 + 12 m + 1 = (6m + 1 - m^2)^2, m = 4/5, the triangle (28x, 45x, 53x); 630 x^2 + 81 x = 4 (VI.10),
\\ 630 x^2 - 81 x = 4 (VI.11).  For general a: the square (1 + (a + 2) m - m^2)^2, m = (a^2 + a - 4)/(3a + 8).
\\ E_a: with p = k(t^2 - 1), b = 2kt, h = k(t^2 + 1), v = t(t^2 - 1) k + t^2 satisfies v^2 = t^4 + a t (t^2 - 1);
\\ U = -a/t, Y = a v/t^2: Y^2 = U^3 - a^2 U + a^2.
{
  my(Ec = ellinit([0, 0, 0, -a^2, a^2]), f = t^4 + a*t*(t^2 - 1), tv2E = (t0, v0) -> [-a/t0, a*v0/t0^2]);
  my(X10 = [p^2 + b^2 - h^2, p*b/2 + h + p - a], X11 = [p^2 + b^2 - h^2, p*b/2 - h - p - a], vars = [p, b, h]);
  my(m0 = (a^2 + a - 4)/(3*a + 8), n0 = m0 + 1, v0 = 1 + (a + 2)*m0 - m0^2);
  if (subst(f, t, n0) != v0^2, error("VI.10: the square"));
  my(tri = [n0^2 - 1, 2*n0, n0^2 + 1], k10 = (v0 - n0^2)/(n0*(n0^2 - 1)), k11 = (v0 + n0^2)/(n0*(n0^2 - 1)));
  my(T10 = k10*tri, T11 = k11*tri);
  printf("VI.10: triangle (p, b, h) = %s on X: %s;  at a = 4: %s\n", Str(T10), if (substvec(X10, vars, T10) == [0, 0], "yes", "NO"), Str(subst(T10, a, 4)));
  printf("VI.11: triangle (p, b, h) = %s on X: %s;  at a = 4: %s\n", Str(T11), if (substvec(X11, vars, T11) == [0, 0], "yes", "NO"), Str(subst(T11, a, 4)));
  my(Ts = [["t=0 (= O)", [0]], ["(-a, a)", [-a, a]], ["(-a, -a)", [-a, -a]], ["(a, a)", [a, a]], ["(a, -a)", [a, -a]], ["(0, a)", [0, a]], ["(0, -a)", [0, -a]]]);
  my(P10 = tv2E(n0, v0));
  curvereport("VI.10", Ec, Ts, P10, 4);
  printf("VI.11: the negated triangle of VI.11 is the other root of VI.10, -P_D: %s\n", if (tv2E(n0, -v0) == ellneg(Ec, P10), "yes", "NO"));
  \\ level R: the square e m^2 + al m + d with e, d = +-1 (the implicit condition that the equation be linear), and the
  \\ other evident base point: the triangle from 1, m - 1 (f(-1) = 1 is a square too)
  foreach([1, -1], t0, foreach([1, -1], ep, foreach([1, -1], d,
    my(g = subst(f, t, m + t0), c3 = polcoef(g, 3, m), c2 = polcoef(g, 2, m), al = d*polcoef(g, 1, m)/2);
    my(mm = -(c2 - al^2 - 2*ep*d)/(c3 - 2*ep*al), nn = mm + t0, vv = ep*mm^2 + al*mm + d);
    if (subst(f, t, nn) != vv^2, error("VI.10, level R"));
    my(rel = relsearch(Ec, Ts, tv2E(nn, vv), 2));
    printf("VI.10, level R, base %d, signs (%d, %d): the triangle from (1, %s); on E_a %s = %s;  at a = 4: n = %s, at a = 5: n = %s\n",
      t0, ep, d, Str(nn), Str(tv2E(nn, vv)), if (#rel, rel[1], "?"), Str(subst(nn, a, 4)), Str(subst(nn, a, 5))))));
}

\\ ---------------------------------------------------------------- Batch 4: the families
\\ (1) With the given number a varying, each genus-one problem is an elliptic surface over the a-line, and P_D a section.
\\ Shioda's height pairing on these surfaces: h(P) = 2 + 2 (P.O) - sum of local contributions.  The fibre types come
\\ from the valuations of c4, c6 and the discriminant (char 0, minimal model).  For a rational elliptic surface the
\\ Neron-Severi lattice is unimodular, so det(T) det(MWL) = |torsion|^2, with T the lattice of the reducible fibres;
\\ comparing with the lattice spanned by the degenerate sections shows that these generate the Mordell-Weil group.
kod(v4, v6, vD) =   \\ [name, Euler number, rank and det of the root lattice]
{
  if (vD == 0, return(["I0", 0, 0, 1]));
  if (v4 == 0, return([Str("I", vD), vD, vD - 1, vD]));
  if (vD == 2, return(["II", 2, 0, 1])); if (vD == 3, return(["III", 3, 1, 2])); if (vD == 4, return(["IV", 4, 2, 3]));
  if (vD == 6 && v4 >= 2 && v6 >= 3, return(["I0*", 6, 4, 4]));
  if (vD > 6 && v4 == 2, return([Str("I", vD - 6, "*"), vD, vD - 2, 4]));
  if (vD == 8, return(["IV*", 8, 6, 3])); if (vD == 9, return(["III*", 9, 7, 2])); if (vD == 10, return(["II*", 10, 8, 1]));
  error("kod: not minimal? ", [v4, v6, vD]);
}
atinf(co) = vector(5, i, subst(co[i], a, 1/u) * u^[1, 2, 3, 4, 6][i]);   \\ the model at a = oo (u = 1/a)
ptinf(P) = if (P == [0], P, [subst(P[1], a, 1/u)*u^2, subst(P[2], a, 1/u)*u^3]);
fibres(co) = \\ [[pi, variable, model, degree, type], ...]: the places of bad reduction, including a = oo
{
  my(E = ellinit(co), L = List(), ci = atinf(co), Ei = ellinit(ci), vD = valuation(Ei.disc, u));
  foreach(factor(E.disc)[, 1]~, pi, if (poldegree(pi, a) > 0,
    listput(L, [pi, a, co, poldegree(pi, a), kod(valuation(E.c4, pi), valuation(E.c6, pi), valuation(E.disc, pi))])));
  if (vD > 0, listput(L, [u, u, ci, 1, kod(valuation(Ei.c4, u), valuation(Ei.c6, u), vD)]));
  Vec(L);
}
contr(pl, P) = \\ the local contribution: 0 on the identity component; for I_n, i = min(v(2y + a1 x + a3), n/2)
{
  my(pi = pl[1], co = pl[3], ty = pl[5], Q = if (pl[2] == u, ptinf(P), P), nm = ty[1]);
  if (ty[3] == 0 || valuation(Q[1], pi) < 0, return(0));
  my(Fx = 3*Q[1]^2 + 2*co[2]*Q[1] + co[4] - co[1]*Q[2], Fy = 2*Q[2] + co[1]*Q[1] + co[3]);
  if (valuation(Fx, pi) <= 0 || valuation(Fy, pi) <= 0, return(0));
  if (nm == "III", return(1/2)); if (nm == "IV", return(2/3)); if (nm == "I0*", return(1));
  if (nm == "IV*", return(4/3)); if (nm == "III*", return(3/2));
  if (Vec(nm)[#nm] != "*", my(n = ty[2], i = min(valuation(Fy, pi), n/2)); return(i*(n - i)/n));
  error("contr: type ", nm);
}
PdotO(P) = \\ the poles of x, with their degrees, and at a = oo
{
  my(X = P[1], d = denominator(X), s = 0);
  foreach(factor(d)[, 1]~, pi, if (poldegree(pi, a) > 0, s += poldegree(pi, a) * max(0, -valuation(X, pi)/2)));
  if (X == 0, s, s + max(0, (poldegree(numerator(X), a) - poldegree(d, a) - 2)/2));
}
height(pls, P) = if (P == [0], 0, 2 + 2*PdotO(P) - sum(i = 1, #pls, pls[i][4]*contr(pls[i], P)));
hpair(E, pls, P, Q) = (height(pls, elladd(E, P, Q)) - height(pls, P) - height(pls, Q))/2;
\\ the surface: fibres, Euler number (12 for a rational elliptic surface), MW rank over Qbar(a) = 8 - rank T, the
\\ heights of the named sections, and det(T) det(L) for the lattice L spanned by the sections B (with torsion tors)
mwsurvey(name, co, named, B, tors) =
{
  my(E = ellinit(co), pls = fibres(co), eu = sum(i = 1, #pls, pls[i][4]*pls[i][5][2]));
  my(rT = sum(i = 1, #pls, pls[i][4]*pls[i][5][3]), dT = prod(i = 1, #pls, pls[i][5][4]^pls[i][4]));
  my(G = matrix(#B, #B, i, j, hpair(E, pls, B[i], B[j])));
  printf("%s: fibres %s; Euler number %d; MW rank over Qbar(a) %d\n", name,
    Str(apply(pl -> Str(pl[5][1], if (pl[2] == u, " at oo", Str(" at ", pl[1]))), pls)), eu, 8 - rT);
  printf("%s: heights %s\n", name, Str(apply(T -> Str(T[1], ": ", height(pls, T[2])), named)));
  printf("%s: Gram matrix of %d degenerate sections %s; det(T) det(L) / |torsion|^2 = %s (1: they generate MW)\n", name, #B,
    Str(G), Str(dT*matdet(G)/tors^2));
}
{
  my(toE = (x0, c0) -> [-c0, x0 - a/2]);
  mwsurvey("IV.24", [0, 0, 0, -1, a^2/4],
    [["(0,-1)", toE(0, -1)], ["(0,0)", toE(0, 0)], ["(0,1)", toE(0, 1)], ["(a,-1)", toE(a, -1)], ["(a,0)", toE(a, 0)], ["(a,1)", toE(a, 1)],
     ["P_D", ellmul(ellinit([0, 0, 0, -1, a^2/4]), toE(0, -1), -2)]], [toE(0, -1), toE(0, 0)], 1);
  mwsurvey("VI.6", [0, 1, 0, -a^2, 0], [["(a,a)", [a, a]], ["(-a,a)", [-a, a]], ["(0,0)", [0, 0]], ["P_D", [a^2, a^3]]], [[a, a]], 2);
  my(E8 = ellinit([0, -1, 0, -(a + 1)^2, (a + 1)^2]), T8 = [0, -a - 1]);
  mwsurvey("VI.8", [0, -1, 0, -(a + 1)^2, (a + 1)^2], [["T = (0,-a-1)", T8], ["(a+3,2a+4)", [a + 3, 2*a + 4]], ["(1-a,2a)", [1 - a, 2*a]],
    ["(1,0)", [1, 0]], ["P_D", ellmul(E8, T8, 2)]], [T8], 4);
  my(E10 = ellinit([0, 0, 0, -a^2, a^2]), P10 = elladd(E10, ellmul(E10, [-a, a], -2), [0, a]));
  mwsurvey("VI.10", [0, 0, 0, -a^2, a^2], [["(-a,a)", [-a, a]], ["(a,a)", [a, a]], ["(0,a)", [0, a]], ["P_D", P10]], [[-a, a], [0, a]], 1);
}

\\ (2) The series VI.6-11 as one family: area + la leg1 + mu leg2 + nu h = a, with leg1 = k(t^2 - 1), leg2 = 2kt,
\\ h = k(t^2 + 1).  Then k^2 t(t^2 - 1) + k L(t) = a with L = (la + nu) t^2 + 2 mu t + (nu - la), and w = 2t(t^2 - 1) k + L
\\ satisfies w^2 = L^2 + 4 a t (t^2 - 1).  (la, mu, nu, a) and (s la, s mu, s nu, s^2 a) give the same curve, so the base
\\ is three-dimensional.  VI.6 is (0, 1, 0) (Diophantus' leg 2a is of the form 2kt), VI.8 is (1, 1, 0), VI.10 is (1, 0, 1)
\\ (his leg n^2 - 1); VI.7, VI.9, VI.11 are the same members, by s = -1.
\\ The section R: Diophantus' step at the degenerate solution t = 1 (leg1 = 0, leg2 = h = a/(mu + nu)), w = L(1):
\\ t = m + 1 and the square (-(la + nu) m^2 + al m + L(1))^2, al cancelling the linear term.
{
  my(Lt = (la + nu)*t^2 + 2*mu*t + (nu - la), F = Lt^2 + 4*a*t*(t^2 - 1));
  my(g = subst(F, t, m + 1), c3 = polcoef(g, 3, m), c2 = polcoef(g, 2, m), c1 = polcoef(g, 1, m), L1 = subst(Lt, t, 1), s1 = la + nu);
  my(al = c1/(2*L1), m1 = -(c2 - al^2 + 2*s1*L1)/(c3 + 2*s1*al), tR = m1 + 1, wR = -s1*m1^2 + al*m1 + L1);
  printf("family: R lies on the curve over Q(la, mu, nu, a): %s\n", if (subst(F, t, tR) == wR^2, "yes", "NO"));
  printf("family: t_R = %s\n", Str(factor(tR)));
  my(kR = subst((wR - Lt)/(2*t*(t^2 - 1)), t, tR), tri = kR*[tR^2 - 1, 2*tR, tR^2 + 1]);
  my(D6 = [a - 1, 2*a/(a + 1), (a^2 + 1)/(a + 1)], D8 = [(a - 1)/2, (2*a + 2)/(a + 3), (a^2 + 2*a + 5)/(2*a + 6)]);
  my(D10 = [(a^3 + 5*a^2 - 16)/(3*a^2 + 14*a + 16), (2*a + 4)/(a + 3), (a^4 + 8*a^3 + 33*a^2 + 80*a + 80)/(3*a^3 + 23*a^2 + 58*a + 48)]);
  foreach([["VI.6", [0, 1, 0], D6], ["VI.8", [1, 1, 0], D8], ["VI.10", [1, 0, 1], D10]], c,
    printf("family: R at %s is Diophantus' triangle of %s (as computed above): %s\n", Str(c[2]), c[1],
      if (substvec(tri, [la, mu, nu], c[2]) == c[3], "yes", "NO")));
}

\\ (3) Fermat's third case (Heath's note to VI.7): a leg minus the area is b, i.e. VI.7 at a = -b.  Diophantus' point there
\\ has negative sides; which small combinations n P_D + e T2 (T2 = (0, 0)) give positive triangles?  (Level M.)
{
  foreach([2, 3, 5, 7], b0,
    my(a0 = -b0, E = ellinit([0, 1, 0, -a0^2, 0]), found = List());
    my(p0 = 2*a0/(a0 - 1), q0 = a0 + 1, h0 = (a0^2 + 1)/(a0 - 1), t0 = p0/(h0 - q0), k0 = (h0 - q0)/2);
    my(PD = [a0*t0, a0*(t0*(t0^2 - 1)*k0 - t0)]);
    for (n = 1, 6, foreach([0, 1], e2, my(P = elladd(E, ellmul(E, PD, n), ellmul(E, [0, 0], e2)));
      if (P != [0] && P[1] != 0 && P[1]^2 != a0^2, my(tt = P[1]/a0, kk = (P[2]/a0 + tt)/(tt*(tt^2 - 1)), T = kk*[2*tt, tt^2 - 1, tt^2 + 1]);
        if (T[1] > 0 && T[2] > 0 && T[3] > 0, listput(found, Str(n, " P_D", if (e2, " + T2", ""), ": ", T))))));
    printf("leg - area = %d: Diophantus' point gives %s; positive among n P_D + e T2 (1 <= n <= 6): %s\n", b0, Str([p0, q0, h0]),
      if (#found, found[1], "none")));
}

\\ ================================================================ Series (F2), batches 1-3
\\ For each series: a family containing its members, Diophantus' constructions on it, and the comparison.
print("--- series ---");

\\ II.20/II.21: A^2 + ep B = u^2, B^2 + ep A = v^2 (ep = 1, -1).  Phi_ep(la, nu): u = A + la, v = B + nu, two linear
\\ equations for A, B: ep B - 2 la A = la^2, ep A - 2 nu B = nu^2.
{
  my(E = [A^2 + ep*B - u^2, B^2 + ep*A - v^2], vars = [A, B, u, v]);
  my(S = matsolve([-2*la, ep; ep, -2*nu], [la^2; nu^2]), Phi = [S[1, 1], S[2, 1], S[1, 1] + la, S[2, 1] + nu]);
  report("II.20/21 family, ep symbolic", E, vars, Phi, [la, nu], 2, [u - A, v - B], 0, 0);
  my(x0 = (mu^2 - la^4)/(4*la^3 - 4*la*mu + 1), phi20 = [x0, 2*la*x0 + la^2, x0 + la, 2*la*x0 + mu]);
  my(xa = (nu^2 - la^4 + la)/(4*la^3 - 1 - 4*la*nu), phi21T = [xa + la, 2*la*xa + la^2, xa, 2*la*xa + nu]);
  my(xb = 3/(mu^2 - 4), phi21L = [xb + 1, 2*xb + 1, xb, mu*xb]);
  printf("II.20 is Phi_1(la, mu - la^2): %s\n", if (substvec(Phi, [ep, nu], [1, mu - la^2]) == phi20, "yes", "NO"));
  printf("II.21, level T, is Phi_-1(-la, nu - la^2): %s\n", if (substvec(Phi, [ep, la, nu], [-1, -la, nu - la^2]) == phi21T, "yes", "NO"));
  my(nub = substvec(v - B, vars, phi21L));
  printf("II.21, level L, is Phi_-1(-1, nu(mu)), on the conic u - A = -1 = ep: %s\n",
    if (substvec(Phi, [ep, la, nu], [-1, -1, nub]) == phi21L, "yes", "NO"));
  printf("II.20: Diophantus' first step u - A = 1 = ep as well (la = 1)\n");
}
\\ II.22/II.23: A^2 + ep(A + B) = u^2, B^2 + ep(A + B) = v^2.  Phi_ep(la, nu): u = A + la, v = B + nu.
{
  my(E = [A^2 + ep*(A + B) - u^2, B^2 + ep*(A + B) - v^2], vars = [A, B, u, v]);
  my(S = matsolve([ep - 2*la, ep; ep, ep - 2*nu], [la^2; nu^2]), Phi = [S[1, 1], S[2, 1], S[1, 1] + la, S[2, 1] + nu]);
  report("II.22/23 family, ep symbolic", E, vars, Phi, [la, nu], 2, [u - A, v - B], 0, 0);
  my(x0 = (mu^2 - la^4 - la^2)/(2*(2*la - 1)*(la^2 - mu) + 2*la), phi22 = [x0, (2*la - 1)*x0 + la^2, x0 + la, (2*la - 1)*x0 + mu]);
  my(x3 = -(mu^2 + la^2/(2*la - 1))/(1 + 1/(2*la - 1) + 2*mu), B3 = (x3 + la^2)/(2*la - 1), phi23 = [x3, B3, x3 + mu, B3 - la]);
  printf("II.22 is Phi_1(la, mu - la^2): %s;  II.23 is Phi_-1(mu, -la): %s\n",
    if (substvec(Phi, [ep, nu], [1, mu - la^2]) == phi22, "yes", "NO"), if (substvec(Phi, [ep, la, nu], [-1, mu, -la]) == phi23, "yes", "NO"));
}
\\ II.24/II.25: (A + B)^2 + ep A = u^2, (A + B)^2 + ep B = v^2.  Phi_ep(s, t): A = (s^2 - 1) x^2/ep, B = (t^2 - 1) x^2/ep,
\\ A + B = x, so x = ep/(s^2 + t^2 - 2); u = s x, v = t x.
{
  my(E = [(A + B)^2 + ep*A - u^2, (A + B)^2 + ep*B - v^2], vars = [A, B, u, v]);
  my(x0 = ep/(s^2 + t^2 - 2), Phi = [(s^2 - 1)*x0^2/ep, (t^2 - 1)*x0^2/ep, s*x0, t*x0]);
  report("II.24/25 family, ep symbolic", E, vars, Phi, [s, t], 2, [u/(A + B), v/(A + B)], 0, 0);
  my(x4 = 1/(s^2 + t^2 - 2), phi24 = [(s^2 - 1)*x4^2, (t^2 - 1)*x4^2, s*x4, t*x4]);
  my(x5 = 1/(2 - s^2 - t^2), phi25 = [(1 - s^2)*x5^2, (1 - t^2)*x5^2, s*x5, t*x5]);
  printf("II.24 is Phi_1(s, t): %s;  II.25 is Phi_-1(s, t): %s\n", if (substvec(Phi, [ep], [1]) == phi24, "yes", "NO"),
    if (substvec(Phi, [ep], [-1]) == phi25, "yes", "NO"));
}
\\ III.17/III.18: AB + ep(A + B), AB + ep A, AB + ep B squares.  III.18 negated, with A and B (and v, w) exchanged, is
\\ III.17 at t -> -1/t.  V.1/V.2: V.2 is V.1 at a -> -a (F1); the numbers agree, the square roots up to sign.
{
  my(x7 = (16*t^2 + 1)/(16*t^4 - 8*t^2), phi17 = [x7, t^2*x7 - 1, t*x7 + 1/(4*t), t*x7, t*x7 - 1/(4*t)]);
  my(x8 = (16 + t^2)/(8*t^2 - 16), phi18 = [x8 + 1, t^2*x8, t*x8 - t/4, t*x8 + t/4, t*x8]);
  my(sw = [-phi18[2], -phi18[1], phi18[3], phi18[5], phi18[4]], P = substvec(phi17, [t], [-1/t]));
  printf("III.18 negated and exchanged is III.17 at t -> -1/t: %s\n", if (P[1..2] == sw[1..2] && vector(3, i, P[2 + i]^2) == vector(3, i, sw[2 + i]^2), "yes", "NO"));
  my(V1 = (aa) -> my(s0 = (ka + aa/ka)/2, r0 = (ka - aa/ka)/2, x0 = (s0^2/4 + aa)/s0); [s0^2, s0*x0, x0^2, r0, s0/2, x0 - s0/2]);
  my(V2 = (aa) -> my(s0 = (aa/ka - ka)/2, r0 = (aa/ka + ka)/2, x0 = (s0^2/4 - aa)/s0); [s0^2, s0*x0, x0^2, r0, s0/2, x0 - s0/2]);
  my(P1 = V1(-a), Q2 = V2(a));
  printf("V.2 is V.1 at a -> -a (same ka): %s\n", if (P1[1..3] == Q2[1..3] && vector(3, i, P1[3 + i]^2) == vector(3, i, Q2[3 + i]^2), "yes", "NO"));
}
\\ VI.3, VI.4, VI.5: area + d = u^2 over the d-line (F1).  Negating the triangle keeps the area; negating one leg changes
\\ its sign.  So VI.4 (area - a) is the member d = -a, and VI.5 (a - area = u^2) is the member d = a after negating one leg.
{
  my(P3 = phiVI(3, si, nu), P4 = phiVI(4, si, nu), P5 = phiVI(5, si, nu));
  my(P3m = substvec(P3, [a], [-a]));
  printf("VI.3 at a -> -a is VI.4 with the triangle negated (same si, nu): %s\n", if (P3m == [-P4[1], -P4[2], -P4[3], P4[4]], "yes", "NO"));
  printf("VI.5 is VI.3 with the leg b negated (same si, nu): %s\n", if (P5 == [P3[1], -P3[2], P3[3], P3[4]], "yes", "NO"));
}
\\ VI.12/VI.13: area + eps leg (both legs) squares; negating the triangle maps one to the other.
{
  my(m0 = (ka^2 + 6*ka + 3)/(ka^2 - 3), x0 = 4/(m0^2 - 6), x1 = 4/(6 - m0^2));
  my(phi12 = [4*x0, 3*x0, 5*x0, m0*x0, 2*(3 - ka*(m0 - 1))/(m0^2 - 6)], phi13 = [4*x1, 3*x1, 5*x1, m0*x1, 2*(3 - ka*(m0 - 1))/(6 - m0^2)]);
  printf("VI.13 is VI.12 negated (same ka): %s\n", if (phi13 == -phi12, "yes", "NO"));
}
\\ VI.14/VI.15: area - h, area - p squares and area + h, area + p squares.  Phi(ka, k) = VI.14 at level T (the Lemma to
\\ VI.15 on the conic z^2 h p - A p (h - p) = square, through z0 = ka(ka^2 - 1)).
{
  my(T = VI1415(ka, 0), hp = T[1]*T[2], z0 = ka*(ka^2 - 1), w0 = 2*ka^2*(ka^2 - 1));
  my(mu0 = -2*(k*w0 + hp*z0)/(hp - k^2), z1 = mu0 + z0);
  my(x14 = T[2]/(T[4] - z1^2), phi14 = [T[2]*x14, T[3]*x14, T[1]*x14, (k*mu0 - w0)/(T[4] - z1^2), z1*x14]);
  my(x15 = T[2]/(z1^2 - T[4]), phi15 = [T[2]*x15, T[3]*x15, T[1]*x15, (k*mu0 - w0)/(z1^2 - T[4]), z1*x15]);
  my(E15 = [p^2 + b^2 - h^2, p*b/2 + h - u^2, p*b/2 + p - v^2], vars = [p, b, h, u, v]);
  printf("VI.15 (level L) is VI.14 (level T) negated: %s, and lands on X(VI.15): %s\n", if (phi15 == -phi14, "yes", "NO"),
    if (substvec(E15, vars, phi15) == [0, 0, 0], "yes", "NO"));
  \\ VI.14 at level L: the known point itself, z = z0: the limit k -> oo
  my(xL = T[2]/(T[4] - z0^2), phi14L = [T[2]*xL, T[3]*xL, T[1]*xL, w0/(T[4] - z0^2), z0*xL]);
  my(lim = subst(substvec(phi14, [k], [1/j]), j, 0));
  printf("VI.14, level L, is VI.14 (level T) at k = oo: %s\n", if (lim == [phi14L[1], phi14L[2], phi14L[3], lim[4], phi14L[5]] && lim[4]^2 == phi14L[4]^2, "yes", "NO"));
  \\ positivity: x > 0 needs z^2 < area (VI.14) or z^2 > area (VI.15); at Diophantus' ka = 2 the known point z0 = 6 has
  \\ z0^2 = 36 < 60 = area of (8, 15, 17)
  printf("ka = 2: z0^2 = %d, area %d\n", subst(z0^2, ka, 2), subst(T[4], ka, 2));
}
\\ IV.26/IV.27: AB + ep A = u^3, AB + ep B = v^3 (ep = 1, -1).  C1_ep(m): A = m^3 x, B = x^2 - ep, AB + ep B = (m x - 1)^3.
\\ The translation tau(A, B) = (A + 1, B + 1) maps X_1 to X_-1: (A + 1)(B + 1) - (A + 1) = AB + B, and so on.
{
  my(C1 = (e1) -> my(x1 = (3*m + e1*m^3)/(3*m^2 + e1)); [m^3*x1, x1^2 - e1, m*x1, m*x1 - 1]);
  my(E1 = (e1) -> [A*B + e1*A - u^3, A*B + e1*B - v^3], vars = [A, B, u, v]);
  my(x0 = (m^3 + 3*m)/(3*m^2 + 1), phi26 = [m^3*x0, x0^2 - 1, m*x0, m*x0 - 1], phi27 = [m^3*x0 + 1, x0^2, m*x0, m*x0 - 1]);
  printf("IV.26 is C1_1: %s;  C1_-1 lands on X_-1: %s\n", if (C1(1) == phi26, "yes", "NO"), if (substvec(E1(-1), vars, C1(-1)) == [0, 0], "yes", "NO"));
  my(c2 = subst(C1(-1), m, 2));
  printf("IV.27: C1_-1 at Diophantus' m = 2 (his first attempt 8x, x^2 + 1) gives x = %s: A = %s, negative\n", 2*subst((3*m - m^3)/(3*m^2 - 1), m, 2)/2, c2[1]);
  \\ A > 0 and A > 1 (so that AB - B = B(A - 1) > 0): A - 1 = -(m^2 - 1)^3/(3m^2 - 1)
  printf("C1_-1: A - 1 = -(m^2 - 1)^3/(3m^2 - 1): %s\n", if (C1(-1)[1] - 1 == -(m^2 - 1)^3/(3*m^2 - 1), "yes", "NO"));
  my(c45 = subst(C1(-1), m, 4/5));
  printf("C1_-1 at m = 4/5: A = %s, B = %s, AB - A = %s, AB - B = %s\n", c45[1], c45[2], c45[1]*c45[2] - c45[1], c45[1]*c45[2] - c45[2]);
  my(tau = (P) -> [P[1] + 1, P[2] + 1, P[4], P[3]]);
  \\ tau maps X_1 to X_-1 (exchanging the two cubes): E_-1(tau(P)) = E_1(P) with the equations swapped
  printf("tau maps X_1 to X_-1: %s;  IV.27 is tau(IV.26), with the same m: %s\n",
    if (substvec(E1(-1), vars, tau([A, B, u, v])) == [A*B + B - v^3, A*B + A - u^3], "yes", "NO"),
    if (tau(phi26) == vecextract(phi27, [1, 2, 4, 3]), "yes", "NO"));
}
\\ VI.17-VI.22: the forms A + L for the triangles of Diophantus' devices.  D2 (VI.19, VI.20): the triangle from the odd
\\ number 2x + 1, divided by x + 1.  D3 (VI.21): the triangle from x, 1, with the perimeter made a square, x = 2/(m^2 - 2).
{
  my(T = [(2*x + 1)/(x + 1), 2*x, (2*x^2 + 2*x + 1)/(x + 1)], Ar = T[1]*T[2]/2, Pm = vecsum(T));
  printf("D2: P = %s; A + p = %s, A + b = %s, A + h = %s, A + P = %s\n", Str(Pm), Str(Ar + T[1]), Str(factor(Ar + T[2])),
    Str(factor(Ar + T[3])), Str(factor(Ar + Pm)));
  my(x0 = 2/(m^2 - 2), T3 = [2*x0, x0^2 - 1, x0^2 + 1], A3 = T3[1]*T3[2]/2, P3 = vecsum(T3));
  printf("D3: A + P = 2 m^4/(m^2 - 2)^3: %s; A + (x^2 - 1) = -m^4 (m^2 - 4)/(m^2 - 2)^3: %s\n",
    if (A3 + P3 == 2*m^4/(m^2 - 2)^3, "yes", "NO"), if (A3 + T3[2] == -m^4*(m^2 - 4)/(m^2 - 2)^3, "yes", "NO"));
  my(fh = numerator(A3 + T3[3]), f2 = numerator(A3 + T3[1]));
  printf("D3: A + h = (%s)/(m^2 - 2)^3, A + 2x = (%s)/(m^2 - 2)^3; squarefree: %s, %s\n", Str(fh), Str(f2),
    poldisc(fh) != 0, poldisc(f2) != 0);
}

\\ ================================================================ Batch 5: threefolds and fourfolds
print("--- threefolds and fourfolds ---");

\\ ---------------------------------------------------------------- II.32, II.33
\\ II.32: A^2 + B, B^2 + C, C^2 + A squares (u, v, w).  Diophantus: x, 2x + 1, 4x + 3 (two conditions), then
\\ (4x + 3)^2 + x = (4x - 4)^2, x = 7/57: numbers 7/57, 71/57, 199/57.
\\ II.33: A^2 - B etc.  Diophantus: x + 1, 2x + 1, 4x + 1 (two conditions), then 16x^2 + 7x = 25x^2, x = 7/9.
\\ The family (F2): A^2 + ep B = u^2, B^2 + ep C = v^2, C^2 + ep A = w^2.  Phi_ep(la, mu, nu): u = A + la,
\\ v = B + mu, w = C + nu: three linear equations ep B - 2 la A = la^2, ep C - 2 mu B = mu^2, ep A - 2 nu C = nu^2.
{
  my(E = [A^2 + ep*B - u^2, B^2 + ep*C - v^2, C^2 + ep*A - w^2], vars = [A, B, C, u, v, w]);
  my(S = matsolve([-2*la, ep, 0; 0, -2*mu, ep; ep, 0, -2*nu], [la^2; mu^2; nu^2]));
  my(Phi = [S[1, 1], S[2, 1], S[3, 1], S[1, 1] + la, S[2, 1] + mu, S[3, 1] + nu]);
  report("II.32/33 family, ep symbolic", E, vars, Phi, [la, mu, nu], 3, [u - A, v - B, w - C], 0, 0);
  report("II.32", substvec(E, [ep], [1]), vars, substvec(Phi, [ep], [1]), [la, mu, nu], 3, [u - A, v - B, w - C], [1, 1, -7], [7/57, 71/57, 199/57]);
  \\ II.33, level L: la = mu = 1 kept (the last step needs the constant term (2 mu la^2 - mu^2)^2 - la to vanish),
  \\ the last square (rho x)^2: a line through x = 0
  my(x3 = 7/(rho^2 - 16), phiL = [x3 + 1, 2*x3 + 1, 4*x3 + 1, x3, x3 + 1 - 1 + x3, rho*x3]);
  phiL[5] = 2*x3;   \\ v = B - 1
  report("II.33, level L", substvec(E, [ep], [-1]), vars, phiL, [rho], 3, 0, [5], [16/9, 23/9, 37/9]);
  my(nuL = substvec(w - C, vars, phiL));
  printf("II.33, level L, is Phi_-1(-1, -1, nu(rho)): %s\n", if (substvec(Phi, [ep, la, mu, nu], [-1, -1, -1, nuL]) == phiL, "yes", "NO"));
  printf("II.33, level T (the last step of II.32): Phi_-1 is birational (above); Diophantus' first steps are u - A = v - B = -1 = ep\n");
}

\\ ---------------------------------------------------------------- II.34, II.35, III.1
\\ II.34: x_i^2 + s squares (s = sum).  Diophantus: ((m - n)/2)^2 + mn is a square; 12 = 1.12 = 2.6 = 3.4; numbers
\\ 11/2 x, 2x, 1/2 x, sum 12 x^2, so 8x = 12x^2, x = 2/3: numbers 11/3, 4/3, 1/3.
\\ II.35: x_i^2 - s; ((m + n)/2)^2 - mn; numbers 13/2 x, 4x, 7/2 x, sum 12 x^2: x = 7/6: 91/12, 14/3, 49/12.
\\ Level L: N = 12 free (rule (i)), and its three factorizations m_i . N/m_i free (rule (ii): "a number separable into
\\ two factors in three ways").  The family x_i^2 + ep s = u_i^2: x_i = (m_i - ep N/m_i) x/2, u_i = (m_i + ep N/m_i) x/2,
\\ sum N x^2.  Scaling (N, m_i) -> (t^2 N, t m_i) does not change the numbers, so m_1 = 1.
{
  my(E = [A^2 + ep*(A + B + C) - u^2, B^2 + ep*(A + B + C) - v^2, C^2 + ep*(A + B + C) - w^2], vars = [A, B, C, u, v, w]);
  my(ms = [1, m, n], xs = vector(3, i, (ms[i] - ep*N/ms[i])/2), x0 = vecsum(xs)/N);
  my(Phi = concat(xs*x0, vector(3, i, (ms[i] + ep*N/ms[i])/2*x0)));
  my(psi = [(A + B + C)/(u + A)^2, (v + B)/(u + A), (w + C)/(u + A)]);
  report("II.34/35 family, ep symbolic", E, vars, Phi, [N, m, n], 3, psi, 0, 0);
  report("II.34", substvec(E, [ep], [1]), vars, substvec(Phi, [ep], [1]), [N, m, n], 3, psi, [1/12, 1/2, 1/3], [11/3, 4/3, 1/3]);
  report("II.35", substvec(E, [ep], [-1]), vars, substvec(Phi, [ep], [-1]), [N, m, n], 3, psi, [1/12, 1/2, 1/3], [91/12, 14/3, 49/12]);
}
\\ III.1: s - x_i^2 squares.  Diophantus: two squares x^2, 4x^2, sum 5x^2 = s; x, 2x two of the numbers; 5 = (2/5)^2 + (11/5)^2
\\ (II.9), the third (2/5) x; 17/5 x = 5 x^2, x = 17/25: numbers 17/25, 34/25, 34/125.
\\ Level L: the squares p^2, q^2 free, the numbers p x, q x, and the third a point (a, b) of a^2 + b^2 = p^2 + q^2 by II.9
\\ (the chord through (p, q) of slope k).  Scaling (p, q) changes nothing, so p = 1.  Level T: the second number too by
\\ II.9 (slope k2), instead of the swap q x.
III1pt(p0, q0, kk) = my(xi = -2*(p0 + kk*q0)/(1 + kk^2)); [p0 + xi, q0 + kk*xi];
{
  my(E = [A + B + C - A^2 - u^2, A + B + C - B^2 - v^2, A + B + C - C^2 - w^2], vars = [A, B, C, u, v, w]);
  my(N0 = 1 + q^2, P3 = III1pt(1, q, k), x0 = (1 + q + P3[1])/N0);
  my(phiL = [x0, q*x0, P3[1]*x0, q*x0, x0, P3[2]*x0]);
  report("III.1, level L", E, vars, phiL, [q, k], 3, 0, [2, -1/3], [17/25, 34/25, 34/125]);
  my(P2 = III1pt(1, q, k2), xT = (1 + P2[1] + P3[1])/N0);
  my(phiT = [xT, P2[1]*xT, P3[1]*xT, q*xT, P2[2]*xT, P3[2]*xT]);
  my(psiT = [u/A, (v/A - u/A)/(B/A - 1), (w/A - u/A)/(C/A - 1)]);
  report("III.1, level T", E, vars, phiT, [q, k2, k], 3, psiT, 0, 0);
}

\\ ---------------------------------------------------------------- III.2, III.3, III.4
\\ III.2: s^2 + x_i squares: s = x, numbers 3x^2, 8x^2, 15x^2, 26 x^2 = x.  III.3: s^2 - x_i: s = 4x, numbers 7x^2, 12x^2, 15x^2,
\\ 34 x^2 = 4x.  III.4: x_i - s^2: s = x, numbers 2x^2, 5x^2, 10x^2, 17 x^2 = x.
\\ The family s^2 + ep x_i = de u_i^2 (III.2: (1, 1), III.3: (-1, 1), III.4: (-1, -1)): u_i = k_i s, x_i = ep (de k_i^2 - 1) s^2,
\\ and the sum gives s = 1/(ep sum (de k_i^2 - 1)).  Level L: k_i free (rule (ii), the stated conditions).
{
  my(Fam = (e0, d0) -> my(xs = vector(3, i, e0*(d0*[k, m, n][i]^2 - 1)), s0 = 1/vecsum(xs)); concat(xs*s0^2, [k, m, n]*s0));
  my(Ef = (e0, d0) -> [(A + B + C)^2 + e0*A - d0*u^2, (A + B + C)^2 + e0*B - d0*v^2, (A + B + C)^2 + e0*C - d0*w^2], vars = [A, B, C, u, v, w]);
  my(psi = [u/(A + B + C), v/(A + B + C), w/(A + B + C)]);
  report("III.2", Ef(1, 1), vars, Fam(1, 1), [k, m, n], 3, psi, [2, 3, 4], [3/676, 8/676, 15/676]);
  report("III.3", Ef(-1, 1), vars, Fam(-1, 1), [k, m, n], 3, psi, [3/4, 1/2, 1/4], [28/289, 48/289, 60/289]);
  report("III.4", Ef(-1, -1), vars, Fam(-1, -1), [k, m, n], 3, psi, [1, 2, 3], [2/289, 5/289, 10/289]);
}

\\ ---------------------------------------------------------------- III.10, III.11
\\ III.10: xy + a, yz + a, zx + a squares (a = 12).  Diophantus: xy = 25 - 12, yz = 16 - 12; then 52 x^2 + 12 must be a
\\ square, and 52 = 4 . 13 is not one; "the product is a square if both are squares": two squares c^2, d^2 with
\\ c^2 + a, d^2 + a squares: 4, 1/4.  Numbers 4x, 1/x, x/4, and x^2 + 12 = (x + 3)^2, x = 1/2: (2, 2, 1/8).
\\ III.11: the same with -a (a = 10): c^2 = 30 1/4, d^2 = 12 1/4, and 5929 x^2 - 160 = (77 x - 2)^2, x = 41/77.
\\ Level L: c = (f - a/f)/2 (so c^2 + a = ((f + a/f)/2)^2, the method of II.34), d likewise with g, and the last square
\\ (c d x + ka)^2.  III.11 is the member a -> -a of the same family (F1).
III10(aa) =
{
  my(c = (f - aa/f)/2, d = (g - aa/g)/2, x0 = (aa - ka^2)/(2*c*d*ka));
  [c^2*x0, 1/x0, d^2*x0, (f + aa/f)/2, (g + aa/g)/2, c*d*x0 + ka];
}
{
  my(E = (aa) -> [A*B + aa - u^2, B*C + aa - v^2, C*A + aa - w^2], vars = [A, B, C, u, v, w]);
  report("III.10", E(a), vars, III10(a), [f, g, ka], 3, 0, 0, 0);
  printf("III.10: Diophantus' (a, f, g, ka) = (12, 6, 4, 3) give %s\n", Str(substvec(III10(a), [a, f, g, ka], [12, 6, 4, 3])[1..3]));
  report("III.11", E(-a), vars, III10(-a), [f, g, ka], 3, 0, 0, 0);
  printf("III.11: Diophantus' (a, f, g, ka) = (10, 10, 5, -1/2) give %s\n", Str(substvec(III10(-a), [a, f, g, ka], [10, 10, 5, -1/2])[1..3]));
  \\ the degree at the generic point P: c = +-sqrt(AB) (AB = c^2), f = u + c, d = +-sqrt(BC), g = v + d, ka = w - c d x
  my(P = substvec(III10(a), [f, g, ka], [zg1, zg2, zg3]), c0 = (zg1 - a/zg1)/2, d0 = (zg2 - a/zg2)/2, cnt = 0);
  if (P[1]*P[2] != c0^2 || P[2]*P[3] != d0^2, error("III.10: AB, BC"));
  foreach([c0, -c0], cc, foreach([d0, -d0], dd, my(ff = P[4] + cc, gg = P[5] + dd, kk = P[6] - cc*dd/P[2]);
    if (substvec(III10(a), [f, g, ka], [ff, gg, kk]) == P, cnt++)));
  printf("III.10 (and III.11): degree %d (exact, generic point, a symbolic); the image lies in {AB, BC squares}\n", cnt);
}

\\ III.10, III.11, level T: the first number k, the product of the first two m^2 - a (as in III.10), the third number
\\ k + y + 2m (Diophantus' regular third number of IV.19 and V.3, Euler's in Heath's note), and lines of slope la
\\ through the resulting point of the conic k v^2 - y w^2 = a(k - y) (the method of the Lemma to VI.15).
III10T(aa) =
{
  my(y0 = (m^2 - aa)/k, v0 = m + y0, w0 = m + k);
  my(q = k*(v0 + s)^2 - y0*(w0 + la*s)^2 - aa*(k - y0), s0 = -polcoef(q, 1, s)/polcoef(q, 2, s));
  my(V0 = v0 + s0, W0 = w0 + la*s0);
  [k, y0, (V0^2 - aa)/y0, m, V0, W0];
}
{
  my(E = (aa) -> [A*B + aa - u^2, B*C + aa - v^2, C*A + aa - w^2], vars = [A, B, C, u, v, w]);
  my(psi = [A, u, (w - u - A)/(v - u - B)]);
  report("III.10, level T", E(a), vars, III10T(a), [k, m, la], 3, psi, 0, 0);
  report("III.11, level T", E(-a), vars, III10T(-a), [k, m, la], 3, psi, 0, 0);
  \\ III.15 and III.16: the case a = -1 in the variables A +- 1 etc.
  foreach([1, -1], e, my(ph = III10T(-1), phT = [ph[1] - e, ph[2] - e, ph[3] - e, ph[4], ph[5], ph[6]]);
    my(E2 = [(A + e)*(B + e) - 1 - u^2, (B + e)*(C + e) - 1 - v^2, (C + e)*(A + e) - 1 - w^2]);
    my(psi2 = [A + e, u, (w - u - A - e)/(v - u - B - e)]);
    report(if (e == 1, "III.15, level T", "III.16, level T"), E2, vars, phT, [k, m, la], 3, psi2, 0, 0));
}

\\ ---------------------------------------------------------------- III.12, III.13
\\ III.12: xy + z, yz + x, zx + y squares.  Diophantus: the square x^2 + 6x + 9, third number 9, first x, second x + 6; then
\\ 10x + 54, 10x + 6 squares, differing by 48: 64, 16, x = 1: (1, 7, 9).  Level L: the square (x + c)^2, third c^2, second
\\ x + 2c; the two squares differ by D = 2c(c^2 - 1), split as (r - s)(r + s) with r - s = de.  (The square (al x + c)^2
\\ with al != 1 makes the difference depend on x, which his next step does not allow: al keeps its value.)
{
  my(E = [A*B + C - u^2, B*C + A - v^2, C*A + B - w^2], vars = [A, B, C, u, v, w]);
  my(D = 2*c*(c^2 - 1), r0 = (de + D/de)/2, s0 = (D/de - de)/2, x0 = (s0^2 - 2*c)/(c^2 + 1));
  report("III.12", E, vars, [x0, x0 + 2*c, c^2, x0 + c, r0, s0], [c, de], 3, 0, [3, 4], [1, 7, 9]);
}
\\ III.13: xy - z, yz - x, zx - y squares.  Diophantus: x, x + 4, third 4x (so xy - z = x^2); then 4x^2 + 15x, 4x^2 - x - 4
\\ squares, difference 4(4x + 1), and ((4x + 5)/2)^2 = 4x^2 + 15x: x = 5/4, (5/4, 21/4, 5).  In general x, x + 2c, 2cx: the
\\ split d e = 2c (2cx + 1) gives a linear equation only if (la c)^2 = 2c for d = la (2cx + 1), so c must be twice a square.
\\ Level L: c = 2 kept, the split forced: a single point.  Level R: c = 2 si^2 (rule (ii) for the implicit condition).
{
  my(E = [A*B - C - u^2, B*C - A - v^2, C*A - B - w^2], vars = [A, B, C, u, v, w]);
  my(c0 = 2*si^2, hs = ((2*c0*x + 1)/si + 2*c0*si)/2, eq = hs^2 - (2*c0*x^2 + (4*c0^2 - 1)*x));
  if (poldegree(eq, x) != 1, error("III.13: not linear"));
  my(x0 = -polcoef(eq, 0, x)/polcoef(eq, 1, x), hd = ((2*c0*x0 + 1)/si - 2*c0*si)/2);
  my(phi = [x0, x0 + 2*c0, 2*c0*x0, x0, subst(hs, x, x0), hd]);
  report("III.13, level R", E, vars, phi, [si], 3, 0, [1], [5/4, 21/4, 5]);
  printf("III.13, level L: c = 2 and the split are forced, so Diophantus' point (5/4, 21/4, 5) only\n");
}

\\ ---------------------------------------------------------------- III.15, III.16
\\ III.15: xy + x + y etc. squares.  First method: the Lemma a^2 (a+1)^2 + a^2 + (a+1)^2 = (a^2 + a + 1)^2; numbers 4, 9, x;
\\ 5x + 4, 10x + 9 squares, difference 5(x + 1), ((x + 6)/2)^2 = 10x + 9: x = 28.  Level L: a free; x = 4(a^2 + a + 1).
{
  my(E = [A*B + A + B - u^2, B*C + B + C - v^2, C*A + C + A - w^2], vars = [A, B, C, u, v, w]);
  my(x0 = 4*(a^2 + a + 1));
  report("III.15, first method", E, vars, [a^2, (a + 1)^2, x0, a^2 + a + 1, (x0 + 2*a + 2)/2, (x0 - 2*a)/2], [a], 3, 0, [2], [4, 9, 28]);
}
\\ III.15, second method, and III.16: the family (A + ep)(B + ep) - 1 etc. squares (ep = 1: III.15, ep = -1: III.16).
\\ Two numbers with (B + ep) = ka^2 (A + ep) (the stated ratio of squares, Diophantus' 4) and the product condition
\\ (ka (A + ep))^2 - 1 = (ka (A + ep) - rho)^2; then Y = (A + ep)(C + ep) with Y - 1, ka^2 Y - 1 squares: the
\\ difference ka^2 - 1 of ka^2 Y - 1 and ka^2 (Y - 1) is split as si . (ka^2 - 1)/si ("the usual method").
III15(e0) =
{
  my(A0 = (rho^2 + 1)/(2*ka*rho) - e0, B0 = ka^2*(A0 + e0) - e0);
  my(v2 = (si + (ka^2 - 1)/si)/2, v1 = ((ka^2 - 1)/si - si)/(2*ka), Y = v1^2 + 1, C0 = Y/(A0 + e0) - e0);
  [A0, B0, C0, ka*(A0 + e0) - rho, v2, v1];
}
{
  my(E = (e0) -> [(A + e0)*(B + e0) - 1 - u^2, (B + e0)*(C + e0) - 1 - v^2, (C + e0)*(A + e0) - 1 - w^2], vars = [A, B, C, u, v, w]);
  report("III.15, second method", E(1), vars, III15(1), [ka, rho, si], 3, 0, 0, 0);
  report("III.16", E(-1), vars, III15(-1), [ka, rho, si], 3, 0, 0, 0);
  \\ Diophantus' values: III.15 (3/10, 21/5, 7/10) with ka = 2, rho = 5; III.16 (13/8, 7/2, 3) with ka = 2, rho = 2
  foreach([[1, 5, [3/10, 21/5, 7/10]], [-1, 2, [13/8, 7/2, 3]]], c,
    my(Q = substvec(III15(c[1]), [ka, rho], [2, c[2]]), ss = List());
    foreach(nfroots(, numerator(Q[3] - c[3][3])), r, listput(ss, r));
    printf("%s: ka = 2, rho = %d, si in %s give %s\n", if (c[1] == 1, "III.15", "III.16"), c[2], Str(Vec(ss)),
      Str(apply(r -> substvec(Q, [si], [r])[1..3], Vec(ss)))));
  \\ the degree: the point gives A + ep, B + ep, so ka^2 = (B + ep)/(A + ep), ka = +-; rho = ka (A + ep) - u; si from v, v1
  my(P = substvec(III15(1), [ka, rho, si], [zg1, zg2, zg3]), cnt = 0);
  foreach([zg1, -zg1], kk, my(rr = kk*(P[1] + 1) - P[4]);
    foreach([1, -1], sgn, my(vv1 = sgn*P[6], vv2 = P[5], ssi = vv2 - kk*vv1);   \\ v2 + ka v1 = (ka^2 - 1)/si, v2 - ka v1 = si
      if (iferr(substvec(III15(1), [ka, rho, si], [kk, rr, ssi]) == P, e, 0), cnt++)));
  printf("III.15 (second method): degree %d (exact, generic point)\n", cnt);
}

\\ ---------------------------------------------------------------- IV.19
\\ xy + 1 etc. squares, "indeterminately".  Diophantus: products (k x + 1)^2 - 1 and (l x + 1)^2 - 1 with the second number
\\ x; the third condition is a square identically iff 4kl + 1 is a square and the middle coefficient fits, which needs k, l
\\ consecutive ("any two consecutive numbers"); he takes 1, 2: (x + 2, x, 4x + 4).  Level L: k free and x free.
{
  my(E = [A*B + 1 - u^2, B*C + 1 - v^2, C*A + 1 - w^2], vars = [A, B, C, u, v, w]);
  report("IV.19", E, vars, [k^2*x + 2*k, x, (k + 1)^2*x + 2*(k + 1), k*x + 1, (k + 1)*x + 1, k*(k + 1)*x + 2*k + 1], [k, x], 3, 0, 0, 0);
}

\\ ---------------------------------------------------------------- III.19 (a fourfold)
\\ Four numbers with s^2 +- x_i squares.  Diophantus: four right triangles with a common hypotenuse h ("we saw how to divide a
\\ square into two squares in an infinite number of ways", II.8); s = h x, x_i = 2 p_i b_i x^2, so s^2 +- x_i = (p_i +- b_i)^2 x^2.
\\ He builds four triangles with hypotenuse 65.  Level L (the stated method of II.8): four points of the unit circle, slopes t_i.
\\ The checks are split so that they stay small: with the scale X kept as a symbol, the numbers are 2 p_i b_i X^2 with
\\ U_i = (p_i + b_i) X, V_i = (p_i - b_i) X, and their sum is X exactly when X = 1/(2 sum p_i b_i).  So the equations hold iff
\\ X^2 +- 2 p_i b_i X^2 = (p_i +- b_i)^2 X^2, one variable t_i at a time; the inverse t_i = b_i/(1 + p_i), with
\\ p_i +- b_i = (U_i, V_i)/s, is checked the same way.  An injective map from four parameters to the fourfold X is dominant.
{
  my(ok = 1, inv = 1, ts = [t1, t2, t3, t4]);
  for (i = 1, 4, my(tt = ts[i], pp = (1 - tt^2)/(1 + tt^2), bb = 2*tt/(1 + tt^2), xi = 2*pp*bb*Xs^2, Ui = (pp + bb)*Xs, Vi = (pp - bb)*Xs);
    if (Xs^2 + xi != Ui^2 || Xs^2 - xi != Vi^2, ok = 0);
    my(p2 = (Ui + Vi)/(2*Xs), b2 = (Ui - Vi)/(2*Xs)); if (b2/(1 + p2) != tt, inv = 0));
  printf("III.19: s^2 +- x_i squares: %s;  inverse t_i = b_i/(1 + p_i): %s;  so birational (level L)\n", if (ok, "yes", "NO"), if (inv, "verified", "FAILS"));
  my(D = [39, 52; 25, 60; 33, 56; 16, 63], T = [1/2, 2/3, 4/7, 7/9], okD = 1);
  for (i = 1, 4, my(tt = T[i]); if ([(1 - tt^2)/(1 + tt^2), 2*tt/(1 + tt^2)] != [D[i, 1], D[i, 2]]/65, okD = 0));
  my(xx = 1/(2*sum(i = 1, 4, D[i, 1]*D[i, 2]/65^2)));
  printf("III.19: Diophantus' triangles are t = 1/2, 2/3, 4/7, 7/9: %s; his first number %s\n", if (okD, "yes", "NO"), 2*D[1, 1]*D[1, 2]/65^2*xx^2);
}

\\ ---------------------------------------------------------------- IV.6, IV.7
\\ IV.6: x^3 + m^2 = c^3, y^2 + m^2 = d^2 (the same square m^2 added to a cube and a square makes a cube and a square).
\\ Diophantus: cube x^3, square 9x^2; 9 = 9 . 1 gives the added square ((9 - 1)/2)^2 x^2 = 16x^2; x^3 + 16x^2 = 8x^3, x = 16/7.
\\ Level L: y = k x (rule (i)), m = (k^2/n - n)/2 x (II.10-like: the factors n, k^2/n), and the cube (t x)^3.
{
  my(E = [x^3 + z^2 - c^3, y^2 + z^2 - w^2], vars = [x, y, z, c, w]);
  my(be = (k^2/n - n)/2, x0 = be^2/(t^3 - 1));
  report("IV.6", E, vars, [x0, k*x0, be*x0, t*x0, (k^2/n + n)/2*x0], [k, n, t], 3, [y/x, w/x - z/x, c/x], [3, 1, 2], [16/7, 48/7, 64/7]);
}
\\ IV.7: x^3 + m^2 = d^2, y^2 + m^2 = c^3 ("the opposite").  Diophantus supposes y^2 + m^2 equal to the cube x^3 itself; then
\\ x^3 = a^2 + b^2, m^2 = 2ab (so x^3 + m^2 = (a + b)^2, y = a - b), with 2ab a square: a, b = s, 2 k^2 s (his k = 1), and
\\ (1 + 4k^4) s^2 a cube: s = (1 + 4k^4) l^3.  Level L: k, l free.  The image lies on {c = x}.
{
  my(E = [x^3 + z^2 - w^2, y^2 + z^2 - c^3], vars = [x, y, z, w, c]);
  my(s0 = (1 + 4*k^4)*l^3, c0 = (1 + 4*k^4)*l^2);
  report("IV.7", E, vars, [c0, s0*(2*k^2 - 1), 2*k*s0, s0*(1 + 2*k^2), c0], [k, l], 3, 0, [1, 1], [5, 5, 10]);
}

\\ ---------------------------------------------------------------- IV.38
\\ s x triangular, s y a square, s z a cube (s = x + y + z).  Diophantus: s = X^2, numbers T/X^2, Q/X^2, K/X^2 with T + Q + K = X^4;
\\ Q = (X^2 - 1)^2, K = 8, T = 2X^2 - 9; 8T + 1 = 16X^2 - 71 = (4X - 1)^2, X = 9: T = 153, Q = 6400, K = 8.
\\ In general Q = (X^2 - be)^2, K = ta^3, and 8T + 1 = 16 be X^2 - (8 be^2 + 8 ta^3 - 1) must be a square: 16 be must be a
\\ square.  Level L: be = 1 kept, ta and the last square (4X - rho)^2 free.  Level R: be = si^2.
{
  my(E = [(x + y + z)*x - n*(n + 1)/2, (x + y + z)*y - m^2, (x + y + z)*z - k^3], vars = [x, y, z, n, m, k]);
  my(X0 = (8*si^4 + 8*ta^3 - 1 + rho^2)/(8*si*rho), T0 = 2*si^2*X0^2 - si^4 - ta^3);
  my(phi = [T0/X0^2, (X0^2 - si^2)^2/X0^2, ta^3/X0^2, (4*si*X0 - rho - 1)/2, X0^2 - si^2, ta]);
  report("IV.38, level R", E, vars, phi, [si, ta, rho], 3, 0, [1, 2, 1], [17/9, 6400/81, 8/81]);
  report("IV.38, level L", E, vars, substvec(phi, [si], [1]), [ta, rho], 3, 0, [2, 1], [17/9, 6400/81, 8/81]);
  \\ the degree at level R, at the generic point: X = +-sqrt(s), si = +-sqrt(X^2 - m), ta = k, rho = 4 si X - 2n - 1
  my(P = substvec(phi, [si, ta, rho], [zg1, zg2, zg3]), X0 = substvec(X0, [si, ta, rho], [zg1, zg2, zg3]), cnt = 0);
  if (P[1] + P[2] + P[3] != X0^2 || X0^2 - P[5] != zg1^2, error("IV.38: X, si"));
  foreach([X0, -X0], XX, foreach([zg1, -zg1], ss, my(rr = 4*ss*XX - 2*P[4] - 1);
    if (iferr(substvec(phi, [si, ta, rho], [ss, P[6], rr]) == P, e, 0), cnt++)));
  printf("IV.38, level R: degree %d (exact, generic point)\n", cnt);
}

\\ ---------------------------------------------------------------- V.27, V.28
\\ V.27: three squares, the sum of any two plus a a square (a = 15).  Diophantus: one square 9; the other two each + 24 a
\\ square: the factor pairs 4/x, 6x and 3/x, 8x of 24, sides 2/x - 3x and 1 1/2/x - 4x; their sum + 15 = 6 1/4/x^2 + 25x^2 - 9
\\ = 25x^2, x = 5/6.  V.28 (minus a, a = 13): one square 25, factors (3x, 4/x), (4x, 3/x) of 12, and the term in 1/x^2 kept.
\\ In general: the first square c^2, D = c^2 + a, sides (al_i/x - (D/al_i) x)/2; the last step needs al_1^2 + al_2^2 to be a
\\ square (his 4, 3), and then x = rho/(2c).  Level L: al_2/al_1 = 3/4 kept, c free.  Level R: al = (1 - ta^2, 2 ta).
V27(aa) =
{
  my(al = [1 - ta^2, 2*ta], D = k^2 + aa, x0 = (1 + ta^2)/(2*k), S = vector(2, i, (al[i]/x0 - D/al[i]*x0)/2));
  my(ga = D*(1 + ta^2)/(2*al[1]*al[2]));
  [k, S[1], S[2], (al[1]/x0 + D/al[1]*x0)/2, ga*x0, (al[2]/x0 + D/al[2]*x0)/2];
}
{
  my(E = (aa) -> [A^2 + B^2 + aa - u^2, B^2 + C^2 + aa - v^2, C^2 + A^2 + aa - w^2], vars = [A, B, C, u, v, w]);
  report("V.27, level R", E(a), vars, V27(a), [k, ta], 3, 0, 0, 0);
  report("V.27, level L", E(a), vars, substvec(V27(a), [ta], [1/3]), [k], 3, 0, 0, 0);
  printf("V.27: Diophantus' (a, k, ta) = (15, 3, 1/3) give the sides %s\n", Str(substvec(V27(a), [a, k, ta], [15, 3, 1/3])[1..3]));
  report("V.28, level R", E(-a), vars, V27(-a), [k, ta], 3, 0, 0, 0);
  printf("V.28: Diophantus' (a, k, ta) = (13, 5, 1/3) give the sides %s\n", Str(substvec(V27(-a), [a, k, ta], [13, 5, 1/3])[1..3]));
}

\\ ---------------------------------------------------------------- V.15, V.16, V.17 (cubic threefolds)
\\ V.15: s^3 + x_i cubes; V.16: s^3 - x_i cubes; V.17: x_i - s^3 cubes (s = the sum).  With the cube (k_i s)^3 the numbers are
\\ x_i = (k_i^3 + de) s^3 (V.15: de = -1; V.17: de = 1; V.16 is V.17 with k -> -k), and the sum gives sum k_i^3 + 3 de = si^2,
\\ s = 1/si.  V.15: sides 2, 3, 4 give 96, not a square; Diophantus takes the sides m + 1, 2 - m, 2 (the m^3 cancel, and the
\\ m^2 coefficient 9 is a square) and 9m^2 - 9m + 14 = (3m - 4)^2, m = 2/15; then 2916 x^2 = 225.  V.17: sides m, 3 - m, 1 and
\\ 9m^2 - 27m + 31 = (3m - 7)^2, m = 6/5, x = 5/17.  In general the sides m, 3 ka^2 - m (the m^2 coefficient 9 ka^2 a square)
\\ and ga, and the square (ta - 3 ka m)^2.  Level L: ka = 1 (his 3), ga and ta free.  Level R: ka free.
V1517(de) =
{
  my(m0 = (27*ka^6 + ga^3 + 3*de - ta^2)/(27*ka^4 - 6*ka*ta), ks = [m0, 3*ka^2 - m0, ga], s0 = 1/(ta - 3*ka*m0));
  concat(vector(3, i, (ks[i]^3 + de)*s0^3), ks*s0);
}
{
  my(E = (de) -> my(S = A + B + C); [A - de*S^3 - u^3, B - de*S^3 - v^3, C - de*S^3 - w^3], vars = [A, B, C, u, v, w]);
  report("V.15, level R", E(-1), vars, V1517(-1), [ka, ga, ta], 3, 0, [1, 2, 7], [769/78732, 18577/157464, 875/5832]);
  report("V.15, level L", E(-1), vars, substvec(V1517(-1), [ka], [1]), [ga, ta], 3, 0, [2, 7], [769/78732, 18577/157464, 875/5832]);
  report("V.17, level R", E(1), vars, V1517(1), [ka, ga, ta], 3, 0, [1, 1, 7], [341/4913, 854/4913, 250/4913]);
  \\ the degree at level R, at the generic point: si = 1/s, k_i = u_i/s; ka^2 = (k_1 + k_2)/3, so ka = +-; ta = si + 3 ka k_1
  foreach([-1, 1], de, my(P = substvec(V1517(de), [ka, ga, ta], [zg1, zg2, zg3]), S = P[1] + P[2] + P[3], cnt = 0);
    if ((P[4] + P[5])/S/3 != zg1^2, error("V.15/17: ka"));
    foreach([zg1, -zg1], kk, my(tt = 1/S + 3*kk*P[4]/S);
      if (iferr(substvec(V1517(de), [ka, ga, ta], [kk, P[6]/S, tt]) == P, e, 0), cnt++));
    printf("%s, level R: degree %d (exact, generic point)\n", if (de == -1, "V.15", "V.17"), cnt));
}
\\ V.16: Diophantus needs three positive cubes less than 1 with 3 - their sum a square.  He takes the square 2 1/4, so the
\\ cubes sum to 3/4, i.e. 162 = 5^3 + 4^3 - 3^3 in sixths; "we have it in the Porisms" that the difference of two cubes is a sum
\\ of two cubes: 4^3 - 3^3 = (40/91)^3 + (303/91)^3 (the tangent construction, as Vieta writes it); then s = 2/3.
{
  my(E = (de) -> my(S = A + B + C); [A - de*S^3 - u^3, B - de*S^3 - v^3, C - de*S^3 - w^3], vars = [A, B, C, u, v, w]);
  my(k3 = [5/6, 40/91/6, 303/91/6], s0 = 2/3, P = concat(vector(3, i, (1 - k3[i]^3)*s0^3), k3*s0));
  printf("V.16: 4^3 - 3^3 = (40/91)^3 + (303/91)^3: %s; sum of the cubes %s; Diophantus' point on X: %s; numbers %s\n",
    if (4^3 - 3^3 == (40/91)^3 + (303/91)^3, "yes", "NO"), vecsum(vector(3, i, k3[i]^3)),
    if (substvec(E(1), vars, [P[1], P[2], P[3], -P[4], -P[5], -P[6]]) == [0, 0, 0], "yes", "NO"), Str(P[1..3]));
}

\\ ---------------------------------------------------------------- Calabi-Yau threefolds and the fourfold IV.20
\\ A Calabi-Yau variety is not uniruled, so the image of a map from an affine space is at most a surface (threefold) or a
\\ threefold (fourfold), and in each problem below it is smaller.

\\ IV.16: sum a square, A^2 + B, B^2 + C, C^2 + A squares.  Diophantus: B = 4x; 4x = 2x . 2 gives A = x - 1; C = (4x + 1)^2 - 16x^2
\\ = 8x + 1; sum 13x = 169 y^2; C^2 + A = y^2 (10816 y^2 + 221) and 10816 y^2 + 221 = (104 y + 1)^2, y = 55/52.  His numbers
\\ make two constant terms vanish (the sum, and C^2 + A), which fixes B = 4x, the split and the "+ 1".  Level L: only the last
\\ square (104 y + ka)^2 is free.  IV.17 ("precisely similar", minus): the same with the signs changed.
{
  my(vars = [A, B, C, r, u, v, w]);
  foreach([1, -1], ep,
    my(E = [A + B + C - r^2, A^2 + ep*B - u^2, B^2 + ep*C - v^2, C^2 + ep*A - w^2]);
    \\ B = 4x, A = x - ep, C = 8x + ep (so that A^2 + ep B = (x + ep)^2, B^2 + ep C = (4x + ep)^2), sum 13x = (13y)^2
    my(x0 = 13*y^2, A0 = x0 - ep, B0 = 4*x0, C0 = 8*x0 + ep, q = 10816*y^2 + 221*ep);
    \\ C^2 + ep A = y^2 q (the constants cancel), and q = (104 y + ka)^2: y = (221 ep - ka^2)/(208 ka)
    if (C0^2 + ep*A0 != y^2*q, error("IV.16/17: the constants"));
    my(y0 = (221*ep - ka^2)/(208*ka), sub = (P) -> subst(P, y, y0));
    my(phi = [sub(A0), sub(B0), sub(C0), 13*y0, sub(x0 + ep), sub(4*x0 + ep), y0*(104*y0 + ka)]);
    report(if (ep == 1, "IV.16", "IV.17"), E, vars, phi, [ka], 3, 0, if (ep == 1, [1], 0), if (ep == 1, [55*55*13/52^2 - 1], 0)));
}

\\ IV.20 (a fourfold): four numbers, each product plus 1 a square.  Diophantus: the first x; the products with it
\\ (k x + 1)^2 - 1 for consecutive k = 1, 2, 3 give x + 2, 4x + 4, 9x + 6, and all conditions hold but one:
\\ 9x^2 + 24x + 13 = (3x - 4)^2, x = 1/16.  Level L: the first coefficient k free (consecutive k, k + 1, k + 2), and the last
\\ square (k(k + 2) x + rho)^2.
{
  my(vars = [X1, X2, X3, X4, U12, U13, U14, U23, U24, U34]);
  my(N = [X1, X2, X3, X4], E = List(), ix = [[1, 2], [1, 3], [1, 4], [2, 3], [2, 4], [3, 4]]);
  for (j = 1, 6, listput(E, N[ix[j][1]]*N[ix[j][2]] + 1 - vars[4 + j]^2));
  my(x0 = (rho^2 - 4*k^2 - 8*k - 1)/(4*k*(k + 1)*(k + 2) - 2*k*(k + 2)*rho));
  my(Nm = [x0, k^2*x0 + 2*k, (k + 1)^2*x0 + 2*(k + 1), (k + 2)^2*x0 + 2*(k + 2)]);
  my(phi = concat(Nm, [k*x0 + 1, (k + 1)*x0 + 1, (k + 2)*x0 + 1, k*(k + 1)*x0 + 2*k + 1, k*(k + 2)*x0 + rho, (k + 1)*(k + 2)*x0 + 2*k + 3]));
  report("IV.20", Vec(E), vars, phi, [k, rho], 4, 0, [1, -4], [1/16, 33/16, 17/4, 105/16]);
}

\\ IV.22: xyz + x, xyz + y, xyz + z squares.  Diophantus: product x^2 + 2x, first 1; the second (x + m)^2 - (x^2 + 2x) must
\\ divide the product, which needs m = 2: second 2x + 4, third x/2; then x^2 + 2x + x/2 = (ka x)^2 (his 4x^2), x = 5/6.
\\ Level L: ka free.  (In general, with the product (x + be)^2 - ps^2 and first ps^2, divisibility forces m = be + ps, and
\\ the square (ka x)^2 needs the constant term to vanish, be = ps: level R.)
{
  my(E = [A*B*C + A - u^2, A*B*C + B - v^2, A*B*C + C - w^2], vars = [A, B, C, u, v, w]);
  my(LR = (ps) -> my(x0 = (2*ps + 1/(2*ps^3))/(ka^2 - 1)); [ps^2, 2*ps*(x0 + 2*ps), x0/(2*ps^3), x0 + ps, x0 + 2*ps, ka*x0]);
  report("IV.22, level L", E, vars, LR(1), [ka], 3, 0, [2], [1, 17/3, 5/12]);
  report("IV.22, level R", E, vars, LR(ps), [ps, ka], 3, 0, [1, 2], [1, 17/3, 5/12]);
}
\\ IV.23: xyz - x, xyz - y, xyz - z squares.  Diophantus: first x, product x^2 + x, second 1, third x + 1; then x^2 + x - 1,
\\ x^2 - 1 with difference x = 1/2 . 2x, and (x + 1/4)^2 = x^2 + x - 1: x = 17/8.  Level L: the square (ka x)^2 in the product
\\ ka^2 x^2 + x and the second number si are free; the split of the double equation is forced.
{
  my(E = [A*B*C - A - u^2, A*B*C - B - v^2, A*B*C - C - w^2], vars = [A, B, C, u, v, w]);
  my(D = (ka^2*x + 1 - si^2)/si, la = ka/(2*si), hs = (la + D/la)/2, eq = hs^2 - (ka^2*x^2 + x - si));
  if (poldegree(eq, x) != 1, error("IV.23: not linear"));
  my(x0 = -polcoef(eq, 0, x)/polcoef(eq, 1, x), sub = (P) -> subst(P, x, x0));
  my(phi = [x0, si, (ka^2*x0 + 1)/si, ka*x0, sub(hs), sub((la - D/la)/2)]);
  report("IV.23", E, vars, phi, [ka, si], 3, 0, [1, 1], [17/8, 1, 25/8]);
}

\\ V.3, V.4: each number and each product plus (V.3, a = 5) or minus (V.4, a = 6) a given number a square.  "We have it in the
\\ Porisms": from consecutive squares, y^2 - a and (y + 1)^2 - a; the third twice their sum minus 1 (the regular extension);
\\ the last condition (2y + 1)^2 - 3a = (2y + 1 - rho)^2.  V.3: x + 3 = y and rho = 13, x = 1/26.  Level L: rho free.
\\ V.4 is the member a -> -a (F1).
V3(aa) =
{
  my(y0 = ((rho^2 + 3*aa)/(2*rho) - 1)/2, X0 = y0^2 - aa, Y0 = (y0 + 1)^2 - aa, Z0 = 2*(X0 + Y0) - 1);
  [X0, Y0, Z0, y0, y0 + 1, 2*y0 + 1 - rho, y0^2 + y0 - aa, 2*y0^2 + y0 - 2*aa, 2*y0^2 + 3*y0 + 1 - 2*aa];
}
{
  my(E = (aa) -> [A + aa - p^2, B + aa - b^2, C + aa - h^2, A*B + aa - u^2, A*C + aa - v^2, B*C + aa - w^2], vars = [A, B, C, p, b, h, u, v, w]);
  report("V.3", E(a), vars, V3(a), [rho], 3, 0, 0, 0);
  printf("V.3: Diophantus' (a, rho) = (5, 13) give %s\n", Str(substvec(V3(a), [a, rho], [5, 13])[1..3]));
  report("V.4", E(-a), vars, V3(-a), [rho], 3, 0, 0, 0);
}

\\ V.21 (and V.24): three squares S_i with the product plus each a square.  S_i = q_i^2 x^2 with q_i = p_i/b_i the ratio of the
\\ legs of a right triangle (so 1 + q_i^2 is a square), and the product x^2 forces q_1 q_2 q_3 to be a square: three
\\ triangles with p_1 p_2 p_3 b_1 b_2 b_3 a square.  Diophantus: (3, 4, 5) arbitrary, then "this is easy": (9, 40, 41),
\\ (8, 15, 17).  Heath's reconstruction: the second and third triangles formed from (h_1, p_1) and from (h_1, b_1).  With it,
\\ level L has the first triangle free.  V.24 "reduces to V.21": the same squares.
{
  my(E = [A*B*C + A - u^2, A*B*C + B - v^2, A*B*C + C - w^2], vars = [A, B, C, u, v, w]);
  \\ the first triangle (1 + t^2, 2t, t^2 - 1); Diophantus' squares 9/16 x^2, 225/64 x^2, 81/1600 x^2 are q_i^2 x^2 with
  \\ q = 3/4, 15/8, 9/40: the legs of (5, 4, 3), of the triangle from (h_1, b_1) and of the triangle from (h_1, p_1)
  my(h1 = 1 + t^2, p1 = 2*t, b1 = t^2 - 1, qs = [b1/p1, 2*h1*b1/p1^2, b1^2/(2*h1*p1)], hs = [h1/p1, (h1^2 + b1^2)/p1^2, (h1^2 + p1^2)/(2*h1*p1)]);
  my(x0 = p1^2/b1^2);   \\ q_1 q_2 q_3 = (b_1/p_1)^4, and x^2 = 1/(q_1 q_2 q_3)
  if (vecprod(qs) != (b1/p1)^4, error("V.21: the product"));
  report("V.21 (and V.24)", E, vars, concat(vector(3, i, qs[i]^2*x0^2), vector(3, i, hs[i]*x0)), [t], 3, 0, [2], [16/9, 100/9, 4/25]);
}
\\ V.22, V.23 (and V.25, V.26): the triangles (13/2, 60/13, .) and (5/2, 12/5, .), whose h p are the areas 30, 6 of (5, 12, 13)
\\ and (3, 4, 5) (two triangles with areas in the ratio 5, as the third (3, 4, 5) with h p = 20 requires), and (5, 4, 3).
\\ V.22: S_i = (p_i/h_i)^2 x^2 with x^2 = prod h_i/p_i (product minus each a square); V.23: S_i = (h_i/p_i)^2 x^2 with
\\ x^2 = prod p_i/h_i (each minus the product).  Diophantus' values only (the auxiliary step is not given in general form).
{
  my(hp = [13/2, 60/13; 5/2, 12/5; 5, 4], X22 = prod(i = 1, 3, hp[i, 1]/hp[i, 2]), X23 = 1/X22, r22, r23);
  if (!issquare(X22, &r22) || !issquare(X23, &r23), error("V.22/23: x^2"));
  my(S22 = vector(3, i, (hp[i, 2]/hp[i, 1])^2*X22), S23 = vector(3, i, (hp[i, 1]/hp[i, 2])^2*X23));
  my(ok22 = vecprod(S22) == X22 && #select(i -> issquare(X22 - S22[i]), [1, 2, 3]) == 3 && #select(i -> issquare(S22[i]), [1, 2, 3]) == 3);
  my(ok23 = vecprod(S23) == X23 && #select(i -> issquare(S23[i] - X23), [1, 2, 3]) == 3 && #select(i -> issquare(S23[i]), [1, 2, 3]) == 3);
  printf("V.22: x = %s, the squares %s: product minus each a square: %s\n", r22, Str(S22), if (ok22, "yes", "NO"));
  printf("V.23: x = %s, the squares %s: each minus the product a square: %s\n", r23, Str(S23), if (ok23, "yes", "NO"));
}

\\ ---------------------------------------------------------------- Kummer threefolds: Lemma II to V.7, V.7, V.8
\\ Lemma I to V.7: two numbers with a^2 + ab + b^2 a square: (x, 1) and x^2 + x + 1 = (x - 2)^2, x = 3/5: (3, 5), c = 7.
\\ Lemma II: the triangles formed from (c, a), (c, b), (c, a + b) have equal areas abc(a + b): (40, 42, 58), (24, 70, 74),
\\ (15, 112, 113), area 840.  Level L: the square (x - rho)^2 free.  The triangle from (m, n) is n^2 (t^2 + 1, t^2 - 1, 2t)
\\ with t = m/n, area n^4 t (t^2 - 1); the inventory's model: g(t) = t(t^2 - 1), k_2^2 g(t_2) = g(t_1) = k_3^2 g(t_3).
LemII() =
{
  my(a0 = (rho^2 - 1)/(1 + 2*rho), b0 = 1, c0 = rho - a0);   \\ a^2 + a + 1 = (a - rho)^2, c = rho - a
  [a0, b0, c0];
}
{
  my(g = (tt) -> tt*(tt^2 - 1), abc = LemII(), a0 = abc[1], b0 = abc[2], c0 = abc[3]);
  if (a0^2 + a0*b0 + b0^2 != c0^2, error("Lemma I"));
  \\ triangles from (c, a), (c, b), (a + b, c): t = c/a, c/b, (a + b)/c and n = a, b, c
  my(ts = [c0/a0, c0/b0, (a0 + b0)/c0], ns = [a0, b0, c0], ar = vector(3, i, ns[i]^4*g(ts[i])));
  printf("Lemma II to V.7: the three areas are equal: %s\n", if (ar[1] == ar[2] && ar[2] == ar[3], "yes", "NO"));
  my(E = [k^2*g(t) - g(s), m^2*g(n) - g(s)], vars = [s, t, n, k, m]);   \\ s = t_1, t = t_2, n = t_3, k = k_2/k_1, m = k_3/k_1
  report("Lemma II to V.7", E, vars, [ts[1], ts[2], ts[3], (ns[2]/ns[1])^2, (ns[3]/ns[1])^2], [rho], 3, 0, [2], [7/3, 7/5, 8/7]);
  \\ V.7: the numbers are the hypotenuses h_i x, their sum 4 A x^2 (h^2 +- 4A = (p +- b)^2)
  my(H = vector(3, i, ns[i]^2*(ts[i]^2 + 1)), Pp = vector(3, i, ns[i]^2*(ts[i]^2 - 1)), Bb = vector(3, i, 2*ns[i]^2*ts[i]), A0 = ar[1]);
  my(x0 = vecsum(H)/(4*A0), S = vecsum(H)*x0);
  my(E7 = concat(vector(3, i, [X1, X2, X3][i]^2 + (X1 + X2 + X3) - [R1, R2, R3][i]^2), vector(3, i, [X1, X2, X3][i]^2 - (X1 + X2 + X3) - [S1, S2, S3][i]^2)));
  my(vars7 = [X1, X2, X3, R1, R2, R3, S1, S2, S3]);
  my(phi7 = concat([H*x0, vector(3, i, (Pp[i] + Bb[i])*x0), vector(3, i, (Pp[i] - Bb[i])*x0)]));
  report("V.7", E7, vars7, phi7, [rho], 3, 0, [2], [203/48, 259/48, 791/96]);
  \\ V.8: three numbers whose pairwise products are the squares h_i^2 (the Lemma: N_1 = h_1 h_2/h_3 etc.), times x; sum 4 A x^2
  my(N = [H[1]*H[2]/H[3], H[1]*H[3]/H[2], H[2]*H[3]/H[1]], x8 = vecsum(N)/(4*A0));
  my(prods = [N[1]*N[2], N[1]*N[3], N[2]*N[3]], hsq = [H[1]^2, H[2]^2, H[3]^2]);
  my(E8 = List(), vars8 = [X1, X2, X3, R1, R2, R3, S1, S2, S3], Xs = [X1, X2, X3], pairs = [[1, 2], [1, 3], [2, 3]]);
  for (j = 1, 3, listput(E8, Xs[pairs[j][1]]*Xs[pairs[j][2]] + (X1 + X2 + X3) - vars8[3 + j]^2));
  for (j = 1, 3, listput(E8, Xs[pairs[j][1]]*Xs[pairs[j][2]] - (X1 + X2 + X3) - vars8[6 + j]^2));
  \\ the product of a pair is some h_i^2 x^2, and h_i^2 +- 4A = (p_i +- b_i)^2
  my(idx = vector(3, j, my(r = 0); for (i = 1, 3, if (prods[j] == hsq[i], r = i)); r));
  if (vecmin(idx) == 0, error("V.8: products"));
  my(phi8 = concat([N*x8, vector(3, j, (Pp[idx[j]] + Bb[idx[j]])*x8), vector(3, j, (Pp[idx[j]] - Bb[idx[j]])*x8)]));
  report("V.8", Vec(E8), vars8, phi8, [rho], 3, 0, 0, 0);
  printf("V.8: Diophantus' rho = 2 gives %s\n", Str(substvec(phi8[1..3], [rho], [2])));
}

\\ ---------------------------------------------------------------- general type: V.5, V.6
\\ V.5: three squares X, Y, Z with XY + X + Y, XY + Z (and cyclically) squares.  "We have it in the Porisms": y^2, (y + 1)^2
\\ and 2(y^2 + (y + 1)^2) + 2 satisfy all six conditions; it remains that the third, 4(y^2 + y + 1), is a square:
\\ y^2 + y + 1 = (y - rho)^2.  Diophantus: y = x + 1 and x^2 + 3x + 3 = (x - 3)^2, x = 2/3 (rho = 4).
\\ V.6: each minus 2 a square, XY - X - Y and XY - Z squares: the Porism's numbers plus 2; the remaining condition is the same.
{
  my(y0 = (rho^2 - 1)/(2*rho + 1), Xn = [y0^2, (y0 + 1)^2, 2*(y0^2 + (y0 + 1)^2) + 2]);
  foreach([[5, 1], [6, -1]], c, my(sh = if (c[1] == 5, 0, 2), Nn = Xn + [sh, sh, sh], ok = 1, roots = List());
    my(pairs = [[1, 2, 3], [1, 3, 2], [2, 3, 1]], sg = c[2]);
    \\ V.5: N_i N_j + N_i + N_j and N_i N_j + N_k; V.6: N_i N_j - N_i - N_j and N_i N_j - N_k; and N_i - sh squares
    for (i = 1, 3, my(r); if (!issquare(Nn[i] - sh, &r), ok = 0));
    foreach(pairs, q, my(i = q[1], j = q[2], kk = q[3], r1, r2);
      if (!issquare(Nn[i]*Nn[j] + sg*(Nn[i] + Nn[j]), &r1) || !issquare(Nn[i]*Nn[j] + sg*Nn[kk], &r2), ok = 0));
    printf("V.%d: the Porism's numbers%s satisfy all conditions identically in rho: %s; Diophantus' value gives %s\n", c[1],
      if (sh, " plus 2", ""), if (ok, "yes", "NO"), Str(substvec(Nn, [rho], [if (c[1] == 5, 4, 2)]))));
  \\ the image is a curve: one parameter
  printf("V.5, V.6: one parameter rho, so a rational curve; the derivative of the first number in rho is nonzero: %s\n", if (deriv(Xn[1], rho) != 0, "yes", "NO"));
}

\\ test of fibredeg on II.20 (birational, so degree 1)
{
  my(x0 = (mu^2 - la^4) / (4*la^3 - 4*la*mu + 1));
  print("fibredeg test on II.20: degree ", fibredeg([x0, 2*la*x0 + la^2, x0 + la, 2*la*x0 + mu], [la, mu]));
}
quit;
