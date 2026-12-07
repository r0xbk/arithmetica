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
VARS0 = [A, B, C, u, v, w, x, la, mu, nu, s, t, k, m, n, ka];

\\ E(phi) = 0?
onX(E, vars, phi) = substvec(E, vars, phi) == vector(#E);
\\ rank of the Jacobian matrix of phi with respect to the parameters
phirank(phi, pars) = matrank(matrix(#phi, #pars, i, j, deriv(phi[i], pars[j])));
\\ psi(phi) = the parameters?
inverseok(psi, vars, phi, pars) = substvec(psi, vars, phi) == pars;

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
quit;
