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
VARS0 = [A, B, C, u, v, w, x, la, mu, nu];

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
\\ Reading (a): la = 1 kept, the square (mu x)^2 with mu free: lines through the point x = 0 of one conic.
\\ Reading (b): la free, and the square (2 la x + nu)^2 cancels the x^2 term, as in II.20.
{
  my(E = [A^2 - B - u^2, B^2 - A - v^2], vars = [A, B, u, v]);
  my(xa = (nu^2 - la^4 + la) / (4*la^3 - 1 - 4*la*nu));
  my(phia = [xa + la, 2*la*xa + la^2, xa, 2*la*xa + nu]);
  report("II.21 (b)", E, vars, phia, [la, nu], 2, [A - u, v - 2*(A - u)*u], 0, 0);
  my(xb = 3 / (mu^2 - 4));
  my(phib = [xb + 1, 2*xb + 1, xb, mu*xb]);
  report("II.21 (a)", E, vars, phib, [mu], 2, 0, [3], [8/5, 11/5]);
  \\ the image of (a) is the conic A - u = 1 of the conic bundle A - u = la
  print("II.21 (a): the image lies on the conic A - u = 1: ", if (substvec(A - u, vars, phib) == 1, "yes", "NO"));
}
quit;
