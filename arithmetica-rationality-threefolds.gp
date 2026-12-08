\\ Companion to arithmetica-rationality-threefolds.typ: rationality over Q of the threefolds III.10, III.11, III.15,
\\ III.16 and IV.7.  Run from the repository root:
\\     gp -q -s 1G arithmetica-rationality-threefolds.gp < /dev/null > results/arithmetica-rationality-threefolds-gp.txt
\\ The tools for residues of quaternion algebras over Q(t) are those of arithmetica-rationality.gp.

\\ ---------------------------------------------------------------- tools
\\ the valuation at P (a polynomial in t) or at oo
val(f, P) = if (P == "oo", poldegree(denominator(f), t) - poldegree(numerator(f), t), valuation(f, P));
\\ the tame symbol (-1)^(v(al) v(be)) al^v(be) / be^v(al), reduced at P (at oo: substitute t = 1/s and set s = 0)
resid(al, be, P) =
{
  my(a = val(al, P), b = val(be, P), r = (-1)^(a*b) * al^b / be^a);
  if (P == "oo", subst(subst(r, t, 1/s), s, 0), Mod(numerator(r), P) / Mod(denominator(r), P));
}
\\ is x a square in the residue field at P (Q at oo and at places of degree 1, Q[t]/P otherwise)?
issq(x, P) =
{
  if (P == "oo" || poldegree(P, t) == 1, my(q = lift(x)); if (type(q) == "t_POL", q = polcoef(q, 0)); return(issquare(q)));
  \\ make P monic and integral: Q(t) = d^deg P(t/d), and x(t) -> x(t/d)
  my(d = denominator(content(P)), Q = d^poldegree(P, t)*subst(P, t, t/d), r = subst(lift(x), t, t/d));
  #nfroots(nfinit(Q/pollead(Q)), 'x^2 - r) > 0;
}
\\ the places where al or be has a zero or a pole, and oo
places(al, be) =
{
  my(L = List());
  foreach([numerator(al), denominator(al), numerator(be), denominator(be)], f,
    foreach(factor(f)[, 1]~, P, if (poldegree(P, t) > 0, my(Q = P/pollead(P)); if (!setsearch(Set(L), Q), listput(L, Q)))));
  concat(Vec(L), ["oo"]);
}
\\ the residues of the conic a1 X^2 + a2 Y^2 + a3 Z^2 = 0 and delta
survey(name, a1, a2, a3) =
{
  my(al = -a2/a1, be = -a3/a1, del = 0, out = List());
  foreach(places(al, be), P, my(r = resid(al, be, P), sq = issq(r, P), d = if (P == "oo", 1, poldegree(P, t)));
    listput(out, Str("  at ", if (P == "oo", "t = oo", Str(P, " = 0")), ": residue ", lift(r), if (sq, ", a square", ", NOT a square")));
    if (!sq, del += d));
  printf("%s: delta = %d\n", name, del); foreach(out, l, print(l));
  del;
}
\\ the residues of the pull-back of the conic along t = g(w), as a conic over Q(w)
pullback(name, a1, a2, a3, g) =
{
  my(b = apply(f -> subst(f, t, g), [a1, a2, a3]), b2 = apply(f -> subst(f, w, t), b));
  survey(Str(name, ", pulled back along t = ", g), b2[1], b2[2], b2[3]);
}


\\ the Brauer class (al2, be2), pulled back from Q(t) to a conic bundle with generic conic (al, be), is unramified iff at
\\ every place its residue is trivial or equal to the residue of (al, be); returns [unramified?, places checked]
unramified(al2, be2, al, be) =
{
  my(pl = setunion(Set(places(al2, be2)), Set(places(al, be))), ok = 1);
  foreach(pl, P, my(r2 = resid(al2, be2, P), r = resid(al, be, P)); if (!issq(r2, P) && !issq(r2/r, P), ok = 0));
  [ok, #pl];
}
\\ is the class (al, be) constant, i.e. are all its residues trivial?
isconstant(al, be) = my(ok = 1); foreach(places(al, be), P, if (!issq(resid(al, be, P), P), ok = 0)); ok;

\\ ---------------------------------------------------------------- III.10, III.11, III.15, III.16
\\ X: xy + a = u^2, yz + a = v^2, zx + a = w^2 (III.10; III.11 is a -> -a; III.15 and III.16 are a = -1 after x -> x +- 1).
\\ (a) pi: X -> S = {xy + a = u^2} forgets the third number; over a point of S the fibre is the conic
\\     x v^2 - y w^2 = a(x - y) (eliminate z = (v^2 - a)/y).
\\ (b) S is rational: (x, u) are coordinates, y = (u^2 - a)/x.
\\ (c) The regular triples R: Q(x, y, z) = x^2 + y^2 + z^2 - 2xy - 2yz - 2zx = 4a, with the roots u = (z - x - y)/2,
\\     v = (x - y - z)/2, w = (y - z - x)/2, lie on X, and pi maps R isomorphically onto S (inverse z = x + y + 2u).
\\ (d) The lines of slope la through the point of R in each fibre conic parametrize X.
print("=== III.10, III.11, III.15, III.16");
{
  my(Qf = x^2 + y^2 + z^2 - 2*x*y - 2*y*z - 2*z*x, G = [1, -1, -1; -1, 1, -1; -1, -1, 1]);
  printf("(c) Q = (z - x - y)^2 - 4xy = (x - y - z)^2 - 4yz = (y - z - x)^2 - 4zx: %s;  Gram matrix of Q: %s, determinant %d\n",
    if ([(z - x - y)^2 - 4*x*y, (x - y - z)^2 - 4*y*z, (y - z - x)^2 - 4*z*x] == [Qf, Qf, Qf], "yes", "NO"),
    if ([x, y, z]*G*[x, y, z]~ == Qf, "verified", "WRONG"), matdet(G));
  printf("    xy + a - ((z - x - y)/2)^2, yz + a - ((x - y - z)/2)^2, zx + a - ((y - z - x)/2)^2 all equal (4a - Q)/4, so R lies on X: %s\n",
    if ([x*y + a - ((z - x - y)/2)^2, y*z + a - ((x - y - z)/2)^2, z*x + a - ((y - z - x)/2)^2] == vector(3, i, (4*a - Qf)/4), "yes", "NO"));
  my(z1 = x + y + 2*u);
  printf("    inverse of pi on R: Q(x, y, x + y + 2u) - 4a = 4(u^2 - xy - a): %s;  there the roots are u, -(u + y), -(u + x): %s\n",
    if (subst(Qf, z, z1) - 4*a == 4*(u^2 - x*y - a), "yes", "NO"),
    if (subst([(z - x - y)/2, (x - y - z)/2, (y - z - x)/2], z, z1) == [u, -(u + y), -(u + x)], "yes", "NO"));
  \\ the conic over (x, y, u) in S, its point on R, and the lines through it
  my(y0 = (u^2 - a)/x, v0 = -(u + y0), w0 = -(u + x));
  printf("(a) the point of R lies on the fibre conic x v^2 - y w^2 = a(x - y): %s\n", if (x*v0^2 - y0*w0^2 - a*(x - y0) == 0, "yes", "NO"));
  my(q = x*(v0 + s)^2 - y0*(w0 + la*s)^2 - a*(x - y0), s0 = -polcoef(q, 1, s)/polcoef(q, 2, s));
  my(V0 = v0 + s0, W0 = w0 + la*s0, z0 = (V0^2 - a)/y0, phi = [x, y0, z0, u, V0, W0]);
  my(E = [x*y0 + a - u^2, y0*z0 + a - V0^2, z0*x + a - W0^2]);
  my(J = matrix(6, 3, i, j, deriv(phi[i], [x, u, la][j])));
  printf("(d) III.10 (a symbolic): the map (x, u, la) lands on X: %s; Jacobian rank %d; inverse (x, u, (w + u + x)/(v + u + y)): %s\n",
    if (E == [0, 0, 0], "yes", "NO"), matrank(J), if ((W0 - w0)/(V0 - v0) == la, "verified (birational)", "FAILS"));
  \\ III.15: (x + 1)(y + 1) - 1 = u^2 etc. is the case a = -1 in the variables x + 1, y + 1, z + 1; III.16 likewise with x - 1
  foreach([1, -1], e, my(ph = [phi[1] - e, phi[2] - e, phi[3] - e], am = substvec(ph, [a], [-1]));
    my(F = [(am[1] + e)*(am[2] + e) - 1, (am[2] + e)*(am[3] + e) - 1, (am[3] + e)*(am[1] + e) - 1]);
    printf("%s: the translated map gives (A + %d)(B + %d) - 1 = %s etc.: %s\n", if (e == 1, "III.15", "III.16"), e, e,
      Str(substvec(phi[4]^2, [a], [-1])), if (F == substvec([phi[4]^2, phi[5]^2, phi[6]^2], [a], [-1]), "yes", "NO")));
}
\\ Lemma 1 (proved by hand): over Q(x, y) the conic x v^2 - y w^2 = a(x - y), i.e. (a x (x - y), -a y (x - y)), has the
\\ class (a, xy).  A sampled check: equal Hilbert symbols at every place where they can differ (oo, 2, and the primes
\\ dividing the data), for random rational a, x, y.
{
  setrand(1); my(ok = 1, n = 0);
  for (i = 1, 400, my(aa = random(41) - 20, xx = (random(61) - 30)/(random(9) + 1), yy = (random(61) - 30)/(random(9) + 1));
    if (aa == 0 || xx == 0 || yy == 0 || xx == yy, next);
    my(N = 2*aa*numerator(xx)*denominator(xx)*numerator(yy)*denominator(yy)*numerator(xx - yy)*denominator(xx - yy));
    my(pl = concat([0], factor(abs(N))[, 1]~));
    n++; foreach(pl, pp, if (hilbert(aa*xx*(xx - yy), -aa*yy*(xx - yy), pp) != hilbert(aa, xx*yy, pp), ok = 0)));
  printf("Lemma 1, sampled: (a x (x - y), -a y (x - y)) and (a, xy) have the same Hilbert symbols in %d samples: %s\n", n, if (ok, "yes", "NO"));
}

\\ ---------------------------------------------------------------- IV.7
\\ x^3 + m^2 = d^2, y^2 + m^2 = c^3.  m = (t^2 + 1) s^3, c = (t^2 + 1) s^2, y = t m solves the second equation (inverse
\\ t = y/m, s = m/c); then x = s^2 X, d = s^3 D turn the first into D^2 = X^3 + (t^2 + 1)^2.  So IV.7 is birational to
\\ Sigma x A^1_s, with Sigma the surface D^2 = X^3 + (t^2 + 1)^2.
print("=== IV.7");
{
  my(m0 = (t^2 + 1)*s^3, c0 = (t^2 + 1)*s^2, y0 = t*m0, x0 = s^2*X, d0 = s^3*D);
  printf("y^2 + m^2 = c^3 identically: %s;  x^3 + m^2 - d^2 = s^6 (X^3 + (t^2+1)^2 - D^2): %s;  inverse: %s\n",
    if (y0^2 + m0^2 - c0^3 == 0, "yes", "NO"), if (x0^3 + m0^2 - d0^2 == s^6*(X^3 + (t^2 + 1)^2 - D^2), "yes", "NO"),
    if ([y0/m0, m0/c0, x0/(m0/c0)^2, d0/(m0/c0)^3] == [t, s, X, D], "verified", "FAILS"));
}
\\ Sigma is a rational elliptic surface over the t-line: D^2 = X^3 + b with b = (t^2 + 1)^2, discriminant -432 b^2; at
\\ t^2 + 1 = 0 and at t = oo (weights 6, 12) the valuations of b and of the discriminant are 2 and 4: type IV
{
  my(b = (t^2 + 1)^2, Dl = -432*b^2);
  printf("Sigma: v(b), v(disc) at t^2 + 1: %d, %d;  at oo: %d, %d  (type IV: 2, 4; Euler numbers 4 + 4 + 4 = 12)\n",
    valuation(b, t^2 + 1), valuation(Dl, t^2 + 1), 6 - poldegree(b, t), 12 - poldegree(Dl, t));
  my(E = ellinit([0, 0, 0, 0, b]));
  printf("  the section (0, t^2 + 1) has order %d\n", my(P = [0, t^2 + 1], n = 1, Q = P); while (Q != [0] && n < 10, Q = elladd(E, Q, P); n++); n);
}
\\ Sigma: the lines D = (T^2 + 1) + mu X through the 3-torsion section (X, D) = (0, T^2 + 1) of D^2 = X^3 + (T^2 + 1)^2 (in the
\\ variable T) meet each fibre in a conic: X^2 - mu^2 X - 2 mu (T^2 + 1) = 0.  So Sigma is a conic bundle over the
\\ mu-line; completing the square, (X - mu^2/2)^2 - 2 mu T^2 - mu (mu^3 + 8)/4 = 0.  Below mu is called t (the base
\\ variable of the tools).
{
  my(r = ((T^2 + 1 + mu*X)^2 - X^3 - (T^2 + 1)^2)/X);
  printf("Sigma along D = T^2 + 1 + mu X: (D^2 - X^3 - (T^2+1)^2)/X = -(X^2 - mu^2 X - 2 mu (T^2 + 1)): %s\n",
    if (r == -(X^2 - mu^2*X - 2*mu*(T^2 + 1)), "yes", "NO"));
  printf("  and = -((X - mu^2/2)^2 - 2 mu T^2 - mu(mu^3 + 8)/4): %s\n", if (r == -((X - mu^2/2)^2 - 2*mu*T^2 - mu*(mu^3 + 8)/4), "yes", "NO"));
  my(a1 = 1, a2 = -2*t, a3 = -t*(t^3 + 8)/4, al = -a2/a1, be = -a3/a1);
  survey("Sigma, fibred over mu (= t here)", a1, a2, a3);
  \\ the Brauer class (-1, mu (mu + 2))
  my(g = t*(t + 2), un = unramified(-1, g, al, be));
  printf("the class (-1, mu(mu + 2)) is unramified on Sigma: %s (checked at %d places)\n", if (un[1], "yes", "NO"), un[2]);
  foreach(places(-1, g), P, printf("  its residue at %s: %s\n", if (P == "oo", "oo", P), lift(resid(-1, g, P))));
  printf("it is not constant: %s;  it does not differ from the class of the conic by a constant: %s\n",
    if (!isconstant(-1, g), "yes", "NO"), if (!isconstant(-1, g*t*(t^3 + 8)), "yes", "NO"));
  \\ the class of the conic itself is (-1, mu(mu^3 + 8)) up to a constant: both have the same residues
  my(same = 1); foreach(setunion(Set(places(al, be)), Set(places(-1, t*(t^3 + 8)))), P,
    if (!issq(resid(al, be, P)/resid(-1, t*(t^3 + 8), P), P), same = 0));
  printf("the conic's class and (-1, mu(mu^3 + 8)) have the same residues: %s\n", if (same, "yes", "NO"));
}
quit;
