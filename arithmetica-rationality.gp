\\ Companion to arithmetica-rationality.typ: rationality over Q of the surfaces IV.32, VI.3-5 and VI.12-15.
\\ Run from the repository root:
\\     gp -q -s 1G arithmetica-rationality.gp < /dev/null > results/arithmetica-rationality-gp.txt
\\
\\ Each surface is fibred in conics over a line with coordinate t.  The generic fibre is a conic
\\ a1 X^2 + a2 Y^2 + a3 Z^2 = 0 over Q(t), i.e. the quaternion algebra (-a2/a1, -a3/a1).  At each place of Q(t) (an
\\ irreducible polynomial P, or oo) its residue (tame symbol) is a class in kappa(P)^*/squares; the degenerate fibres of a
\\ standard model lie exactly over the places with a non-square residue, and delta = sum of their degrees.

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

\\ ---------------------------------------------------------------- IV.32
\\ Three parts x + y + z = n with xy - z = u^2, xy + z = v^2.  Fibre over the second part y = t: z = n - x - t gives
\\ x(t + 1) = u^2 + n - t and x(t - 1) = v^2 - n + t; eliminating x: (t - 1) u^2 - (t + 1) v^2 + 2t(n - t) = 0.
print("=== IV.32");
{
  my(xs = (u^2 + n - t)/(t + 1), E = [xs + t + (n - xs - t) - n, xs*t - (n - xs - t) - u^2, xs*t + (n - xs - t) - v^2]);
  printf("the conic (t-1)u^2 - (t+1)v^2 + 2t(n-t) = 0 is the fibre: %s\n",
    if (E[1] == 0 && E[2] == 0 && numerator(E[3]*(t + 1)) == (t - 1)*u^2 - (t + 1)*v^2 + 2*t*(n - t), "yes", "NO"));
  \\ symbolic n: the residues at t = 0, 1, -1, n (places of degree 1: evaluate at the point), and at oo
  my(al = (t + 1)/(t - 1), be = -2*t*(n - t)/(t - 1));
  foreach([0, 1, -1, n], c, my(a = valuation(al, t - c), b = valuation(be, t - c), r = (-1)^(a*b)*al^b/be^a);
    printf("  residue at t = %s: %s\n", c, Str(subst(r, t, c))));
  printf("  residue at t = oo: %s\n", Str(resid(al, be, "oo")));
  foreach([6, 2, 5/4, -2], n0, survey(Str("IV.32, n = ", n0), t - 1, -(t + 1), 2*t*(n0 - t)));
  \\ Diophantus' base change: the second part (t^2 + 1)/(t^2 - 1)
  pullback("IV.32, n = 6", t - 1, -(t + 1), 2*t*(6 - t), (w^2 + 1)/(w^2 - 1));
}

\\ ---------------------------------------------------------------- VI.3, VI.4, VI.5
\\ The triangle k(t^2 - 1, 2t, t^2 + 1) has area k^2 t (t^2 - 1).  VI.3: area + a = u^2; VI.4: area - a = u^2; VI.5:
\\ a - area = u^2.  In (u : k : w): u^2 - t(t^2 - 1) k^2 - a w^2 = 0, and the same with -a, and with the area negated.
print("=== VI.3, VI.4, VI.5");
{
  survey("VI.3, a = 5", 1, -t*(t^2 - 1), -5);
  survey("VI.4, a = 6", 1, -t*(t^2 - 1), 6);
  survey("VI.5, a = 10", 1, t*(t^2 - 1), -10);
  survey("VI.3, a = 4 (a square)", 1, -t*(t^2 - 1), -4);
  \\ Diophantus' triangle from m, 1/m has the shape t = m^2: a double cover that leaves residues at t = +-1
  pullback("VI.3, a = 5", 1, -t*(t^2 - 1), -5, w^2);
}

\\ ---------------------------------------------------------------- VI.12-15
\\ The triangle k(2t, t^2 - 1, t^2 + 1) with legs p = 2kt, b = k(t^2 - 1), hypotenuse h, area A = k^2 t(t^2 - 1).
\\ Two conditions A + e1 L1 = u^2, A + e2 L2 = v^2, with L = P k for the linear forms; put k = 1/s, U = u s, V = v s:
\\ U^2 = t(t^2-1) + e1 P1 s, V^2 = t(t^2-1) + e2 P2 s, and eliminating s gives the conic
\\ e2 P2 U^2 - e1 P1 V^2 = t(t^2 - 1)(e2 P2 - e1 P1).
conicVI(e1, P1, e2, P2) =
{
  my(Ar = t*(t^2 - 1), s0 = (U^2 - Ar)/(e1*P1), lhs = V^2 - Ar - e2*P2*s0);
  my(F = e2*P2*U^2 - e1*P1*V^2 - Ar*(e2*P2 - e1*P1));
  if (numerator(lhs*e1*P1) != -F && numerator(lhs*e1*P1) != F, error("conicVI"));
  [e2*P2, -e1*P1, -Ar*(e2*P2 - e1*P1)];
}
print("=== VI.12-15");
{
  my(P = 2*t, B = t^2 - 1, H = t^2 + 1);
  my(c14 = conicVI(-1, H, -1, P), c15 = conicVI(1, H, 1, P), c12 = conicVI(1, P, 1, B), c13 = conicVI(-1, P, -1, B));
  printf("VI.14 and VI.15 give proportional conics: %s;  VI.12 and VI.13 too: %s\n",
    if (c14 == -c15 || c14 == c15, "yes", "NO"), if (c12 == -c13 || c12 == c13, "yes", "NO"));
  survey("VI.14, VI.15", c14[1], c14[2], c14[3]);
  survey("VI.12, VI.13", c12[1], c12[2], c12[3]);
  \\ Diophantus' "similar plane numbers": the shape t = ka^2
  pullback("VI.14", c14[1], c14[2], c14[3], w^2);
  \\ VI.14: the pencil of conics through the four points (+-sqrt 2 : +-i : 1), s (x^2 - 2z^2) + (y^2 + z^2) = 0, at
  \\ s = (t + 1)/(2t), times 2t: (t + 1) x^2 + 2t y^2 - 2 z^2 = 0
  my(D = [t + 1, 2*t, -2]);
  survey("the pencil of conics through (+-sqrt 2 : +-i : 1), at s = (t+1)/(2t)", D[1], D[2], D[3]);
  \\ same residues at every place: compare them place by place (their quotient must be a square in the residue field)
  my(a1 = -c14[2]/c14[1], b1 = -c14[3]/c14[1], a2 = -D[2]/D[1], b2 = -D[3]/D[1], pl = setunion(Set(places(a1, b1)), Set(places(a2, b2))), same = 1);
  foreach(pl, P, if (!issq(resid(a1, b1, P)/resid(a2, b2, P), P), same = 0));
  printf("  VI.14 and the pencil have the same residue at every place (%d places): %s\n", #pl, if (same, "yes", "NO"));
  \\ then the two algebras differ by a constant algebra (Faddeev's sequence), which is its own value at any fibre where
  \\ both are unramified; compare the local invariants there
  \\ the constant: compare the local invariants (Hilbert symbols) of the two algebras in one unramified fibre, t = 2
  my(t0 = 2, A = subst([-c14[2]/c14[1], -c14[3]/c14[1]], t, t0), Bq = subst([-D[2]/D[1], -D[3]/D[1]], t, t0));
  my(ps = setunion(Set(factor(2*numerator(A[1]*A[2])*denominator(A[1]*A[2]))[, 1]), Set(factor(2*numerator(Bq[1]*Bq[2])*denominator(Bq[1]*Bq[2]))[, 1])));
  my(okc = 1); foreach(concat([0], Vec(ps)), pp, if (pp != -1 && hilbert(A[1], A[2], pp) != hilbert(Bq[1], Bq[2], pp), okc = 0));
  printf("  at t = 2 the two algebras have the same Hilbert symbols at oo and at %s: %s\n", Str(ps), if (okc, "yes", "NO"));
  printf("  (the symbols of VI.14 there: %s)\n", Str(apply(pp -> [pp, hilbert(A[1], A[2], pp)], select(pp -> pp != -1, concat([0], Vec(ps))))));
}
quit;
