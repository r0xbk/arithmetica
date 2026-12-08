\\ Companion to arithmetica-stable-rationality.typ: the Brauer group of a conic bundle over the line, for the
\\ Beauville-Colliot-Thelene-Sansuc-Swinnerton-Dyer surface y^2 + 3z^2 = x^3 - 2 and for Diophantus' surfaces with
\\ delta = 4.  Run from the repository root:
\\     gp -q -s 1G arithmetica-stable-rationality.gp < /dev/null > results/arithmetica-stable-rationality-gp.txt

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
\\ does (al2, be2) differ from (al, be) by a non-constant class, i.e. is there a place where the residues differ?
differ(al2, be2, al, be) =
{
  my(pl = setunion(Set(places(al2, be2)), Set(places(al, be))), d = 0);
  foreach(pl, P, if (!issq(resid(al2, be2, P)/resid(al, be, P), P), d = 1)); d;
}
\\ the constant value of a residue at a place of degree 1 (a rational number)
constpart(r) = my(q = lift(r)); if (type(q) == "t_POL", q = polcoef(q, 0)); q;
\\ is the rational number r a square in Q(sqrt d)?  (d = 1: in Q)
sqk(r, d) = issquare(r) || issquare(r*d);
\\ Br(X)/Br(k) for the conic bundle a1 X^2 + a2 Y^2 + a3 Z^2 = 0 over k = Q(sqrt d) (d = 1: k = Q), by the Proposition of
\\ the note: the subsets of the ramified places whose residues have norm product a square in k, modulo the set of all
\\ ramified places.  Over Q(sqrt d), d != 1, only places of degree 1 (with rational residues) are handled.
brorder(name, a1, a2, a3, d) =
{
  my(al = -a2/a1, be = -a3/a1, D = List(), N = List());
  foreach(places(al, be), P, my(r = resid(al, be, P), deg = if (P == "oo", 1, poldegree(P, t)));
    if (deg == 1, my(q = constpart(r)); if (!sqk(q, d), listput(D, P); listput(N, q)),
      if (!issq(r, P), if (d != 1, error("ramified place of degree > 1 over Q(sqrt d)")); listput(D, P); listput(N, norm(r)))));
  my(m = #D, sols = List());
  forvec(e = vector(m, i, [0, 1]), my(pr = prod(i = 1, m, N[i]^e[i])); if (sqk(pr, d), listput(sols, e)));
  my(all = setsearch(Set(sols), vector(m, i, 1)) > 0);
  printf("%s, over %s: ramified places %s, norms of the residues %s;\n", name, if (d == 1, "Q", Str("Q(sqrt ", d, ")")),
    Str(apply(P -> if (P == "oo", "oo", P), Vec(D))), Str(Vec(N)));
  printf("  reciprocity (all ramified places together): %s;  Br(X)/Br(k) has order %d", if (all, "holds", "FAILS"), #sols/2);
  my(nt = select(e -> e != vector(m, i, 0) && e != vector(m, i, 1), Vec(sols)));
  if (#nt, printf(";  non-trivial classes: residues at %s", Str(apply(e -> vecextract(Vec(D), select(i -> e[i], vector(m, i, i))), nt))));
  printf("\n");
  #sols/2;
}
\\ check that (al2, be2) is unramified on the conic bundle (al, be), not constant, and not constant plus the conic's class
brclass(name, al2, be2, al, be) =
{
  my(u = unramified(al2, be2, al, be));
  printf("  %s: unramified: %s (%d places);  not constant: %s;  not constant + class of the conic: %s\n", name,
    if (u[1], "yes", "NO"), u[2], if (!isconstant(al2, be2), "yes", "NO"), if (differ(al2, be2, al, be), "yes", "NO"));
}

\\ ---------------------------------------------------------------- the example: y^2 + 3z^2 = x^3 - 2
\\ P(x) = x^3 - 2 has Galois group S3 and discriminant -108 = -3 * 6^2; the conic over Q(x) is (-3, x^3 - 2).
print("=== the BCTSSD surface y^2 + 3z^2 = x^3 - 2 (x is called t)");
{
  printf("disc(x^3 - 2) = %d = -3 * 6^2: %s;  Galois group of order %d;  rational point (3, 5, 0): %s\n",
    poldisc(t^3 - 2), if (poldisc(t^3 - 2) == -3*36, "yes", "NO"), polgalois(x^3 - 2)[1], if (5^2 + 3*0^2 == 3^3 - 2, "yes", "NO"));
  survey("y^2 + 3z^2 = x^3 - 2", 1, 3, -(t^3 - 2));
  brorder("y^2 + 3z^2 = x^3 - 2", 1, 3, -(t^3 - 2), 1);
  \\ over L = Q(cbrt 2): x^3 - 2 = (x - th)(x^2 + th x + th^2), and the quadratic factor has discriminant -3 th^2
  printf("over Q(cbrt 2): x^3 - 2 = (x - th)(x^2 + th x + th^2) with discriminant -3 th^2: %s\n",
    if (Mod((t - y)*(t^2 + y*t + y^2) - (t^3 - 2), y^3 - 2) == 0 && poldisc(t^2 + y*t + y^2, t) == -3*y^2, "yes", "NO"));
}

\\ ---------------------------------------------------------------- Diophantus' surfaces with delta = 4
print("=== Diophantus' surfaces with delta = 4");
\\ IV.32 (the companion note, Theorem 1), the conic (t - 1) u^2 - (t + 1) v^2 + 2t(n - t) = 0, for n = 6
{
  my(c = [t - 1, -(t + 1), 2*t*(6 - t)]);
  brorder("IV.32, n = 6", c[1], c[2], c[3], 1);
  brorder("IV.32, n = 6", c[1], c[2], c[3], 7);
  \\ the class (-1, t(t + 1)) over Q(sqrt 7): its residues and those of the conic
  my(al = -c[2]/c[1], be = -c[3]/c[1]);
  printf("  (-1, t(t+1)): residues at t, t + 1, oo: %s, %s, %s; the conic's at t, t + 1: %s, %s; their ratios are squares in Q(sqrt 7): %s\n",
    constpart(resid(-1, t*(t + 1), t)), constpart(resid(-1, t*(t + 1), t + 1)), resid(-1, t*(t + 1), "oo"),
    constpart(resid(al, be, t)), constpart(resid(al, be, t + 1)),
    if (sqk(constpart(resid(al, be, t))/constpart(resid(-1, t*(t + 1), t)), 7) && sqk(constpart(resid(al, be, t + 1))/constpart(resid(-1, t*(t + 1), t + 1)), 7), "yes", "NO"));
}
\\ IV.32 for other n with delta = 4 (none of n - 1, -(n + 1), n^2 - 1 a square): Br over Q(sqrt(n + 1)) (or over Q if
\\ n + 1 is a square) is non-trivial
{
  my(cnt = 0, bad = 0, nsq = 0);
  forstep(p = -30, 30, 1, for (q = 1, 12, my(n = p/q);
    if (denominator(n) != q || n == 0 || n == 1 || n == -1, next);
    if (issquare(n - 1) || issquare(-(n + 1)) || issquare(n^2 - 1), next);
    cnt++; my(d = core(numerator(n + 1)*denominator(n + 1)));
    my(al = (t + 1)/(t - 1), be = -2*t*(n - t)/(t - 1), D = List(), N = List());
    foreach(places(al, be), P, my(r = constpart(resid(al, be, P))); if (!sqk(r, d), listput(D, P); listput(N, r)));
    my(r0 = constpart(resid(al, be, t)), r1 = constpart(resid(al, be, t + 1)));
    if (#D != 4 || !sqk(r0*r1, d), bad++); if (d == 1, nsq++)));
  printf("IV.32, %d values n = p/q (|p| <= 30, q <= 12) with delta = 4: over Q(sqrt(n + 1)) still delta = 4 and the class with residues at t = 0, -1 exists: %s  (n + 1 a square: %d)\n",
    cnt, if (bad == 0, "always", Str("FAILS ", bad, " times")), nsq);
}
\\ VI.3, VI.4, VI.5 (the companion note, Theorem 2) and VI.12, VI.13 (Theorem 3)
{
  my(L = [["VI.3, a = 5", [1, -t*(t^2 - 1), -5]], ["VI.4, a = 6", [1, -t*(t^2 - 1), 6]], ["VI.5, a = 10", [1, t*(t^2 - 1), -10]]]);
  foreach(L, e, my(c = e[2], al = -c[2]/c[1], be = -c[3]/c[1]); brorder(e[1], c[1], c[2], c[3], 1);
    brclass(Str("(t(t - 1), ", be, ")"), t*(t - 1), be, al, be));
}
conicVI(e1, P1, e2, P2) =
{
  my(Ar = t*(t^2 - 1));
  [e2*P2, -e1*P1, -Ar*(e2*P2 - e1*P1)];
}
{
  my(c = conicVI(1, 2*t, 1, t^2 - 1), al = -c[2]/c[1], be = -c[3]/c[1]);
  brorder("VI.12, VI.13", c[1], c[2], c[3], 1);
  brclass("(t(t - 1), -2)", t*(t - 1), -2, al, be);
}
\\ IV.7: the surface Sigma, D^2 = X^3 + (T^2 + 1)^2, as a conic bundle over the mu-line (arithmetica-rationality-threefolds)
{
  my(c = [1, -2*t, -t*(t^3 + 8)/4], al = -c[2]/c[1], be = -c[3]/c[1]);
  brorder("IV.7 (Sigma)", c[1], c[2], c[3], 1);
  brclass("(-1, mu(mu + 2))", -1, t*(t + 2), al, be);
}
quit;
