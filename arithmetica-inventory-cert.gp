\\ Companion to arithmetica-inventory.typ: independent check (PARI/gp) of the certificates written by
\\ arithmetica-inventory-cert.sing: Bernstein-Sato operators (IV.22, IV.16) and elimination
\\ certificates for the special loci of V.6.  Run from the repository root (a few seconds):
\\     gp -q -s 4G arithmetica-inventory-cert.gp < /dev/null > results/arithmetica-inventory-cert.txt
\\
\\ A certificate is (F, b(s), P(s)) with P = sum_alpha c_alpha(x, s) d^alpha.  The claim P F^(s+1) = b(s) F^s
\\ implies that the local Bernstein-Sato polynomial of F at every point divides b(s).  To check it,
\\ write d^alpha F^(s+1) = h_alpha F^(s+1-|alpha|), where h_0 = 1 and
\\     d_i (g F^(s+1-k)) = ((d_i g) F + (s+1-k) g d_i F) F^(s-k),
\\ and verify the polynomial identity  sum_alpha c_alpha h_alpha F^(N-|alpha|) = b(s) F^(N-1),  N = max |alpha|.
read("results/arithmetica-inventory-cert-data.gp");
cert_h(a) =
{
  my(r, i = 1, a1, g, k);
  if (mapisdefined(CERT_H, a, &r), return(r));
  if (vecsum(a) == 0, return(1));
  while (a[i] == 0, i++);
  a1 = a; a1[i]--; g = cert_h(a1); k = vecsum(a1);
  r = deriv(g, CERT_V[i]) * CERT_F + (s + 1 - k) * g * CERT_DF[i];
  mapput(CERT_H, a, r); r;
}
\\ split P (a polynomial in x, s and the formal variables Dx) into its d-monomials
dterms(P, D) =
{
  my(L = List());
  my(n = #D, stack = List([[P, 1, vector(n)]]));
  while (#stack, my(e = stack[#stack]); listpop(stack);
    my(Q = e[1], j = e[2], a = e[3]);
    if (Q == 0, next);
    if (j > n, listput(L, [Q, a]); next);
    for (k = 0, poldegree(Q, D[j]), my(c = polcoef(Q, k, D[j])); if (c != 0, my(a2 = a); a2[j] = k; listput(stack, [c, j + 1, a2]))));
  Vec(L);
}
checkcert(vars, F, b, op) =
{
  my(N = 0, lhs = 0);
  CERT_H = Map(); CERT_V = vars; CERT_F = F; CERT_DF = vector(#vars, i, deriv(F, vars[i]));
  for (j = 1, #op, N = max(N, vecsum(op[j][2])));
  for (j = 1, #op, my(a = op[j][2]); lhs += op[j][1] * cert_h(a) * F^(N - vecsum(a)));
  [lhs == b * F^(N - 1), N];
}
{
  print("Bernstein-Sato certificates P(s) F^(s+1) = b(s) F^s:");
  for (i = 1, #certlist,
    my(c = certlist[i], t0 = getwalltime(), op = dterms(c[7], c[4]), r = checkcert(c[3], c[5], c[6], op));
    printf("  %s (%s):\n    F = %s;  P has %d d-monomials, order %d;  identity %s;\n    b(s) = %s   [%d ms]\n",
      c[1], c[2], c[5], #op, r[2], if (r[1], "holds", "FAILS"), Str(factor(c[6])), getwalltime() - t0));
  \\ a negative test: the identity must fail for b(s)/(s + 1)
  my(c = certlist[1]);
  print("  negative test (first certificate with b(s)/(s+1)): identity ",
    if (checkcert(c[3], c[5], c[6]/(s + 1), dterms(c[7], c[4]))[1], "holds (verifier is vacuous!)", "fails, as it must"));
}

\\ ---------------------------------------------------------------------------------------------
\\ V.6 (Computation 3.14): elimination certificates written by arithmetica-inventory-cert.sing.
\\ Each record [chart, type, components, generators f_j, lines, certificates] has certificates
\\ [m, k, g, cofactors c_j] with g^k m = sum c_j f_j and m univariate.  For every product g (one per
\\ group of three certificates, one per variable), the zeros of the f_j with g != 0 have coordinates
\\ among the roots of the three m's; the zeros on the lines are the lines themselves.  So the
\\ special loci are found by checking finitely many rational grid points and the listed lines.
read("results/arithmetica-inventory-cert-v6.gp");
print("V.6 elimination certificates:");
\\ chart components (same as in the generator)
{
  V6CH = Map();
  mapput(V6CH, "000", [["PX","PY","PZ","G3","G1","G2","H3","H1","H2"], [u+2, v+2, w+2, u*v+u+v, v*w+v+w, w*u+w+u, u*v+w, v*w+u, w*u+v]]);
  mapput(V6CH, "100", [["IX","PX","PY","PZ","G3","G1","G2","H3","H1","H2"], [u, 1+2*u, v+2, w+2, v+1+u*v, v*w+v+w, w+u*w+1, v+u*w, u*v*w+1, w+u*v]]);
  mapput(V6CH, "110", [["IX","IY","PX","PY","PZ","G3","G1","G2","H3","H1","H2"], [u, v, 1+2*u, 1+2*v, w+2, 1+u+v, w+1+v*w, w+u*w+1, 1+u*v*w, u*w+v, v*w+u]]);
  mapput(V6CH, "111", [["IX","IY","IZ","PX","PY","PZ","G3","G1","G2","H3","H1","H2"], [u, v, w, 1+2*u, 1+2*v, 1+2*w, 1+u+v, 1+v+w, 1+w+u, w+u*v, u+v*w, v+w*u]]);
}
VARS = [u, v, w];
\\ rational roots of a univariate polynomial (error if it has a non-linear irreducible factor)
ratroots(m) =
{
  my(f, r = List());
  if (poldegree(m) == 0, return([]));
  f = factor(m)[,1];
  for (i = 1, #f, if (poldegree(f[i]) > 1, error("irrational roots: ", f[i])); if (poldegree(f[i]) == 1, listput(r, -polcoef(f[i], 0) / polcoef(f[i], 1))));
  Vec(r);
}
\\ which variable a univariate eliminant lives in (0 for a constant)
whichvar(m) = { for (i = 1, 3, if (poldegree(m, VARS[i]) > 0, return(i))); 0; }
evalpt(f, p) = substvec(f, VARS, p);
\\ parametrize a line given by two linear forms l1, l2: returns P0 + s8*D
lineparam(L) =
{
  my(n1 = vector(3, j, polcoef(L[1], 1, VARS[j])), n2 = vector(3, j, polcoef(L[2], 1, VARS[j])));
  my(c = [-evalpt(L[1], [0,0,0]), -evalpt(L[2], [0,0,0])]);
  my(D = [n1[2]*n2[3] - n1[3]*n2[2], n1[3]*n2[1] - n1[1]*n2[3], n1[1]*n2[2] - n1[2]*n2[1]], P0);
  for (a = 1, 3, for (b = a+1, 3, my(M = [n1[a], n1[b]; n2[a], n2[b]]);
    if (matdet(M) != 0, my(x = matsolve(M, c~)); P0 = [0,0,0]; P0[a] = x[1]; P0[b] = x[2]; return(P0 + s8*D))));
  error("not a line: ", L);
}
{
  my(nid = 0, bad = 0, spec = Map(), lines = Map(), t0 = getwalltime());
  for (r = 1, #v6certs, my(R = v6certs[r], ch = R[1], typ = R[2], gens = R[4], L = R[5], C = R[6]);
    \\ 1. the identities
    for (j = 1, #C, my(m = C[j][1], k = C[j][2], g = C[j][3], cof = C[j][4]);
      if (g^k * m != sum(i = 1, #gens, cof[i] * gens[i]), bad++; print("FAILED identity: ", R[1..3], " cert ", j));
      nid++);
    \\ 2. candidate points: one grid per group of three eliminants (one group per product g)
    forstep (j = 1, #C, 3,
      my(grid = vector(3, i, []), ok = 1);
      for (i = 0, 2, my(m = C[j + i][1], x = whichvar(m)); if (x == 0, ok = 0, grid[x] = ratroots(m)));
      if (!ok, next);   \\ empty: some eliminant is a nonzero constant
      forvec (e = vector(3, i, [1, #grid[i]]), my(p = vector(3, i, grid[i][e[i]]));
        if (vecmax(apply(abs, evalpt(gens, p))) == 0, mapput(spec, [ch, p], 1))));
    \\ 3. lines: check that they lie on the variety of the generators
    for (a = 1, #L, my(P = lineparam(L[a]));
      if (substvec(gens, VARS, P) != vector(#gens), bad++; print("FAILED: line not on the variety: ", R[1..3], " ", L[a]));
      mapput(lines, [ch, L[a]], 1)));
  print("identities checked: ", nid, ", failures: ", bad, "   [", getwalltime() - t0, " ms]");
  my(nl = Map()); foreach(v6certs, R, if (#R[5] > 0, my(c); mapput(nl, R[2], if (mapisdefined(nl, R[2], &c), c + 1, 1))));
  print("records containing lines, by type (T = tangency, D = triple with dependent normals, Q = quadruple): ", Mat(nl),
        if (mapisdefined(nl, "T"), "  ** a tangency along a curve! **", "  (no tangency along a curve)"));
  \\ global coordinates on (P^1)^3: a chart coordinate flagged 1 is 1/X (0 means X = oo, written "oo")
  my(glob(ch, p) = vector(3, i, if (Vec(ch)[i] == "1", if (p[i] == 0, "oo", 1/p[i]), p[i])));
  my(perms = [[1,2,3],[2,3,1],[3,1,2],[2,1,3],[1,3,2],[3,2,1]], G = Map());
  foreach(Mat(spec)[,1], e, my(q = glob(e[1], e[2])); foreach(perms, s3, mapput(G, vector(3, i, q[s3[i]]), 1)));
  my(pts = Mat(G)[,1]);
  \\ number of components through a global point: count in the chart where it lives
  my(ncomp(q) = my(ch = concat(vector(3, i, if (q[i] == "oo", "1", "0"))), p = vector(3, i, if (q[i] == "oo", 0, q[i])));
     \\ charts other than 000,100,110,111 are permutations; sort so that the oo's come first
     my(o = vecsort(vector(3, i, [q[i] != "oo", i]))); my(qq = vector(3, i, q[o[i][2]]));
     ch = concat(vector(3, i, if (qq[i] == "oo", "1", "0"))); p = vector(3, i, if (qq[i] == "oo", 0, if (Vec(ch)[i] == "1", 1/qq[i], qq[i])));
     my(comp = mapget(V6CH, ch)); sum(i = 1, #comp[2], evalpt(comp[2][i], p) == 0));
  print("special points (closed under S3): ", #pts);
  my(bytype = Map());
  foreach(pts, q, my(k = ncomp(q), key = Str(k, " components"), c); if (mapisdefined(bytype, key, &c), mapput(bytype, key, c + 1), mapput(bytype, key, 1)));
  print("  by number of components through the point: ", Mat(bytype));
  foreach(pts, q, print("  ", q, "  (", ncomp(q), " components)"));
  my(GL = Map());
  foreach(Mat(lines)[,1], e, my(P = lineparam(e[2]), ch = e[1], q = vector(3, i, if (poldegree(P[i], s8) > 0, "*", if (Vec(ch)[i] == "1", if (P[i] == 0, "oo", 1/P[i]), P[i]))));
    foreach(perms, s3, mapput(GL, vector(3, i, q[s3[i]]), 1)));
  print("lines on >= 3 components (closed under S3): ", #GL, ": ", Mat(GL)[,1]~);
}
quit;
