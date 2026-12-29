\\ arithmetica-arabic.gp: checks for the inventory of the four Arabic books of the Arithmetica
\\ (numbering of Christianidis & Oaks). Run: gp -q -s 1G arithmetica-arabic.gp < /dev/null
\\ Output: results/arithmetica-arabic-gp.txt
\\
\\ Part A. Book 4 and 5.1-6: the parametrizations from the weighted-cone lemma. For each problem:
\\         F(phi) = 0 identically and psi(phi) = id, with the given numbers kept symbolic.
\\ Part B. Diophantus' answers: they satisfy the equations; the parameters (t, s, ...) that give them.
\\ Part C. The determinate problems 4.15, 4.17-22, 5.7-12: the points and the diorismoi.
\\ Part D. The curves of 6.11 (elliptic, rank 0) and 6.17 (genus 2).
\\ Part E. The cubic surfaces 5.13-16: normal form u^3 + v^3 = g(x, t), smoothness, Diophantus'
\\         tangent-plane construction, the 27 lines over the splitting field, their Galois orbits
\\         and the Picard rank rho over Q.
\\ Part F. 6.18-21: Diophantus' answers and parametrizations; for 6.18-20 the isomorphisms
\\         between the three, the quartic double solid model, and the residues of the Brauer
\\         class of the conic bundle (no unramified class), the data of its standard model (the
\\         discriminant Delta', its double cover, the canonical map); for 6.21 the elliptic fibration
\\         y = lam x (chi = 3, so S is properly elliptic) and Diophantus' curve as a bisection
\\         of infinite order. Singularities: arithmetica-arabic.sing.
\\ Part G. The rest of Book 6 (6.1-10, 6.12-16, 6.22-23) and Book 7: a parametrization and its
\\         inverse for each positive-dimensional problem (given numbers symbolic), and Diophantus'
\\         answers with the parameters that give them.

nfail = 0;
\\ F: equations (vector), X: unknowns, T: parameters, P: X as functions of T, I: T as functions of X
chk(name, F, X, T, P, I) =
{
  my(G = simplify(substvec(F, X, P)), J = simplify(substvec(I, X, P) - T));
  my(ok1 = (G == 0 * G), ok2 = (J == 0 * J));
  printf("%-9s equations %s, inverse %s\n", name, if(ok1, "ok", "FAIL"), if(ok2, "ok", "FAIL"));
  if (!ok1 || !ok2, nfail++);
}
\\ Diophantus' answer V (values of X), given numbers G = [symbols, values]
dio(name, F, X, V, I, G = [[], []]) =
{
  my(F0 = substvec(F, G[1], G[2]), I0 = substvec(I, G[1], G[2]));
  my(ok = (substvec(F0, X, V) == 0 * F0));
  printf("%-9s answer %s: %s, parameters %s\n", name, V, if(ok, "on the variety", "NOT ON IT"),
         substvec(I0, X, V));
  if (!ok, nfail++);
}

\\ the square root of a rational square
rt(e) = my(r); if (!issquare(e, &r), error("not a square: ", e)); r;
\\ Conic helpers. Z^2 = X + c1, W^2 = X + c2 (Z^2 - W^2 = c1 - c2): q = Z + W.
ZWdiff(c1, c2) = my(d = c1 - c2); [(q + d / q) / 2, (q - d / q) / 2];
\\ Z^2 = 1 + al X, W^2 = 1 + be X: the line W - 1 = k (Z - 1) through (1, 1).
ZWone(al, be) = my(Z = (al * k^2 - 2 * al * k + be) / (al * k^2 - be)); [Z, 1 + k * (Z - 1)];

print("== Part A: Book 4 and 5.1-6, parametrizations and inverses (given numbers symbolic)");
X3 = [x, y, z]; X4 = [x, y, z, w];
\\ 4.1-4: two cubes / two squares; weights (2,2,3) resp. (3,3,2); t = x/y, s = z/y resp. y/z
chk("4.1", [x^3 + y^3 - z^2], X3, [t, s], [t*s^2/(t^3+1), s^2/(t^3+1), s^3/(t^3+1)], [x/y, z/y]);
chk("4.2", [x^3 - y^3 - z^2], X3, [t, s], [t*s^2/(t^3-1), s^2/(t^3-1), s^3/(t^3-1)], [x/y, z/y]);
chk("4.3", [x^2 + y^2 - z^3], X3, [t, s], [t*(t^2+1)*s^3, (t^2+1)*s^3, (t^2+1)*s^2], [x/y, y/z]);
chk("4.4", [x^2 - y^2 - z^3], X3, [t, s], [t*(t^2-1)*s^3, (t^2-1)*s^3, (t^2-1)*s^2], [x/y, y/z]);
\\ 4.5-9.2: binomial (toric) surfaces
chk("4.5", [x^2*y^2 - z^3], X3, [t, s], [t, s^3/t, s^2], [x, x*y/z]);
chk("4.6", [x^3*y^2 - z^2], X3, [q, s], [q^2, s, q^3*s], [z/(x*y), y]);
chk("4.7", [x^3*y^2 - z^3], X3, [q, s], [s, q^3, q^2*s], [x*y/z, x]);
chk("4.8-9", [x^3*y^3 - z^2], X3, [q, s], [s, q^2/s, q^3], [z/(x*y), x]);
chk("4.9.1", [x^3 - z^2*y^3], X3, [q, s], [q^2*s, s, q^3], [z*y/x, y]);
chk("4.9.2", [x^2 - z^3*y^2], X3, [q, s], [q^3*s, s, q^2], [x/(y*z), y]);
\\ 4.10-13: rational plane cubics, q = z/x
chk("4.10", [x^3 + m*x^2 - z^2], [x, z], [q], [q^2 - m, q*(q^2 - m)], [z/x]);
chk("4.11", [x^3 - m*x^2 - z^2], [x, z], [q], [q^2 + m, q*(q^2 + m)], [z/x]);
chk("4.12", [x^3 + m*x^2 - z^3], [x, z], [q], [m/(q^3-1), q*m/(q^3-1)], [z/x]);
chk("4.13", [x^3 - m*x^2 - z^3], [x, z], [q], [m/(1-q^3), q*m/(1-q^3)], [z/x]);
\\ 4.14, 4.16: rational curves
chk("4.14", [a*x - u^3, b*x - v^2], [x, u, v], [q], [a^2*q^6/b^3, a*q^2/b, a*q^3/b], [v/u]);
chk("4.16", [a*x - u^3, a*y - u], [x, y, u], [s], [a^2*s^3, s, a*s], [y]);
\\ 4.23-24: x^4 +- y^4 = z^3, weights (3,3,4)
chk("4.23", [x^4 + y^4 - z^3], X3, [t, s], [t*s^3/(t^4+1), s^3/(t^4+1), s^4/(t^4+1)], [x/y, z/y]);
chk("4.24", [x^4 - y^4 - z^3], X3, [t, s], [t*s^3/(t^4-1), s^3/(t^4-1), s^4/(t^4-1)], [x/y, z/y]);
\\ 4.25-26: cube x^3, square y^2; X = x^3/y^2, W = z/y^2 on a conic; s = y/x
{
  my(Xq, Wq);
  Xq = (q^2 - 1)/(2*q); Wq = (q^2 + 1)/(2*q);                                   \\ W^2 = X^2 + 1
  chk("4.25", [x^6 + y^4 - z^2], X3, [q, s], [Xq*s^2, Xq*s^3, Wq*Xq^2*s^6], [(z + x^3)/y^2, y/x]);
  Xq = (q^2 + 1)/(2*q); Wq = (q^2 - 1)/(2*q);                                   \\ W^2 = X^2 - 1
  chk("4.26a", [x^6 - y^4 - z^2], X3, [q, s], [Xq*s^2, Xq*s^3, Wq*Xq^2*s^6], [(z + x^3)/y^2, y/x]);
  Xq = 2*q/(1 + q^2); Wq = (1 - q^2)/(1 + q^2);                                 \\ W^2 = 1 - X^2
  chk("4.26b", [y^4 - x^6 - z^2], X3, [q, s], [Xq*s^2, Xq*s^3, Wq*Xq^2*s^6],
      [(x^3/y^2)/(1 + z/y^2), y/x]);
  \\ 4.27: x^6 + m y^2 = z^2; X = x^3/y, W = z/y, W^2 = X^2 + m; s = y/x^2
  Xq = (q - m/q)/2; Wq = (q + m/q)/2;
  chk("4.27", [x^6 + m*y^2 - z^2], X3, [q, s], [Xq*s, Xq^2*s^3, Wq*Xq^2*s^3], [(z + x^3)/y, y/x^2]);
}
\\ 4.28: y^4 + m x^3 = z^2 (square y^2, cube x^3); X = x^3/y^4 = (r^2 - 1)/m, r = z/y^2; s = x/y
{
  my(Xr = (r^2 - 1)/m);
  chk("4.28", [y^4 + m*x^3 - z^2], X3, [r, s], [s^4/Xr, s^3/Xr, r*s^6/Xr^2], [z/y^2, x/y]);
}
\\ 4.29-31: x^9 +- y^4 = +- z^2; u = x^9/y^4, r = z/y^2; s = y/x^2: x = u s^4, y = u^2 s^9
{
  my(L = [["4.29", x^9 + y^4 - z^2, r^2 - 1], ["4.30", x^9 - y^4 - z^2, r^2 + 1],
          ["4.31", y^4 - x^9 - z^2, 1 - r^2]], uu);
  for (i = 1, #L, uu = L[i][3];
    chk(L[i][1], [L[i][2]], X3, [r, s], [uu*s^4, uu^2*s^9, r*uu^4*s^18], [z/y^2, y/x^2]));
}
\\ 4.32-33: x^9 +- m x^3 y^2 = z^2; p = y/x^3, s = z/x^4: x = s^2/(1 +- m p^2)
{
chk("4.32", [x^9 + m*x^3*y^2 - z^2], X3, [p, s],
    [s^2/(1+m*p^2), p*s^6/(1+m*p^2)^3, s^9/(1+m*p^2)^4], [y/x^3, z/x^4]);
chk("4.33", [x^9 - m*x^3*y^2 - z^2], X3, [p, s],
    [s^2/(1-m*p^2), p*s^6/(1-m*p^2)^3, s^9/(1-m*p^2)^4], [y/x^3, z/x^4]);
}
\\ the variations after 4.33: y^4 + m x^3 y^2 = z^2 and y^6 + m x^3 y^2 = z^2
{
  my(Xr = (r^2 - 1)/m);
  chk("4.33v1", [y^4 + m*x^3*y^2 - z^2], X3, [r, s], [Xr*s^2, Xr*s^3, r*Xr^2*s^6], [z/y^2, y/x]);
  chk("4.33v2", [y^6 + m*x^3*y^2 - z^2], X3, [r, s], [s^4/Xr, s^3/Xr, r*s^9/Xr^3], [z/y^3, x/y]);
}
\\ 4.34-35, 4.40-44, 5.1-6: two conditions with the same two monomials; C is a conic
{
  my(ZW, Xc);
  \\ cube x^3, square y^2, weights (2,3): X = x^3/y^2; s = y/x: x = X s^2, y = X s^3
  ZW = ZWdiff(1, -1); Xc = ZW[1]^2 - 1;                               \\ 4.34: Z^2 = X+1, W^2 = X-1
  chk("4.34", [x^3 + y^2 - z^2, x^3 - y^2 - w^2], X4, [q, s],
      [Xc*s^2, Xc*s^3, ZW[1]*Xc*s^3, ZW[2]*Xc*s^3], [(z + w)/y, y/x]);
  ZW = ZWone(1, -1); Xc = ZW[1]^2 - 1;                                \\ 4.35: Z^2 = 1+X, W^2 = 1-X
  chk("4.35", [y^2 + x^3 - z^2, y^2 - x^3 - w^2], X4, [k, s],
      [Xc*s^2, Xc*s^3, ZW[1]*Xc*s^3, ZW[2]*Xc*s^3], [(w - y)/(z - y), y/x]);
  \\ cube x^3, square y^2, with y^4 (weights (4,3)): X = x^3/y^4; s = x/y: y = s^3/X, x = s^4/X
  ZW = ZWone(1, -1); Xc = ZW[1]^2 - 1;
  chk("4.40", [y^4 + x^3 - z^2, y^4 - x^3 - w^2], X4, [k, s],
      [s^4/Xc, s^3/Xc, ZW[1]*s^6/Xc^2, ZW[2]*s^6/Xc^2], [(w - y^2)/(z - y^2), x/y]);
  ZW = ZWdiff(1, -1); Xc = ZW[1]^2 - 1;
  chk("4.41", [x^3 + y^4 - z^2, x^3 - y^4 - w^2], X4, [q, s],
      [s^4/Xc, s^3/Xc, ZW[1]*s^6/Xc^2, ZW[2]*s^6/Xc^2], [(z + w)/y^2, x/y]);
  \\ 5.1-3: Z^2 = 1 + al X, W^2 = 1 + be X
  my(V13 = [["5.1", m, -n], ["5.2", m, n], ["5.3", -m, -n]], al, be);
  for (i = 1, 3, al = V13[i][2]; be = V13[i][3];
    ZW = ZWone(al, be); Xc = (ZW[1]^2 - 1)/al;
    chk(V13[i][1], [y^4 + al*x^3 - z^2, y^4 + be*x^3 - w^2], X4, [k, s],
        [s^4/Xc, s^3/Xc, ZW[1]*s^6/Xc^2, ZW[2]*s^6/Xc^2], [(w - y^2)/(z - y^2), x/y]));
  \\ cube of the cube x^9, square of the square y^4: u = x^9/y^4; s = y/x^2: x = u s^4, y = u^2 s^9
  my(c1, c2);
  \\ 4.42a: x^9 + y^4 = z^2, x^9 - y^4 = w^2;  4.43: x^9 + m y^4, x^9 - n y^4;
  \\ 4.44a: x^9 + m y^4, x^9 + n y^4;  4.44b: x^9 - m y^4, x^9 - n y^4
  my(L3 = [["4.42a", 1, -1], ["4.43", m, -n], ["4.44a", m, n], ["4.44b", -m, -n]]);
  for (i = 1, #L3, c1 = L3[i][2]; c2 = L3[i][3];
    ZW = ZWdiff(c1, c2); Xc = ZW[1]^2 - c1;
    chk(L3[i][1], [x^9 + c1*y^4 - z^2, x^9 + c2*y^4 - w^2], X4, [q, s],
        [Xc*s^4, Xc^2*s^9, ZW[1]*Xc^4*s^18, ZW[2]*Xc^4*s^18], [(z + w)/y^2, y/x^2]));
  \\ 4.42b: x^9 + y^4 = z^2, y^4 - x^9 = w^2 (Z^2 = 1 + u, W^2 = 1 - u)
  ZW = ZWone(1, -1); Xc = ZW[1]^2 - 1;
  chk("4.42b", [x^9 + y^4 - z^2, y^4 - x^9 - w^2], X4, [k, s],
      [Xc*s^4, Xc^2*s^9, ZW[1]*Xc^4*s^18, ZW[2]*Xc^4*s^18], [(w - y^2)/(z - y^2), y/x^2]);
  \\ 4.44c: m y^4 - x^9 = z^2, n y^4 - x^9 = w^2 (Z^2 = m - u, W^2 = n - u; q = W + Z)
  ZW = ZWdiff(n, m); Xc = n - ZW[1]^2;                                 \\ ZW = [W, Z]
  chk("4.44c", [m*y^4 - x^9 - z^2, n*y^4 - x^9 - w^2], X4, [q, s],
      [Xc*s^4, Xc^2*s^9, ZW[2]*Xc^4*s^18, ZW[1]*Xc^4*s^18], [(z + w)/y^2, y/x^2]);
  \\ 5.4-6: y^4 + al x^9 = z^2, y^4 + be x^9 = w^2: Z^2 = 1 + al u, W^2 = 1 + be u
  my(V46 = [["5.4", m, -n], ["5.5", m, n], ["5.6", -m, -n]]);
  for (i = 1, 3, al = V46[i][2]; be = V46[i][3];
    ZW = ZWone(al, be); Xc = (ZW[1]^2 - 1)/al;
    chk(V46[i][1], [y^4 + al*x^9 - z^2, y^4 + be*x^9 - w^2], X4, [k, s],
        [Xc*s^4, Xc^2*s^9, ZW[1]*Xc^4*s^18, ZW[2]*Xc^4*s^18], [(w - y^2)/(z - y^2), y/x^2]));
}
\\ 4.36-39: one unknown, two conditions: conics
{
  my(ZW, Xc);
  ZW = ZWdiff(m, -n); Xc = ZW[1]^2 - m;                                \\ x + m = Z^2, x - n = W^2
  chk("4.36", [x^3 + m*x^2 - z^2, x^3 - n*x^2 - w^2], [x, z, w], [q],
      [Xc, ZW[1]*Xc, ZW[2]*Xc], [(z + w)/x]);
  ZW = ZWdiff(m, n); Xc = ZW[1]^2 - m;
  chk("4.37", [x^3 + m*x^2 - z^2, x^3 + n*x^2 - w^2], [x, z, w], [q],
      [Xc, ZW[1]*Xc, ZW[2]*Xc], [(z + w)/x]);
  ZW = ZWdiff(-m, -n); Xc = ZW[1]^2 + m;
  chk("4.38", [x^3 - m*x^2 - z^2, x^3 - n*x^2 - w^2], [x, z, w], [q],
      [Xc, ZW[1]*Xc, ZW[2]*Xc], [(z + w)/x]);
  ZW = ZWdiff(n, m); Xc = m - ZW[2]^2;                                 \\ m - x = Z^2, n - x = W^2
  chk("4.39", [m*x^2 - x^3 - z^2, n*x^2 - x^3 - w^2], [x, z, w], [q],
      [Xc, ZW[2]*Xc, ZW[1]*Xc], [(z + w)/x]);
}

print("\n== Part B: Diophantus' answers (sides of the cubes and squares) and their parameters");
{
dio("4.1", [x^3 + y^3 - z^2], X3, [8, 4, 24], [x/y, z/y]);
dio("4.2", [x^3 - y^3 - z^2], X3, [14, 7, 49], [x/y, z/y]);
dio("4.3", [x^2 + y^2 - z^3], X3, [10, 5, 5], [x/y, y/z]);
dio("4.4", [x^2 - y^2 - z^3], X3, [15, 3, 6], [x/y, y/z]);
dio("4.5", [x^2*y^2 - z^3], X3, [2, 4, 4], [x, x*y/z]);
dio("4.6", [x^3*y^2 - z^2], X3, [4, 2, 16], [z/(x*y), y]);
dio("4.7", [x^3*y^2 - z^3], X3, [32, 8, 128], [x*y/z, x]);
dio("4.8-9", [x^3*y^3 - z^2], X3, [2, 8, 64], [z/(x*y), x]);
dio("4.10", [x^3 + m*x^2 - z^2], [x, z], [6, 24], [z/x], [[m], [10]]);
dio("4.11", [x^3 - m*x^2 - z^2], [x, z], [10, 20], [z/x], [[m], [6]]);
dio("4.12", [x^3 + m*x^2 - z^3], [x, z], [10/7, 20/7], [z/x], [[m], [10]]);
dio("4.13", [x^3 - m*x^2 - z^3], [x, z], [8, 4], [z/x], [[m], [7]]);
dio("4.14", [a*x - u^3, b*x - v^2], [x, u, v], [4/5, 2, 2], [v/u], [[a, b], [10, 5]]);
dio("4.16", [a*x - u^3, a*y - u], [x, y, u], [2700, 3, 30], [y], [[a], [10]]);
dio("4.23", [x^4 + y^4 - z^3], X3, [27/17, 54/17, 81/17], [x/y, z/y]);
dio("4.24", [x^4 - y^4 - z^3], X3, [50/3, 25/3, 125/3], [x/y, z/y]);
dio("4.25", [x^6 + y^4 - z^2], X3, [3, 6, 45], [(z + x^3)/y^2, y/x]);
dio("4.26b", [y^4 - x^6 - z^2], X3, [20, 100, 6000], [(x^3/y^2)/(1 + z/y^2), y/x]);
dio("4.27", [x^6 + m*y^2 - z^2], X3, [4, 32, 96], [(z + x^3)/y, y/x^2], [[m], [5]]);
dio("4.28", [y^4 + m*x^3 - z^2], X3, [1/2, 1, 3/2], [z/y^2, x/y], [[m], [10]]);
dio("4.29", [x^9 + y^4 - z^2], X3, [20, 800, 960000], [z/y^2, y/x^2]);
dio("4.30", [x^9 - y^4 - z^2], X3, [20, 800, 320000], [z/y^2, y/x^2]);
dio("4.31", [y^4 - x^9 - z^2], X3, [12, 288, 41472], [z/y^2, y/x^2]);
dio("4.32", [x^9 + m*x^3*y^2 - z^2], X3, [7/3, 686/27, rt((7/3)^9 + 5*(7/3)^3*(686/27)^2)],
    [y/x^3, z/x^4], [[m], [5]]);
dio("4.33", [x^9 - m*x^3*y^2 - z^2], X3, [4, 32, 256], [y/x^3, z/x^4], [[m], [3]]);
dio("4.34", [x^3 + y^2 - z^2, x^3 - y^2 - w^2], X4, [65/4, 65/2, 585/8, 455/8], [(z + w)/y, y/x]);
dio("4.35", [y^2 + x^3 - z^2, y^2 - x^3 - w^2], X4, [96/25, 960/125, 1344/125, 192/125],
    [(w - y)/(z - y), y/x]);
dio("4.36", [x^3 + m*x^2 - z^2, x^3 - n*x^2 - w^2], [x, z, w], [21, 105, 84], [(z + w)/x],
    [[m, n], [4, 5]]);
dio("4.37", [x^3 + m*x^2 - z^2, x^3 + n*x^2 - w^2], [x, z, w],
    [3951/81, 28974/81, 30291/81], [(z + w)/x], [[m, n], [5, 10]]);
dio("4.38", [x^3 - m*x^2 - z^2, x^3 - n*x^2 - w^2], [x, z, w], [14, 42, 28], [(z + w)/x],
    [[m, n], [5, 10]]);
dio("4.39", [m*x^2 - x^3 - z^2, n*x^2 - x^3 - w^2], [x, z, w], [3/4, 9/8, 15/8], [(z + w)/x],
    [[m, n], [3, 7]]);
dio("4.44c", [m*y^4 - x^9 - z^2, n*y^4 - x^9 - w^2], X4, [47, 4418, 4879681, 43917129],
    [(z + w)/y^2, y/x^2], [[m, n], [3, 8]]);
dio("5.1", [y^4 + m*x^3 - z^2, y^4 - n*x^3 - w^2], X4, [98, 49, 3087, 1715],
    [(w - y^2)/(z - y^2), x/y], [[m, n], [4, 3]]);
dio("5.2", [y^4 + m*x^3 - z^2, y^4 + n*x^3 - w^2], X4, [64, 32, 2048, 1536],
    [(w - y^2)/(z - y^2), x/y], [[m, n], [12, 5]]);
dio("5.3", [y^4 - m*x^3 - z^2, y^4 - n*x^3 - w^2], X4, [1, 2, 2, 3],
    [(w - y^2)/(z - y^2), x/y], [[m, n], [12, 7]]);
dio("5.4", [y^4 + m*x^9 - z^2, y^4 - n*x^9 - w^2], X4, [4, 32, 1536, 512],
    [(w - y^2)/(z - y^2), y/x^2], [[m, n], [5, 3]]);
dio("5.5", [y^4 + m*x^9 - z^2, y^4 + n*x^9 - w^2], X4, [4, 32, 2048, 1536],
    [(w - y^2)/(z - y^2), y/x^2], [[m, n], [12, 5]]);
dio("5.6", [y^4 - m*x^9 - z^2, y^4 - n*x^9 - w^2], X4, [8, 192, 20480, 28672],
    [(w - y^2)/(z - y^2), y/x^2], [[m, n], [7, 4]]);
}

print("\n== Part C: the determinate problems (finite sets) and their diorismoi");
\\ pt: Diophantus' answer V satisfies the equations F for his given numbers G
pt(name, F, X, V, G) =
{
  my(F0 = substvec(F, G[1], G[2]), ok = (substvec(F0, X, V) == 0 * F0));
  printf("%-9s answer %s%s: %s\n", name, V, if (#G[1], Strprintf(" for %s = %s", G[1], G[2]), ""),
         if(ok, "a solution", "NOT A SOLUTION"));
  if (!ok, nfail++);
}
{
  \\ 4.15: a x = u^3, b x = u^2 (the square of the side u of the cube): u = a/b, x = a^2/b^3
  pt("4.15", [a*x - u^3, b*x - u^2], [x, u], [25/16, 5/2], [[a, b], [10, 4]]);
  \\ 4.17: x = m y (sides of the squares), a x^2 = u^3, a y^2 = u
  printf("4.17     eliminant %s: y^2 = +-m/a (diorismos: m a a square)\n",
         factor(subst(subst(a*x^2 - u^3, u, a*y^2), x, m*y)));
  pt("4.17", [x - m*y, a*x^2 - u^3, a*y^2 - u], [x, y, u], [40, 2, 20], [[a, m], [5, 20]]);
  \\ 4.18: x = m y (sides of the cubes), a x^3 = v^2, a y^3 = v
  printf("4.18     eliminant %s: y^3 = m^3/a (diorismos: a a cube)\n",
         factor(subst(subst(a*x^3 - v^2, v, a*y^3), x, m*y)));
  pt("4.18", [x - m*y, a*x^3 - v^2, a*y^3 - v], [x, y, v], [9/2, 3/2, 27], [[a, m], [8, 3]]);
  \\ 4.19-22: the two conditions fix the side u (or v) of the power
  printf("4.19     a x = u^3, b x = u: %s, so u^2 = a/b (diorismos: a b a square)\n",
         factor(b*u^3 - a*u));
  pt("4.19", [a*x - u^3, b*x - u], [x, u], [2/5, 2], [[a, b], [20, 5]]);
  pt("4.20", [a*x^3 - v^2, b*x^3 - v], [x, v], [2, 40], [[a, b], [200, 5]]);
  pt("4.21", [a*x^2 - u^3, b*x^2 - u], [x, u], [3/2, 9/2], [[a, b], [81/2, 2]]);
  pt("4.22", [a*x^3 - u^3, b*x^3 - u], [x, u], [3/2, 27/4], [[a, b], [729/8, 2]]);
  \\ 5.7-12: with x, y = (a +- d)/2 (or (d +- a)/2) the second equation fixes d^2
  printf("5.7       x + y = a: x^3 + y^3 = %s, so d^2 = (4b - a^3)/(3a)\n",
         ((a + d)^3 + (a - d)^3)/8);
  printf("5.8       x - y = a: x^3 - y^3 = %s, so d^2 = (4b - a^3)/(3a)\n",
         ((d + a)^3 - (d - a)^3)/8);
  print("5.9-10    d^2 = a^3/(4m - 3a);  5.11-12  d^2 = 4m - 3a^2 (and the point x + y = 0, resp. x = y)");
  pt("5.7", [x + y - a, x^3 + y^3 - b], [x, y], [12, 8], [[a, b], [20, 2240]]);
  pt("5.8", [x - y - a, x^3 - y^3 - b], [x, y], [13, 3], [[a, b], [10, 2170]]);
  pt("5.9", [x + y - a, x^3 + y^3 - m*(x - y)^2], [x, y], [12, 8], [[a, m], [20, 140]]);
  pt("5.10", [x - y - a, x^3 - y^3 - m*(x + y)^2], [x, y], [15, 5], [[a, m], [10, 65/8]]);
  pt("5.11", [x - y - a, x^3 + y^3 - m*(x + y)], [x, y], [6, 2], [[a, m], [4, 28]]);
  pt("5.12", [x + y - a, x^3 - y^3 - m*(x - y)], [x, y], [6, 2], [[a, m], [8, 52]]);
}

print("\n== Part D: the curves of 6.11 and 6.17");
{
  my(E, T, G, E1, E2, r1, r2, P1, P2, pts, f, n1, n2);
  \\ 6.11: a cube c = x^3 with c + c^2 = s^2. The map (x, s) -> (u, Y) = (1/x, s/x^3) is
  \\ birational onto E: Y^2 = u^3 + 1, with inverse (u, Y) -> (1/u, Y/u^3).
  f = substvec(x^3 + x^6 - s^2, [x, s], [1/u, Y/u^3]) * u^6;
  printf("6.11     (x^3 + x^6 - s^2)(1/u, Y/u^3) * u^6 = %s\n", f);
  if (f != u^3 + 1 - Y^2, nfail++);
  E = ellinit([0, 0, 0, 0, 1]);
  printf("6.11     E: Y^2 = u^3 + 1, conductor %s, rank bounds %s (2-descent), torsion %s\n",
         ellglobalred(E)[1], ellrank(E)[1..2], elltors(E)[1..2]);
  if (ellrank(E)[2] != 0, nfail++);
  G = elltors(E)[3][1];
  T = vector(6, k, ellmul(E, G, k));
  printf("6.11     E(Q) = multiples of %s: %s\n", G, T);
  printf("6.11     the cubes c = (1/u)^3 for u != 0: %s\n",
         Set(vector(6, k, if(#T[k] == 2 && T[k][1] != 0, (1/T[k][1])^3, "-"))));
  \\ Diophantus: side of the square 3 Cubes, because 3^2 - 1 = 8 = 2^3: the point (u, Y) = (2, 3)
  printf("6.11     Diophantus' (k, c) = (3, 2) with k^2 - 1 = c^3 is the point %s of order %s\n",
         [2, 3], ellorder(E, [2, 3]));
  \\ 6.17: the squares x^2, x^4, x^8 with x^2 + x^4 + x^8 = s^2; y = s/x
  f = x^6 + x^2 + 1;
  printf("6.17     y^2 = %s: disc %s, so genus 2\n", f, factor(poldisc(f)));
  E1 = ellinit([0, 0, 0, 1, 1]); E2 = ellinit([0, 1, 0, 0, 1]);
  r1 = ellrank(E1); r2 = ellrank(E2);
  P1 = ellsaturation(E1, r1[4], 100)[1]; P2 = ellsaturation(E2, r2[4], 100)[1];
  printf("6.17     E_a: Y^2 = u^3 + u + 1 (u = x^2): conductor %s, rank %s, torsion %s, generator %s\n",
         ellglobalred(E1)[1], r1[1..2], elltors(E1)[1], P1);
  printf("6.17     E_b: Y^2 = v^3 + v^2 + 1 (v = 1/x^2, Y = y/x^3): conductor %s, rank %s, torsion %s, generator %s\n",
         ellglobalred(E2)[1], r2[1..2], elltors(E2)[1], P2);
  n1 = [n | n <- [-12..12], ellmul(E1, P1, n) == [1/4, 9/8]];
  n2 = [n | n <- [-12..12], ellmul(E2, P2, n) == [4, 9]];
  printf("6.17     Diophantus' x = 1/2: (1/4, 9/8) = %s * %s on E_a, (4, 9) = %s * %s on E_b\n",
         n1, P1, n2, P2);
  \\ Evidence only: the known points are all the points of small height (completeness: Wetherell,
  \\ Flynn-Wetherell, Tho)
  pts = List();
  for (d = 1, 300, for (m = -1000, 1000,
    if (gcd(m, d) == 1 && issquare(m^6 + m^2*d^4 + d^6), listput(pts, m/d))));
  printf("6.17     x with y^2 = f(x) rational, |num| <= 1000, den <= 300: %s (Evidence)\n", Vec(pts));
}

print("\n== Part E: the cubic surfaces 5.13-16");
\\ The 27 lines of S_g: u^3 + v^3 = g(x, t), for a binary cubic g without repeated factor, given
\\ dehomogenized (t = 1; degree 2 if t divides g). With w a primitive cube root of unity and
\\ g = c0 l1 l2 l3 (linear forms l_j = p_j x + q_j t), the lines are
\\   u + w^i v = 0, l_j = 0                                  (9 lines), and
\\   u + w^i v = lam_i l_sig(i)  (i = 0, 1, 2)                (18 lines),
\\ for the 6 bijections sig and the 3 solutions of sum_i w^i lam_i l_sig(i) = 0, prod lam_i = c0.
\\ They are computed in the splitting field K of (x^2 + x + 1) g (x^3 - disc g); the Galois group
\\ of K acts on them. Points (u : v : x : t); a line is the row space of a 2 x 4 matrix.
yK = varlower("yK");
\\ reduced echelon form of a 2 x 4 matrix of rank 2 over K (so equal lines give equal matrices)
canon(A) =
{
  my(B);
  for (j1 = 1, 3, for (j2 = j1 + 1, 4,
    B = matrix(2, 2, i, k, A[i, if (k == 1, j1, j2)]);
    if (matdet(B) != 0, return(B^(-1) * A))));
  error("rank < 2");
}
\\ returns [K, lines, intersection matrix, orbits, rho, number of failed checks]
lines27(g) =
{
  my(c0 = pollead(g), D, Kpol, K, om, rts, lf, L = List(), w, n, th, lam, F, M, G, perms,
     orb, seen, E, A, pt, bad = 0);
  D = if (poldegree(g) == 3, poldisc(g), c0^2 * poldisc(g));
  Kpol = subst(polredbest(nfsplitting((x^2 + x + 1) * g * (x^3 - D))), x, yK);
  K = nfinit(Kpol);
  om = Mod(lift(nfroots(K, x^2 + x + 1)[1]), Kpol);
  rts = apply(r -> Mod(lift(r), Kpol), nfroots(K, g));
  lf = vector(#rts, j, [1, -rts[j]]);
  if (#rts == 2, lf = concat(lf, [[0, 1]]));
  if (#lf != 3, error("g does not split in K"));
  for (i = 0, 2, for (j = 1, 3, listput(L, canon([1, om^i, 0, 0; 0, 0, lf[j][1], lf[j][2]]))));
  forperm(3, s,
    w = [lf[s[2]][1]*lf[s[3]][2] - lf[s[3]][1]*lf[s[2]][2],
         lf[s[3]][1]*lf[s[1]][2] - lf[s[1]][1]*lf[s[3]][2],
         lf[s[1]][1]*lf[s[2]][2] - lf[s[2]][1]*lf[s[1]][2]];
    n = c0 / (w[1] * w[2] * w[3]);
    th = apply(r -> Mod(lift(r), Kpol), nfroots(K, x^3 - lift(n)));
    if (#th != 3, error("the cube roots are not in K"));
    for (k = 1, 3,
      lam = vector(3, i, om^(1 - i) * th[k] * w[i]);
      listput(L, canon([1, 1, -lam[1]*lf[s[1]][1], -lam[1]*lf[s[1]][2];
                        1, om, -lam[2]*lf[s[2]][1], -lam[2]*lf[s[2]][2]]))));
  L = Vec(L);
  \\ each line lies on S (F vanishes on the line through two of its points), and they are distinct
  F = u^3 + v^3 - substvec(g, [x], [x / t]) * t^3;
  for (i = 1, 27, A = matker(L[i]); pt = A[, 1] + 'tau * A[, 2];
    if (substvec(F, [u, v, x, t], Vec(pt)) != 0, bad++));
  if (#Set(L) != 27, bad++);
  \\ intersection matrix: two lines meet iff their four equations are dependent
  M = matrix(27, 27, i, j, if (i == j, -1, matdet(matconcat([L[i]; L[j]])) == 0));
  \\ a smooth cubic surface: each line meets exactly 10 others, and the classes span rank 7
  for (i = 1, 27, if (vecsum(M[i, ]) != 9, bad++));
  if (matrank(M) != 7, bad++);
  \\ the Galois action, as permutations of the 27 lines
  G = nfgaloisconj(K);
  if (#G != poldegree(Kpol), bad++);
  perms = vector(#G, k, my(sg = G[k]);
    vector(27, i, my(B = canon(apply(e -> if (type(e) == "t_POLMOD",
                                      Mod(lift(nfgaloisapply(K, sg, e)), Kpol), e), L[i])), j0 = 0);
      for (j = 1, 27, if (B == L[j], j0 = j)); if (!j0, bad++); j0));
  orb = List(); seen = vector(27);
  for (i = 1, 27, if (!seen[i],
    my(O = Set(vector(#perms, k, perms[k][i]))); for (k = 1, #O, seen[O[k]] = 1); listput(orb, O)));
  orb = Vec(orb);
  \\ rho = rank of the Galois-invariant part of Pic, spanned by the orbit sums
  E = matrix(27, #orb, i, k, setsearch(orb[k], i) > 0);
  [K, L, M, orb, matrank(E~ * M * E), bad]
}
\\ is there a Galois-stable set of at least two pairwise skew lines? (an orbit of two or more
\\ pairwise skew lines, or two skew rational lines; contracting it gives degree >= 5)
skewset(R) =
{
  my(M = R[3], O = R[4], r = [o[1] | o <- O, #o == 1], s = 0);
  for (k = 1, #O, if (#O[k] > 1 && matrix(#O[k], #O[k], i, j, M[O[k][i], O[k][j]]) == -matid(#O[k]), s = 1));
  for (i = 1, #r, for (j = i + 1, #r, if (M[r[i], r[j]] == 0, s = 1)));
  s;
}
{
  my(P, R, el, g, ok, f, sol, Fh, gr, P0, Q0, on, rat, sk);
  \\ name, system (x^3 the cube, y and z the two numbers, u^3 and v^3 the cubes), y and z from the
  \\ first two equations, the sign change to the normal form, g, Diophantus' (m, a), his side x
  \\ and cubes u, v, his substitution (u, v) in x with a parameter al, his al, the point P0 at
  \\ infinity of his lines
  P = [
    ["5.13", [x^3 + y - u^3, x^3 + z - v^3, y + z - m*x^2 - a], [u^3 - x^3, v^3 - x^3],
     [-u, -v, -x], 2*x^3 - m*x^2 - a, [9, 30], [7/5, 17/5, 12/5], [x + al, x + m/3 - al], 2, [1, 1, 1, 0]],
    ["5.14", [x^3 - y - u^3, x^3 - z - v^3, y + z - m*x^2 + a], [x^3 - u^3, x^3 - v^3],
     [u, v, x], 2*x^3 - m*x^2 + a, [9, 26], [7/3, 1/3, 4/3], [x - al, x - m/3 + al], 2, [1, 1, 1, 0]],
    ["5.15", [x^3 + y - u^3, x^3 - z - v^3, y + z - m*x^2 + a], [u^3 - x^3, x^3 - v^3],
     [u, -v, x], m*x^2 - a, [9, 18], [3, 4, 1], [x + al, x + al - m/3], 1, [1, 1, 1, 0]],
    ["5.16", [x^3 - y - u^3, z - x^3 - v^3, y + z - m*x^2 + a], [x^3 - u^3, x^3 + v^3],
     [u, -v, x], 2*x^3 - m*x^2 + a, [9, 16], [5/3, 2/3, 1/3], [x - al, m/3 - al - x], 1, [1, -1, 1, 0]]];
  for (k = 1, 4,
    my(nm = P[k][1], S = P[k][2], yz = P[k][3], sg = P[k][4], gk = P[k][5], ma = P[k][6], V = P[k][7]);
    \\ eliminate y, z; the sign change gives +-(u^3 + v^3 - g)
    el = substvec(S[3], [y, z], yz);
    f = substvec(el, [u, v, x], sg) / (u^3 + v^3 - gk);
    ok = (f == 1 || f == -1);
    printf("%-9s eliminated: %s = 0; with (u, v, x) -> %s: u^3 + v^3 = %s  %s\n", nm, el, sg, gk,
           if (ok, "ok", "FAIL"));
    if (!ok, nfail++);
    \\ smoothness: the binary cubic g(x, t) has no repeated factor iff its discriminant is nonzero
    f = if (poldegree(gk, x) == 3, poldisc(gk, x), pollead(gk, x)^2 * poldisc(gk, x));
    printf("%-9s disc g = %s, factors %s; for (m, a) = %s: %s, so S is smooth\n", nm, f,
           factor(f)[, 1]~, ma, substvec(f, [m, a], ma));
    if (substvec(f, [m, a], ma) == 0, nfail++);
    \\ Diophantus' answer, with y and z
    pt(nm, S, [x, y, z, u, v], concat(V[1], concat(substvec(yz, [x, u, v], V), V[2..3])), [[m, a], ma]);
    \\ his substitution: the x^3 and x^2 terms cancel, leaving a linear equation for x
    f = substvec(el, [u, v], P[k][8]);
    sol = -polcoef(f, 0, x) / polcoef(f, 1, x);
    ok = (poldegree(f, x) == 1) && (substvec(sol, [m, a, al], concat(ma, P[k][9])) == V[1]);
    printf("%-9s (u, v) = %s: linear in x, x = %s; al = %s gives x = %s  %s\n", nm, P[k][8], sol,
           P[k][9], substvec(sol, [m, a, al], concat(ma, P[k][9])), if (ok, "ok", "FAIL"));
    if (!ok, nfail++);
    \\ his lines all pass through P0 at infinity and lie in the tangent plane to S at P0
    Fh = substvec(el, [x, u, v], [x/t, u/t, v/t]) * t^3;
    P0 = P[k][10];
    gr = substvec([deriv(Fh, u), deriv(Fh, v), deriv(Fh, x), deriv(Fh, t)], [u, v, x, t], P0);
    Q0 = concat(substvec(P[k][8], [x], [0]), [0, 1]);
    ok = (substvec(Fh, [u, v, x, t], P0) == 0) && (gr * Q0~ == 0);
    printf("%-9s P0 = %s on S, tangent plane %s . (u, v, x, t) = 0 contains the lines  %s\n", nm, P0, gr,
           if (ok, "ok", "FAIL"));
    if (!ok, nfail++);
    \\ the 27 lines for Diophantus' numbers
    g = substvec(gk, [m, a], ma);
    R = lines27(g);
    nfail += R[6];
    printf("%-9s 27 lines over K of degree %s: on S, distinct, 10 meeting each, rank 7: %s\n", nm,
           poldegree(R[1].pol), if (R[6] == 0, "ok", "FAIL"));
    printf("%-9s Galois orbits of sizes %s, rho = %s\n", nm, apply(O -> #O, R[4]), R[5]);
    rat = [R[2][O[1]] | O <- R[4], #O == 1];
    printf("%-9s rational lines (rows: equations in u, v, x, t of the normal form): %s\n", nm, rat);
    printf("%-9s a Galois-stable set of two or more pairwise skew lines: %s\n", nm,
           if (skewset(R), "yes", "none"));
    \\ P0 in the coordinates of the normal form, and the lines through it
    Q0 = concat(vector(3, j, P0[j] * sg[j] / [u, v, x][j]), [P0[4]]);
    on = [i | i <- [1..27], R[2][i] * Q0~ == 0];
    printf("%-9s P0 = %s in the normal form; lines through it: %s\n", nm, Q0, #on));
  \\ 5.16: the rational line x = 4, u = v of its normal form is x = 4, u = w in Diophantus' terms
  f = substvec(2*x^3 - u^3 + v^3 - m*x^2 + a, [m, a, x, v], [9, 16, 4, u]);
  printf("5.16      2 x^3 - u^3 + w^3 - 9 x^2 + 16 at x = 4, w = u: %s (the cube 64 for every u)\n", f);
  if (f != 0, nfail++);
  \\ other given numbers can make the surface rational: 5.15 with m = a = 2, u^3 - v^3 = 2 x^2 - 2
  R = lines27(2*x^2 - 2);
  nfail += R[6];
  printf("5.15      with (m, a) = (2, 2): K of degree %s, orbits %s, rho = %s, a Galois-stable set of two or more pairwise skew lines: %s\n",
         poldegree(R[1].pol), apply(O -> #O, R[4]), R[5], if (skewset(R), "yes", "none"));
}

print("\n== Part F: 6.18-21");
{
  my(f, e, A, B, r, k0, Pm, s0, zz, ok, P, Q, Ii, Kq, comps, odd, pts, M, ker, g, a, E, D, N, vv, tot);
  \\ 6.18-20: three squares x^2, y^2, z^2 with x^2 y^2 z^2 +- (x^2 + y^2 + z^2) = w^2 (6.18 +, 6.19 -,
  \\ 6.20 the sum minus the product). As a conic over (x, y): w^2 = A z^2 + B.
  P = [["6.18", x^2*y^2*z^2 + (x^2 + y^2 + z^2), x^2*y^2 + 1, x^2 + y^2, [1, 3/4, 12/5]],
       ["6.19", x^2*y^2*z^2 - (x^2 + y^2 + z^2), x^2*y^2 - 1, -(x^2 + y^2), [1, 5/4, 7]],
       ["6.20", (x^2 + y^2 + z^2) - x^2*y^2*z^2, 1 - x^2*y^2, x^2 + y^2, [2, 2/5, 79/30]]];
  \\ Diophantus makes A a square: A = s^2 on the rational curve x y = r(k), and then the conic has the
  \\ point at infinity w = s z; the lines w = s z + mu give z. Parameters (k, x, mu): degree 2 onto V.
  Pm = [[(k^2 - 1)/(2*k), (k^2 + 1)/(2*k)], [(k^2 + 1)/(2*k), (k^2 - 1)/(2*k)], [2*k/(1 + k^2), (1 - k^2)/(1 + k^2)]];
  for (j = 1, 3,
    my(nm = P[j][1], F = P[j][2], AA = P[j][3], BB = P[j][4], V = P[j][5], rr = Pm[j][1], ss = Pm[j][2], zp, wp, kk, mm);
    ok = (substvec(AA, [x, y], [x, rr/x]) == ss^2) && (F == AA*z^2 + BB);
    zp = (substvec(BB, [y], [rr/x]) - mu^2) / (2*ss*mu);
    wp = ss*zp + mu;
    ok = ok && (substvec(F, [y, z], [rr/x, zp]) == wp^2);
    \\ Diophantus' answer: on V, and the parameters (k, mu) that give it (with his x)
    pt(nm, [F - w^2], [x, y, z, w], concat(V, [rt(substvec(F, [x, y, z], V))]), [[], []]);
    kk = [r0 | r0 <- nfroots(, numerator(rr - V[1]*V[2])), r0 > 0];
    mm = vector(#kk, i, my(s1 = substvec(ss, [k], [kk[i]])); [kk[i], s1, rt(substvec(F, [x, y, z], V)) - s1*V[3]]);
    printf("%-9s A = %s is a square on x y = %s; z, w from the lines w = s z + mu: %s; his answer: (k, s, mu) = %s\n",
           nm, AA, rr, if (ok, "ok", "FAIL"), mm);
    if (!ok, nfail++));
  \\ the three are one threefold over Q(zeta_8): 6.20 is 6.19 with w -> i w, and x -> l x etc.
  \\ with l^2 = -i (l = zeta_8^3) maps 6.18 to i times 6.19
  f = Mod(t, polcyclo(8, t));
  ok = (P[3][2] == -P[2][2]) &&
       (substvec(P[1][2], [x, y, z], [f^3*x, f^3*y, f^3*z]) == f^2 * P[2][2]);
  printf("6.18-20  6.20 = -(6.19); x -> zeta^3 x etc. maps 6.18 to zeta^2 (6.19), zeta = zeta_8: %s\n",
         if (ok, "ok", "FAIL"));
  if (!ok, nfail++);
  \\ the reciprocals of the sides: a quartic double solid
  ok = vector(3, j, simplify(substvec(P[j][2], [x, y, z], [1/x, 1/y, 1/z]) * x^2*y^2*z^2));
  printf("6.18-20  with x, y, z -> 1/x, 1/y, 1/z (times x^2 y^2 z^2): %s\n", ok);
  if (ok != [1 + x^2*y^2 + y^2*z^2 + z^2*x^2, 1 - x^2*y^2 - y^2*z^2 - z^2*x^2, -1 + x^2*y^2 + y^2*z^2 + z^2*x^2], nfail++);
  \\ Brauer class of the conic w^2 = A z^2 + B over Qbar(x, y), for 6.18: alpha = (x^2 y^2 + 1, x^2 + y^2).
  \\ Over Q(i) it ramifies along the four (1,1)-curves G1: y = i/x, G2: y = -i/x, G3: x = i y, G4: x = -i y,
  \\ with residues B|G1, B|G2, A|G3, A|G4. An unramified class on the threefold would come from a class with
  \\ residue r_j or 1 on each G_j (J = set of j with r_j); at every point the residues' valuations must add up
  \\ to an even number. Points where r_j has odd valuation:
  Kq = nfinit(yK^2 + 1); Ii = Mod(yK, yK^2 + 1);
  comps = [[t, Ii/t], [t, -Ii/t], [Ii*t, t], [-Ii*t, t]];
  odd = vector(4, j, my(rj = if (j <= 2, substvec(x^2 + y^2, [x, y], comps[j]), substvec(x^2*y^2 + 1, [x, y], comps[j])),
                        fa = concat(nffactor(Kq, numerator(rj))[, 1]~, nffactor(Kq, denominator(rj))[, 1]~), L = List());
    foreach(fa, h, if (poldegree(h) == 1 && (valuation(numerator(rj), h) - valuation(denominator(rj), h)) % 2,
                        listput(L, apply(c0 -> simplify(lift(Mod(c0, yK^2 + 1))), substvec(comps[j], [t], [-polcoef(h, 0)/polcoef(h, 1)])))));
    if ((poldegree(denominator(rj)) - poldegree(numerator(rj))) % 2, error("odd at infinity"));
    Set(Vec(L)));
  pts = Set(concat(odd));
  M = matrix(#pts, 4, i, j, Mod(setsearch(odd[j], pts[i]) > 0, 2));
  ker = matker(M);
  printf("6.18     odd points of the residues r_1..r_4: %s points, each on two of the G_j; admissible J: %s\n",
         #pts, if (#ker == 1 && lift(ker[, 1]) == [1, 1, 1, 1]~, "only {} and {1,2,3,4} (= alpha), so no unramified class", "OTHER"));
  if (!(#ker == 1 && lift(ker[, 1]) == [1, 1, 1, 1]~), nfail++);
  \\ Intermediate Jacobian (note, Prop. 7 (d)). The curves G1, G2 meet at (0, oo), (oo, 0) and G3, G4 at
  \\ (0, 0), (oo, oo): the four points over the nodes of V. In local coordinates there (removing even powers
  \\ of the coordinates, which are squares) one of A, B has multiplicity 2 and the other 0, so on the blowup
  \\ the exceptional curve has v(A), v(B) even and is not in the discriminant. The eight odd points become
  \\ the nodes of the discriminant Delta' on the blown-up surface S'; each G_j carries four of them.
  my(ev = [[[x, y], 1], [[x, 1/y], y^2], [[1/x, y], x^2], [[1/x, 1/y], x^2*y^2]], mlt, cnt, pa, pat, ge, jj, anti);
  mlt = vector(4, j, [valuation(substvec(simplify(substvec(F0, [x, y], ev[j][1]) * ev[j][2]), [x, y], [tt*x, tt*y]), tt)
                      | F0 <- [x^2*y^2 + 1, x^2 + y^2]]);
  ok = (mlt == [[0, 2], [2, 0], [2, 0], [0, 2]]);
  printf("6.18     multiplicities of (A, B) at (0,0), (0,oo), (oo,0), (oo,oo): %s, all even: %s\n", mlt, if (ok, "ok", "FAIL"));
  if (!ok, nfail++);
  \\ (7.4.2) of Prokhorov's survey: every splitting Delta' = D1 + D2 has #(D1 meet D2) >= 4 (only odd points
  \\ remain as intersections); arithmetic genera p_a(Delta') = 8 - 4 + 1 and p_a(Delta~') = 4 g(E) - 4 + 1 + 8
  cnt = vecmin(vector(7, J, my(b = binary(J + 16)[2..5]); sum(i = 1, #pts, (lift(M[i, ]) * b~) % 2)));
  ge = vector(4, j, #odd[j] / 2 - 1);
  pa = #pts - 4 + 1; pat = vecsum(ge) - 4 + 1 + #pts;
  ok = (vector(4, j, #odd[j]) == [4, 4, 4, 4]) && (cnt == 4) && (pa == 5) && (pat == 9);
  printf("6.18     odd points per curve %s, double covers of genus %s; min #(D1 meet D2) = %s; p_a(Delta') = %s, p_a(Delta~') = %s: %s\n",
         vector(4, j, #odd[j]), ge, cnt, pa, pat, if (ok, "ok", "FAIL"));
  if (!ok, nfail++);
  \\ the double covers E_j: v^2 = residue, up to squares
  jj = vector(4, j, my(rj = liftall(if (j <= 2, substvec(x^2 + y^2, [x, y], comps[j]), substvec(x^2*y^2 + 1, [x, y], comps[j]))), F0);
                    F0 = factor(numerator(rj) * denominator(rj));
                    ellinit(ellfromeqn(v^2 - factorback(F0[, 1], F0[, 2] % 2))).j);
  printf("6.18     j-invariants of the four double covers E_j: %s\n", jj);
  if (jj != [1728, 1728, 1728, 1728], nfail++);
  \\ Delta' ~ -2K(S'), so its canonical map is the anticanonical map of S', given by the (2,2)-forms vanishing
  \\ at the four points: (x, x y^2, y, x^2 y, x y). Its image is u0 u1 = u4^2 = u2 u3, and A B is the quadric
  \\ u0^2 + u1^2 + u2^2 + u3^2: the canonical model of Delta' is a complete intersection of three quadrics
  \\ in P^4 (arithmetica-arabic.sing, Part 5)
  anti = [x, x*y^2, y, x^2*y, x*y];
  ok = (anti[1]*anti[2] == anti[5]^2) && (anti[3]*anti[4] == anti[5]^2) &&
       ((x^2*y^2 + 1)*(x^2 + y^2) == anti[1]^2 + anti[2]^2 + anti[3]^2 + anti[4]^2);
  printf("6.18     anticanonical map (x, x y^2, y, x^2 y, x y): u0 u1 = u4^2 = u2 u3 and A B = u0^2 + u1^2 + u2^2 + u3^2: %s\n",
         if (ok, "ok", "FAIL"));
  if (!ok, nfail++);
  \\ 6.21: two squares x^2, y^2 with x^4 + x^2 + y^2 = z^2 and y^4 + x^2 + y^2 = w^2.
  pt("6.21", [x^4 + x^2 + y^2 - z^2, y^4 + x^2 + y^2 - w^2], [x, y, z, w], [1/16, 1/2, 129/256, 9/16], [[], []]);
  \\ his curve: y = 1/2 makes x^4 + x^2 + 1/4 = (x^2 + 1/2)^2, and w^2 = x^2 + 5/16 is a conic
  ok = (x^4 + x^2 + 1/4 == (x^2 + 1/2)^2) && (subst(x^2 + 1/4 + 1/16 - (x + 1/2)^2, x, 1/16) == 0);
  printf("6.21     y = 1/2: x^4 + x^2 + y^2 = (x^2 + 1/2)^2, and w^2 = x^2 + 5/16 with w = x + 1/2 gives x = 1/16: %s\n",
         if (ok, "ok", "FAIL"));
  if (!ok, nfail++);
  \\ the elliptic fibration lam = y/x: y = lam x, z = x z1, w = x w1 gives z1^2 = x^2 + c, w1^2 = lam^4 x^2 + c
  \\ with c = 1 + lam^2; with m = z1 - x this is the plane quartic Y^2 = lam^4 (m^2 - c)^2 + 4 c m^2, Y = 2 m w1,
  \\ which has the rational points at infinity Y = +-lam^2 m^2
  g = 1 + lam^2;
  ok = (substvec(x^4 + x^2 + y^2, [y], [lam*x]) == x^2*(x^2 + g)) && (substvec(y^4 + x^2 + y^2, [y], [lam*x]) == x^2*(lam^4*x^2 + g));
  ok = ok && (simplify(substvec(4*m^2*(lam^4*x^2 + g), [x], [(g/m - m)/2])) == lam^4*(m^2 - g)^2 + 4*g*m^2);
  printf("6.21     y = lam x: genus-1 fibres z1^2 = x^2 + c, w1^2 = lam^4 x^2 + c; plane model Y^2 = lam^4 (m^2 - c)^2 + 4 c m^2: %s\n",
         if (ok, "ok", "FAIL"));
  if (!ok, nfail++);
  \\ its Jacobian (Artin-Tate-Villegas, ellfromeqn), isomorphic to the fibre since there is a rational point
  a = ellfromeqn(subst(subst(Y^2 - (lam^4*(m^2 - g)^2 + 4*g*m^2), Y, y), m, x));
  E = ellinit(a);
  printf("6.21     Jacobian: %s\n", a);
  printf("6.21     isomorphic over Q(lam) to Y^2 = X (X + c) (X + c lam^4) (c4, c6 ratios %s, %s = 2^4, 2^6)\n",
         E.c4 / ellinit([0, g*(1 + lam^4), 0, g^2*lam^4, 0]).c4, E.c6 / ellinit([0, g*(1 + lam^4), 0, g^2*lam^4, 0]).c6);
  \\ minimal Weierstrass fibration over P^1: a_i of degree <= i N; v(disc) < 12 at every place; chi = N
  N = vecmax(vector(5, i, if (a[i] == 0, 0, ceil(poldegree(a[i], lam) / [1, 2, 3, 4, 6][i]))));
  D = E.disc;
  vv = [[h, valuation(E.c4, h), valuation(E.c6, h), valuation(D, h)] | h <- factor(D)[, 1]~];
  vv = concat(vv, [["oo", 4*N - poldegree(E.c4, lam), 6*N - poldegree(E.c6, lam), 12*N - poldegree(D, lam)]]);
  tot = vecsum([w0[4] * if (type(w0[1]) == "t_POL", poldegree(w0[1]), 1) | w0 <- vv]);
  printf("6.21     N = %s; places [p, v(c4), v(c6), v(disc)]: %s\n", N, vv);
  ok = (vecmax([w0[4] | w0 <- vv]) < 12) && (tot == 12*N);
  printf("6.21     every v(disc) < 12, so minimal; sum of the Euler numbers %s = 12 chi, chi = %s  %s\n", tot, tot/12,
         if (ok, "ok", "FAIL"));
  if (!ok || N != 3, nfail++);
  \\ Diophantus' curve y = 1/2, z = x^2 + 1/2, w^2 = x^2 + 5/16 meets the fibre lam in x = 1/(2 lam), and
  \\ w is rational iff 4 + 5 lam^2 is a square: lam = 4 k/(5 - k^2), so it is a section over the k-line
  my(lk = 4*k/(5 - k^2), xk, zk, wk, mk, Yk, q0, Cq, Ew, Pw);
  xk = 1/(2*lk); zk = xk^2 + 1/2; wk = (2 + k*lk)/(4*lk);
  ok = (wk^2 == xk^2 + 5/16) && (xk^4 + xk^2 + 1/4 == zk^2);
  mk = zk/xk - xk; Yk = 2*mk*(wk/xk);
  ok = ok && (simplify(Yk^2 - substvec(lam^4*(m^2 - g)^2 + 4*g*m^2, [lam, m], [lk, mk])) == 0);
  printf("6.21     his curve is a bisection: lam = 4k/(5 - k^2), x = 1/(2 lam), w = (2 + k lam)/(4 lam), on S: %s; k = 2 gives lam = %s, (m, Y) = %s\n",
         if (ok, "ok", "FAIL"), subst(lk, k, 2), [subst(mk, k, 2), subst(Yk, k, 2)]);
  if (!ok, nfail++);
  \\ the quartic Y^2 = lam^4 m^4 + C m^2 + q0^2 (C = 2 c (2 - lam^4), q0 = c lam^2) has the points m = 0, Y = +-q0;
  \\ Washington, Elliptic Curves, 2nd ed., section 2.5: X = 2 q0 (Y + q0)/m^2, Y' = (4 q0^2 (Y + q0) + 2 q0 C m^2)/m^3 maps it to
  \\ Y'^2 = X^3 + C X^2 - 4 q0^2 lam^4 X - 4 C q0^2 lam^4 = (X + C) (X - 2 c lam^4) (X + 2 c lam^4)
  q0 = g*lam^2; Cq = 2*g*(2 - lam^4);
  ok = (Cq == polcoef(lam^4*(m^2 - g)^2 + 4*g*m^2, 2, m)) && (q0^2 == polcoef(lam^4*(m^2 - g)^2 + 4*g*m^2, 0, m));
  Ew = ellinit(subst([0, Cq, 0, -4*q0^2*lam^4, -4*Cq*q0^2*lam^4], lam, 8));
  Pw = [2*q0*(144 + q0)/8^2, (4*q0^2*(144 + q0) + 2*q0*Cq*8^2)/8^3];
  Pw = subst(Pw, lam, 8);
  ok = ok && ellisoncurve(Ew, Pw) && (ellorder(Ew, Pw) == 0) && (Ew.j == subst(E.j, lam, 8));
  printf("6.21     lam = 8: his point is %s on %s (j agrees), of infinite order (height %.4f): %s\n",
         Pw, Ew[1..5], ellheight(Ew, Pw), if (ok, "ok", "FAIL"));
  if (!ok, nfail++);
}

print("\n== Part G: the rest of Book 6 and Book 7, parametrizations and Diophantus' answers");
\\ 6.1-3: a cube x^3 and a square y^2 with x = m y; x^6 +- y^4 = +- z^2 is a conic in (y, W = z/y^2)
{
  my(Y = 2*q/(m^6 - q^2));
chk("6.1", [x - m*y, x^6 + y^4 - z^2], X3, [q],
    [m*Y, Y, (1 + q*Y)*Y^2], [(z/y^2 - 1)/y]);
}
{
  my(Y = (q + 1/q)/(2*m^3));
chk("6.2", [x - m*y, x^6 - y^4 - z^2], X3, [q],
    [m*Y, Y, (1/q - q)/2*Y^2], [m^3*y - z/y^2]);
}
{
  my(Y = -2*q/(q^2 + m^6));
chk("6.3", [x - m*y, y^4 - x^6 - z^2], X3, [q],
    [m*Y, Y, (1 + q*Y)*Y^2], [(z/y^2 - 1)/y]);
}
\\ 6.4: x = m y, x^3 y^2 + x^6 = z^2: W^2 = m^6 y^2 + m^3 y, W = z/y^2, through (0, 0)
{
  my(Y = m^3/(q^2 - m^6));
chk("6.4", [x - m*y, x^3*y^2 + x^6 - z^2], X3, [q],
    [m*Y, Y, q*Y^3], [z/y^3]);
}
\\ 6.5-7: equal sides x = y; W = z/x^2
chk("6.5", [x^5 + x^4 - z^2], [x, z], [q], [q^2 - 1, q*(q^2 - 1)^2], [z/x^2]);
chk("6.6", [x^5 - x^6 - z^2], [x, z], [q], [1/(q^2 + 1), q/(q^2 + 1)^3], [z/x^3]);
chk("6.7", [x^5 - x^4 - z^2], [x, z], [q], [q^2 + 1, q*(q^2 + 1)^2], [z/x^2]);
\\ 6.8-10: the product x^3 y^2 must be a square s^2 (so x = u^2, s = u^3 y), and s^2 +- s = t^2
\\ (resp. s - s^2 = t^2) is a conic through (0, 0): t = q s
{
  my(S8 = 1/(q^2 - 1), S9 = 1/(1 - q^2), S10 = 1/(1 + q^2));
  chk("6.8", [x^3*y^2 - s^2, s^2 + s - t^2], [x, y, s, t], [u, q], [u^2, S8/u^3, S8, q*S8], [s/(x*y), t/s]);
  chk("6.9", [x^3*y^2 - s^2, s^2 - s - t^2], [x, y, s, t], [u, q], [u^2, S9/u^3, S9, q*S9], [s/(x*y), t/s]);
  chk("6.10", [x^3*y^2 - s^2, s - s^2 - t^2], [x, y, s, t], [u, q], [u^2, S10/u^3, S10, q*S10], [s/(x*y), t/s]);
}
\\ 6.12-14: two squares x^2 > y^2. The first condition involves y only: y^2 +- 1 or 1 - y^2 is a square
\\ (Z = y z/x); the second is a conic in (x, V = w y) with a rational point
{
  my(Y, Zc, V, Xx);
  Y = (1/k - k)/2; Zc = (1/k + k)/2; Xx = 2*q*Y^2/(1 - q^2); V = Y^2 + q*Xx;
  chk("6.12", [x^2 + x^2/y^2 - z^2, y^2 + x^2/y^2 - w^2], X4, [k, q], [Xx, Y, Zc*Xx/Y, V/Y],
      [y*z/x - y, (w*y - y^2)/x]);
  Y = (k + 1/k)/2; Zc = (1/k - k)/2; Xx = -2*q*Y^2/(1 + q^2); V = Y^2 + q*Xx;
  chk("6.13", [x^2 - x^2/y^2 - z^2, y^2 - x^2/y^2 - w^2], X4, [k, q], [Xx, Y, Zc*Xx/Y, V/Y],
      [y - y*z/x, (w*y - y^2)/x]);
  Y = -2*k/(1 + k^2); Zc = 1 + k*Y; Xx = (q + Y^4/q)/2; V = (Y^4/q - q)/2;
  chk("6.14", [x^2/y^2 - x^2 - z^2, x^2/y^2 - y^2 - w^2], X4, [k, q], [Xx, Y, Zc*Xx/Y, V/Y],
      [(y*z/x - 1)/y, x - w*y]);
}
\\ 6.15-16: the second condition is automatic (y^2 + (x^2 - y^2) = x^2, resp. x^2 - (x^2 - y^2) = y^2);
\\ the first is the cone 2 x^2 - y^2 = z^2, resp. 2 y^2 - x^2 = z^2, over a conic with the point (1, 1)
{
  my(hh = -2*(1 + k)/(1 + k^2));
  chk("6.15", [2*x^2 - y^2 - z^2], X3, [s, k], [s, s*(1 + hh), s*(1 + k*hh)], [x, (z - x)/(y - x)]);
  chk("6.16", [2*y^2 - x^2 - z^2], X3, [s, k], [s*(1 + hh), s, s*(1 + k*hh)], [y, (z - y)/(x - y)]);
}
\\ 6.22: x^2 + y^2 = z^2, x^2 y^2 = u^3; weights (3, 3, 3, 4), mu = u/x; X = x/y on X^2 + 1 = Z^2
{
  my(Xc0 = (1/k - k)/2, Zc0 = (1/k + k)/2);
  chk("6.22", [x^2 + y^2 - z^2, x^2*y^2 - u^3], [x, y, z, u], [k, mu],
      [Xc0^2*mu^3, Xc0*mu^3, Zc0*Xc0*mu^3, Xc0^2*mu^4], [(z - x)/y, u/x]);
}
\\ 6.23: a^2/x^2 + a^2/y^2 = z^2, x^2 + y^2 + a^2 = w^2; with s = x y z/a: x^2 + y^2 = s^2, s^2 + a^2 = w^2
{
  my(S = (a^2/k - k)/2, W = (a^2/k + k)/2, Xx, Yy);
  Xx = S*(1 - q^2)/(1 + q^2); Yy = S*2*q/(1 + q^2);
  chk("6.23", [a^2/x^2 + a^2/y^2 - z^2, x^2 + y^2 + a^2 - w^2], X4, [k, q], [Xx, Yy, a*S/(Xx*Yy), W],
      [w - x*y*z/a, y/(x + x*y*z/a)]);
}
\\ 7.1: three cubes with x = m y, y = m z, x^3 y^3 z^3 = s^2: z = q^2/m, x y z = q^6
chk("7.1", [x - m*y, y - m*z, x^3*y^3*z^3 - s^2], [x, y, z, s], [q], [m*q^2, q^2, q^2/m, q^9], [s/y^4]);
\\ 7.2: three cubes that are squares, x^6 y^6 z^6 = w^4: two toric components (x y z)^3 = +- w^2
chk("7.2", [x^6*y^6*z^6 - w^4], X4, [x, y, q], [x, y, q^2/(x*y), q^3], [x, y, w/(x*y*z)]);
\\ 7.3: w^4 = x^3 + y^3 + z^3; weights (3; 4, 4, 4); the weight-0 variety is a graph
{
  my(Wg = al^3 + be^3 + 1);
chk("7.3", [w^4 - x^3 - y^3 - z^3], [x, y, z, w], [al, be, mu],
    [al*Wg*mu^4, be*Wg*mu^4, Wg*mu^4, Wg*mu^3], [x/z, y/z, z/w]);
}
\\ 7.4: w^6 = x^2 + y^2 + z^2; weights (1; 3, 3, 3); weight-0 variety V^2 = X^2 + Y^2 + 1 (V = w^3/z)
{
  my(hh = 2/(al^2 + be^2 - 1), Zz);
  Zz = mu^3/(1 + hh);
  chk("7.4", [w^6 - x^2 - y^2 - z^2], [x, y, z, w], [al, be, mu], [al*hh*Zz, be*hh*Zz, Zz, mu],
      [x/z/(w^3/z - 1), y/z/(w^3/z - 1), w]);
}
\\ 7.5: x^9 (y^3 + z^2) = s^2: y^3 + z^2 = x r^2 with r = s/x^5, so x is a function of (y, z, r)
{
  my(Xx = (y^3 + z^2)/r^2);
chk("7.5", [x^9*y^3 + x^9*z^2 - s^2], [x, y, z, s], [y, z, r],
    [Xx, y, z, Xx^5*r], [y, z, s/x^5]);
}
\\ 7.6: x^2 + y^2 = z^2, x^2 y^2 = m (x^2 + y^2); rational points only if m = c^2 is a square
\\ (diorismos), and then (c/x)^2 + (c/y)^2 = 1
{
  my(U = (1 - q^2)/(1 + q^2), V = 2*q/(1 + q^2));
  chk("7.6", [x^2 + y^2 - z^2, x^2*y^2 - c^2*(x^2 + y^2)], X3, [q], [c/U, c/V, c^2/(U*V*c)],
      [(c/y)/(1 + c/x)]);
}
\\ 7.7: x + y = p^2, y + z = q^2, z + x = r^2, x + y + z = w^6, so p^2 + q^2 + r^2 = 2 w^6;
\\ weight-0 variety P^2 + Q^2 + 1 = 2 V^2 (V = w^3/r), lines through (1, 0, 1)
{
  my(hh = (4 - 2*al)/(al^2 + be^2 - 2), R, P1, Q1);
  R = mu^3/(1 + hh); P1 = (1 + al*hh)*R; Q1 = be*hh*R;
  chk("7.7", [x + y - p^2, y + z - q^2, z + x - r^2, x + y + z - w^6], [x, y, z, p, q, r, w], [al, be, mu],
      [(P1^2 + R^2 - Q1^2)/2, (P1^2 + Q1^2 - R^2)/2, (Q1^2 + R^2 - P1^2)/2, P1, Q1, R, mu],
      [(p/r - 1)/(w^3/r - 1), (q/r)/(w^3/r - 1), w]);
}
\\ 7.8-10: a square x^6 with x^6 + y, x^6 + 2y (resp. -, and +-) squares; Z = z/x^3, W = w/x^3, y = (Z^2 - 1) x^6
{
  my(F8, F9, F10);
  F8 = ZWone(1, 2); F9 = ZWone(-1, -2); F10 = ZWone(1, -1);
  chk("7.8", [x^6 + y - z^2, x^6 + 2*y - w^2], X4, [x, k], [x, (F8[1]^2 - 1)*x^6, F8[1]*x^3, F8[2]*x^3],
      [x, (w/x^3 - 1)/(z/x^3 - 1)]);
  chk("7.9", [x^6 - y - z^2, x^6 - 2*y - w^2], X4, [x, k], [x, (1 - F9[1]^2)*x^6, F9[1]*x^3, F9[2]*x^3],
      [x, (w/x^3 - 1)/(z/x^3 - 1)]);
  chk("7.10", [x^6 + y - z^2, x^6 - y - w^2], X4, [x, k], [x, (F10[1]^2 - 1)*x^6, F10[1]*x^3, F10[2]*x^3],
      [x, (w/x^3 - 1)/(z/x^3 - 1)]);
}
\\ 7.11-12: divide a^2 = x + y; conics
{
  my(W = (a^2/q - q)/2);
chk("7.11", [x + y - a^2, a^2 + x - z^2, a^2 - y - w^2], X4, [q],
    [W^2, a^2 - W^2, (a^2/q + q)/2, W], [z - w]);
}
{
  my(Zz = a*(1 - q^2)/(1 + q^2), W = 2*a*q/(1 + q^2));
chk("7.12", [x + y - a^2, a^2 - x - z^2, a^2 - y - w^2], X4, [q],
    [W^2, Zz^2, Zz, W], [w/(a + z)]);
}
\\ 7.13-15: quadrics p^2 + q^2 + r^2 = 4 a^2, = 2 a^2, and r^2 + s^2 - p^2 - q^2 = a^2
{
  my(S2 = al^2 + be^2, P, Q, R, hh);
  P = 2*a*(S2 - 1)/(S2 + 1); Q = 4*a*al/(S2 + 1); R = 4*a*be/(S2 + 1);
  chk("7.13", [x + y + z - a^2, a^2 + x - p^2, a^2 + y - q^2, a^2 + z - r^2], [x, y, z, p, q, r], [al, be],
      [P^2 - a^2, Q^2 - a^2, R^2 - a^2, P, Q, R], [q/(2*a - p), r/(2*a - p)]);
  hh = -2*a*(1 + al)/(1 + al^2 + be^2); P = a + hh; Q = a + al*hh; R = be*hh;
  chk("7.14", [x + y + z - a^2, a^2 - x - p^2, a^2 - y - q^2, a^2 - z - r^2], [x, y, z, p, q, r], [al, be],
      [a^2 - P^2, a^2 - Q^2, a^2 - R^2, P, Q, R], [(q - a)/(p - a), r/(p - a)]);
  hh = -2*a/(1 + ga^2 - al^2 - be^2);
  chk("7.15", [w + x + y + z - a^2, a^2 - w - p^2, a^2 - x - q^2, a^2 + y - r^2, a^2 + z - s^2],
      [w, x, y, z, p, q, r, s], [al, be, ga],
      [a^2 - (al*hh)^2, a^2 - (be*hh)^2, (a + hh)^2 - a^2, (ga*hh)^2 - a^2, al*hh, be*hh, a + hh, ga*hh],
      [p/(r - a), q/(r - a), s/(r - a)]);
}
\\ 7.16: squares x^2 : y^2 :: y^2 : z^2 (x z = y^2), y^2 - x^2 = p^2, z^2 - y^2 = q^2. The second
\\ condition follows from the first (Diophantus' remark): q = +- y p / x. Component q = y p/x:
{
  my(rho = (k + 1/k)/2, P = (k - 1/k)/2);
  chk("7.16", [x*z - y^2, y^2 - x^2 - p^2, z^2 - y^2 - q^2, q*x - y*p], [x, y, z, p, q], [t, k],
      [t, t*rho, t*rho^2, t*P, t*rho*P], [x, (y + p)/x]);
}
\\ 7.17: w^2 : x^2 :: y^2 : z^2 (w z = x y), w^2 + x^2 + y^2 + z^2 = s^2. With w = c, x = d, y = b c,
\\ z = b d: (1 + b^2)(c^2 + d^2) = s^2 = A^2 + B^2, A = c - b d, B = d + b c
{
  my(A = lm*(1 - e^2), B = lm*2*e, C, D);
  C = (A + b*B)/(1 + b^2); D = (B - b*A)/(1 + b^2);
  chk("7.17", [w*z - x*y, w^2 + x^2 + y^2 + z^2 - s^2], [w, x, y, z, s], [b, e, lm],
      [C, D, b*C, b*D, lm*(1 + e^2)],
      [y/w, (x + y)/(w - x*y/w + s), s/(1 + ((x + y)/(w - x*y/w + s))^2)]);
}
\\ 7.18: four squares w^2 : x^2 :: y^2 : z^2, with x^2 - w^2, y^2 - x^2, z^2 - y^2 squares. With
\\ w = c, x = d, y = b c, z = b d the third condition follows from the first: r = +- b p. Component r = b p:
{
  my(D = (e + 1/e)/2, Bb, Q);
  Bb = D*(f + 1/f)/2; Q = D*(1/f - f)/2;
  chk("7.18", [w*z - x*y, x^2 - w^2 - p^2, y^2 - x^2 - q^2, z^2 - y^2 - r^2, r*w - y*p],
      [w, x, y, z, p, q, r], [c, e, f],
      [c, c*D, Bb*c, Bb*c*D, c*(1/e - e)/2, c*Q, Bb*c*(1/e - e)/2], [w, (x - p)/w, (y - q)/x]);
}
print("-- Diophantus' answers (sides), and the parameters above that give them");
dio("6.1", [x - m*y, x^6 + y^4 - z^2], X3, [1/3, 1/6, rt((1/3)^6 + (1/6)^4)], [(z/y^2 - 1)/y], [[m], [2]]);
dio("6.2", [x - m*y, x^6 - y^4 - z^2], X3, [5/12, 5/24, rt((5/12)^6 - (5/24)^4)], [m^3*y - z/y^2], [[m], [2]]);
dio("6.3", [x - m*y, y^4 - x^6 - z^2], X3, [1/5, 1/10, rt((1/10)^4 - (1/5)^6)], [(z/y^2 - 1)/y], [[m], [2]]);
{
dio("6.4", [x - m*y, x^3*y^2 + x^6 - z^2], X3, [625/251, 125/251, rt((625/251)^3*(125/251)^2 + (625/251)^6)],
    [z/y^3], [[m], [5]]);
}
dio("6.5", [x^5 + x^4 - z^2], [x, z], [3, 18], [z/x^2]);
dio("6.6", [x^5 - x^6 - z^2], [x, z], [1/2, 1/8], [z/x^3]);
dio("6.7", [x^5 - x^4 - z^2], [x, z], [2, 4], [z/x^2]);
dio("6.8", [x^3*y^2 - s^2, s^2 + s - t^2], [x, y, s, t], [4, 2/9, 16/9, 20/9], [s/(x*y), t/s]);
dio("6.9", [x^3*y^2 - s^2, s^2 - s - t^2], [x, y, s, t], [4, 8/15, 64/15, 56/15], [s/(x*y), t/s]);
dio("6.10", [x^3*y^2 - s^2, s - s^2 - t^2], [x, y, s, t], [4, 1/10, 4/5, 2/5], [s/(x*y), t/s]);
dio("6.12", [x^2 + x^2/y^2 - z^2, y^2 + x^2/y^2 - w^2], X4, [108/25, 12/5, 117/25, 3], [y*z/x - y, (w*y - y^2)/x]);
dio("6.13", [x^2 - x^2/y^2 - z^2, y^2 - x^2/y^2 - w^2], X4, [20/9, 5/3, 16/9, 1], [y - y*z/x, (w*y - y^2)/x]);
\\ his first solution of 6.13 divides the smaller square by the greater: x^2 - y^2/x^2, y^2 - y^2/x^2
dio("6.13'", [x^2 - y^2/x^2 - z^2, y^2 - y^2/x^2 - w^2], X4, [5/4, 15/16, 1, 9/16], []);
dio("6.14", [x^2/y^2 - x^2 - z^2, x^2/y^2 - y^2 - w^2], X4, [116/125, 4/5, 87/125, 21/25], [(y*z/x - 1)/y, x - w*y]);
dio("6.15", [2*x^2 - y^2 - z^2], X3, [5/2, 1/2, 7/2], [x, (z - x)/(y - x)]);
dio("6.16", [2*y^2 - x^2 - z^2], X3, [7/2, 5/2, 1/2], [y, (z - y)/(x - y)]);
dio("6.22", [x^2 + y^2 - z^2, x^2*y^2 - u^3], [x, y, z, u], [4/3, 16/9, 20/9, 16/9], [(z - x)/y, u/x]);
dio("6.22'", [x^2 + y^2 - z^2, x^2*y^2 - u^3], [x, y, z, u], [1/6, 2/9, 5/18, 1/9], [(z - x)/y, u/x]);
{
dio("6.23", [a^2/x^2 + a^2/y^2 - z^2, x^2 + y^2 + a^2 - w^2], X4, [16/5, 12/5, 25/16, 5],
    [w - x*y*z/a, y/(x + x*y*z/a)], [[a], [3]]);
}
dio("7.1", [x - m*y, y - m*z, x^3*y^3*z^3 - s^2], [x, y, z, s], [8, 4, 2, 512], [s/y^4], [[m], [2]]);
dio("7.2", [x^6*y^6*z^6 - w^4], X4, [1/2, 2, 4, 8], [x, y, w/(x*y*z)]);
dio("7.3", [w^4 - x^3 - y^3 - z^3], [x, y, z, w], [73, 146, 292, 73], [x/z, y/z, z/w]);
dio("7.4", [w^6 - x^2 - y^2 - z^2], [x, y, z, w], [49/9, 98/9, 98/27, 7/3], [x/z/(w^3/z - 1), y/z/(w^3/z - 1), w]);
dio("7.5", [x^9*y^3 + x^9*z^2 - s^2], [x, y, z, s], [2, 7, 7, 448], [y, z, s/x^5]);
dio("7.6", [x^2 + y^2 - z^2, x^2*y^2 - c^2*(x^2 + y^2)], X3, [5, 15/4, 25/4], [(c/y)/(1 + c/x)], [[c], [3]]);
{
dio("7.7", [x + y - p^2, y + z - q^2, z + x - r^2, x + y + z - w^6], [x, y, z, p, q, r, w],
    [15558480, 62233920, 7973721, 8820, 8379, 4851, 21], [(p/r - 1)/(w^3/r - 1), (q/r)/(w^3/r - 1), w]);
}
{
dio("7.7'", [x + y - p^2, y + z - q^2, z + x - r^2, x + y + z - w^6], [x, y, z, p, q, r, w],
    [20480/441, 5120/441, 2624/441, 160/21, 88/21, 152/21, 2], [(p/r - 1)/(w^3/r - 1), (q/r)/(w^3/r - 1), w]);
}
dio("7.8", [x^6 + y - z^2, x^6 + 2*y - w^2], X4, [2, 1536, 40, 56], [x, (w/x^3 - 1)/(z/x^3 - 1)]);
dio("7.9", [x^6 - y - z^2, x^6 - 2*y - w^2], X4, [2, 1536/49, 40/7, 8/7], [x, (w/x^3 - 1)/(z/x^3 - 1)]);
dio("7.10", [x^6 + y - z^2, x^6 - y - w^2], X4, [2, 1536/25, 56/5, 8/5], [x, (w/x^3 - 1)/(z/x^3 - 1)]);
dio("7.11", [x + y - a^2, a^2 + x - z^2, a^2 - y - w^2], X4, [225/16, 175/16, 25/4, 15/4], [z - w], [[a], [5]]);
dio("7.12", [x + y - a^2, a^2 - x - z^2, a^2 - y - w^2], X4, [9, 16, 4, 3], [w/(a + z)], [[a], [5]]);
{
dio("7.13", [x + y + z - a^2, a^2 + x - p^2, a^2 + y - q^2, a^2 + z - r^2], [x, y, z, p, q, r],
    [11, 7199/841, 4575/841, 6, 168/29, 160/29], [q/(2*a - p), r/(2*a - p)], [[a], [5]]);
}
{
dio("7.14", [x + y + z - a^2, a^2 - x - p^2, a^2 - y - q^2, a^2 - z - r^2], [x, y, z, p, q, r],
    [2200/169, 9, 504/169, 45/13, 4, 61/13], [(q - a)/(p - a), r/(p - a)], [[a], [5]]);
}
{
dio("7.15", [w + x + y + z - a^2, a^2 - w - p^2, a^2 - x - q^2, a^2 + y - r^2, a^2 + z - s^2],
    [w, x, y, z, p, q, r, s], [575/144, 1100/144, 625/144, 1300/144, 55/12, 50/12, 65/12, 70/12],
    [p/(r - a), q/(r - a), s/(r - a)], [[a], [5]]);
}
dio("7.16", [x*z - y^2, y^2 - x^2 - p^2, z^2 - y^2 - q^2], [x, y, z, p, q], [1, 5/4, 25/16, 3/4, 15/16], [x, (y + p)/x]);
{
dio("7.17", [w*z - x*y, w^2 + x^2 + y^2 + z^2 - s^2], [w, x, y, z, s], [1, 12/5, 4/3, 16/5, 13/3],
    [y/w, (x + y)/(w - x*y/w + s), s/(1 + ((x + y)/(w - x*y/w + s))^2)]);
}
{
dio("7.18", [w*z - x*y, x^2 - w^2 - p^2, y^2 - x^2 - q^2, z^2 - y^2 - r^2], [w, x, y, z, p, q, r],
    [3, 5, 13, 65/3, 4, 12, 52/3], [w, (x - p)/w, (y - q)/x]);
}
\\ 7.11, remark: with a^2 + y instead of a^2 - y the conditions give z^2 + w^2 = 3 a^2 (x = z^2 - a^2,
\\ y = w^2 - a^2), which has no rational point with a != 0: 3 is not a sum of two rational squares
{
  my(ok = (substvec((a^2 + x) + (a^2 + y), [y], [a^2 - x]) == 3*a^2) && hilbert(-1, 3, 3) == -1);
  printf("7.11    remark: (a^2 + x) + (a^2 + y) = 3 a^2, and the conic z^2 + w^2 = 3 has no rational point (Hilbert symbol (-1,3)_3 = -1): %s\n",
         if (ok, "ok", "FAIL"));
  if (!ok, nfail++);
}

print("\nFailures: ", nfail);
