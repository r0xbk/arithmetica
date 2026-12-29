\\ arithmetica-arabic.gp: checks for the inventory of the four Arabic books of the Arithmetica
\\ (numbering of Christianidis & Oaks). Run: gp -q -s 1G arithmetica-arabic.gp < /dev/null
\\ Output: results/arithmetica-arabic-gp.txt
\\
\\ Part A. Book IV and V.1-6: the parametrizations from the weighted-cone lemma. For each problem:
\\         F(phi) = 0 identically and psi(phi) = id, with the given numbers kept symbolic.
\\ Part B. Diophantus' answers: they satisfy the equations; the parameters (t, s, ...) that give them.
\\ Part C. The determinate problems IV.15, IV.17-22, V.7-12: the points and the diorismoi.
\\ Part D. The curves of VI.11 (elliptic, rank 0) and VI.17 (genus 2).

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

print("== Part A: Book IV and V.1-6, parametrizations and inverses (given numbers symbolic)");
X3 = [x, y, z]; X4 = [x, y, z, w];
\\ IV.1-4: two cubes / two squares; weights (2,2,3) resp. (3,3,2); t = x/y, s = z/y resp. y/z
chk("IV.1", [x^3 + y^3 - z^2], X3, [t, s], [t*s^2/(t^3+1), s^2/(t^3+1), s^3/(t^3+1)], [x/y, z/y]);
chk("IV.2", [x^3 - y^3 - z^2], X3, [t, s], [t*s^2/(t^3-1), s^2/(t^3-1), s^3/(t^3-1)], [x/y, z/y]);
chk("IV.3", [x^2 + y^2 - z^3], X3, [t, s], [t*(t^2+1)*s^3, (t^2+1)*s^3, (t^2+1)*s^2], [x/y, y/z]);
chk("IV.4", [x^2 - y^2 - z^3], X3, [t, s], [t*(t^2-1)*s^3, (t^2-1)*s^3, (t^2-1)*s^2], [x/y, y/z]);
\\ IV.5-9.2: binomial (toric) surfaces
chk("IV.5", [x^2*y^2 - z^3], X3, [t, s], [t, s^3/t, s^2], [x, x*y/z]);
chk("IV.6", [x^3*y^2 - z^2], X3, [q, s], [q^2, s, q^3*s], [z/(x*y), y]);
chk("IV.7", [x^3*y^2 - z^3], X3, [q, s], [s, q^3, q^2*s], [x*y/z, x]);
chk("IV.8-9", [x^3*y^3 - z^2], X3, [q, s], [s, q^2/s, q^3], [z/(x*y), x]);
chk("IV.9.1", [x^3 - z^2*y^3], X3, [q, s], [q^2*s, s, q^3], [z*y/x, y]);
chk("IV.9.2", [x^2 - z^3*y^2], X3, [q, s], [q^3*s, s, q^2], [x/(y*z), y]);
\\ IV.10-13: rational plane cubics, q = z/x
chk("IV.10", [x^3 + m*x^2 - z^2], [x, z], [q], [q^2 - m, q*(q^2 - m)], [z/x]);
chk("IV.11", [x^3 - m*x^2 - z^2], [x, z], [q], [q^2 + m, q*(q^2 + m)], [z/x]);
chk("IV.12", [x^3 + m*x^2 - z^3], [x, z], [q], [m/(q^3-1), q*m/(q^3-1)], [z/x]);
chk("IV.13", [x^3 - m*x^2 - z^3], [x, z], [q], [m/(1-q^3), q*m/(1-q^3)], [z/x]);
\\ IV.14, IV.16: rational curves
chk("IV.14", [a*x - u^3, b*x - v^2], [x, u, v], [q], [a^2*q^6/b^3, a*q^2/b, a*q^3/b], [v/u]);
chk("IV.16", [a*x - u^3, a*y - u], [x, y, u], [s], [a^2*s^3, s, a*s], [y]);
\\ IV.23-24: x^4 +- y^4 = z^3, weights (3,3,4)
chk("IV.23", [x^4 + y^4 - z^3], X3, [t, s], [t*s^3/(t^4+1), s^3/(t^4+1), s^4/(t^4+1)], [x/y, z/y]);
chk("IV.24", [x^4 - y^4 - z^3], X3, [t, s], [t*s^3/(t^4-1), s^3/(t^4-1), s^4/(t^4-1)], [x/y, z/y]);
\\ IV.25-26: cube x^3, square y^2; X = x^3/y^2, W = z/y^2 on a conic; s = y/x
{
  my(Xq, Wq);
  Xq = (q^2 - 1)/(2*q); Wq = (q^2 + 1)/(2*q);                                   \\ W^2 = X^2 + 1
  chk("IV.25", [x^6 + y^4 - z^2], X3, [q, s], [Xq*s^2, Xq*s^3, Wq*Xq^2*s^6], [(z + x^3)/y^2, y/x]);
  Xq = (q^2 + 1)/(2*q); Wq = (q^2 - 1)/(2*q);                                   \\ W^2 = X^2 - 1
  chk("IV.26a", [x^6 - y^4 - z^2], X3, [q, s], [Xq*s^2, Xq*s^3, Wq*Xq^2*s^6], [(z + x^3)/y^2, y/x]);
  Xq = 2*q/(1 + q^2); Wq = (1 - q^2)/(1 + q^2);                                 \\ W^2 = 1 - X^2
  chk("IV.26b", [y^4 - x^6 - z^2], X3, [q, s], [Xq*s^2, Xq*s^3, Wq*Xq^2*s^6],
      [(x^3/y^2)/(1 + z/y^2), y/x]);
  \\ IV.27: x^6 + m y^2 = z^2; X = x^3/y, W = z/y, W^2 = X^2 + m; s = y/x^2
  Xq = (q - m/q)/2; Wq = (q + m/q)/2;
  chk("IV.27", [x^6 + m*y^2 - z^2], X3, [q, s], [Xq*s, Xq^2*s^3, Wq*Xq^2*s^3], [(z + x^3)/y, y/x^2]);
}
\\ IV.28: y^4 + m x^3 = z^2 (square y^2, cube x^3); X = x^3/y^4 = (r^2 - 1)/m, r = z/y^2; s = x/y
{
  my(Xr = (r^2 - 1)/m);
  chk("IV.28", [y^4 + m*x^3 - z^2], X3, [r, s], [s^4/Xr, s^3/Xr, r*s^6/Xr^2], [z/y^2, x/y]);
}
\\ IV.29-31: x^9 +- y^4 = +- z^2; u = x^9/y^4, r = z/y^2; s = y/x^2: x = u s^4, y = u^2 s^9
{
  my(L = [["IV.29", x^9 + y^4 - z^2, r^2 - 1], ["IV.30", x^9 - y^4 - z^2, r^2 + 1],
          ["IV.31", y^4 - x^9 - z^2, 1 - r^2]], uu);
  for (i = 1, #L, uu = L[i][3];
    chk(L[i][1], [L[i][2]], X3, [r, s], [uu*s^4, uu^2*s^9, r*uu^4*s^18], [z/y^2, y/x^2]));
}
\\ IV.32-33: x^9 +- m x^3 y^2 = z^2; p = y/x^3, s = z/x^4: x = s^2/(1 +- m p^2)
{
chk("IV.32", [x^9 + m*x^3*y^2 - z^2], X3, [p, s],
    [s^2/(1+m*p^2), p*s^6/(1+m*p^2)^3, s^9/(1+m*p^2)^4], [y/x^3, z/x^4]);
chk("IV.33", [x^9 - m*x^3*y^2 - z^2], X3, [p, s],
    [s^2/(1-m*p^2), p*s^6/(1-m*p^2)^3, s^9/(1-m*p^2)^4], [y/x^3, z/x^4]);
}
\\ the variations after IV.33: y^4 + m x^3 y^2 = z^2 and y^6 + m x^3 y^2 = z^2
{
  my(Xr = (r^2 - 1)/m);
  chk("IV.33v1", [y^4 + m*x^3*y^2 - z^2], X3, [r, s], [Xr*s^2, Xr*s^3, r*Xr^2*s^6], [z/y^2, y/x]);
  chk("IV.33v2", [y^6 + m*x^3*y^2 - z^2], X3, [r, s], [s^4/Xr, s^3/Xr, r*s^9/Xr^3], [z/y^3, x/y]);
}
\\ IV.34-35, IV.40-44, V.1-6: two conditions with the same two monomials; C is a conic
{
  my(ZW, Xc);
  \\ cube x^3, square y^2, weights (2,3): X = x^3/y^2; s = y/x: x = X s^2, y = X s^3
  ZW = ZWdiff(1, -1); Xc = ZW[1]^2 - 1;                               \\ IV.34: Z^2 = X+1, W^2 = X-1
  chk("IV.34", [x^3 + y^2 - z^2, x^3 - y^2 - w^2], X4, [q, s],
      [Xc*s^2, Xc*s^3, ZW[1]*Xc*s^3, ZW[2]*Xc*s^3], [(z + w)/y, y/x]);
  ZW = ZWone(1, -1); Xc = ZW[1]^2 - 1;                                \\ IV.35: Z^2 = 1+X, W^2 = 1-X
  chk("IV.35", [y^2 + x^3 - z^2, y^2 - x^3 - w^2], X4, [k, s],
      [Xc*s^2, Xc*s^3, ZW[1]*Xc*s^3, ZW[2]*Xc*s^3], [(w - y)/(z - y), y/x]);
  \\ cube x^3, square y^2, with y^4 (weights (4,3)): X = x^3/y^4; s = x/y: y = s^3/X, x = s^4/X
  ZW = ZWone(1, -1); Xc = ZW[1]^2 - 1;
  chk("IV.40", [y^4 + x^3 - z^2, y^4 - x^3 - w^2], X4, [k, s],
      [s^4/Xc, s^3/Xc, ZW[1]*s^6/Xc^2, ZW[2]*s^6/Xc^2], [(w - y^2)/(z - y^2), x/y]);
  ZW = ZWdiff(1, -1); Xc = ZW[1]^2 - 1;
  chk("IV.41", [x^3 + y^4 - z^2, x^3 - y^4 - w^2], X4, [q, s],
      [s^4/Xc, s^3/Xc, ZW[1]*s^6/Xc^2, ZW[2]*s^6/Xc^2], [(z + w)/y^2, x/y]);
  \\ V.1-3: Z^2 = 1 + al X, W^2 = 1 + be X
  my(V13 = [["V.1", m, -n], ["V.2", m, n], ["V.3", -m, -n]], al, be);
  for (i = 1, 3, al = V13[i][2]; be = V13[i][3];
    ZW = ZWone(al, be); Xc = (ZW[1]^2 - 1)/al;
    chk(V13[i][1], [y^4 + al*x^3 - z^2, y^4 + be*x^3 - w^2], X4, [k, s],
        [s^4/Xc, s^3/Xc, ZW[1]*s^6/Xc^2, ZW[2]*s^6/Xc^2], [(w - y^2)/(z - y^2), x/y]));
  \\ cube of the cube x^9, square of the square y^4: u = x^9/y^4; s = y/x^2: x = u s^4, y = u^2 s^9
  my(c1, c2);
  \\ IV.42a: x^9 + y^4 = z^2, x^9 - y^4 = w^2;  IV.43: x^9 + m y^4, x^9 - n y^4;
  \\ IV.44a: x^9 + m y^4, x^9 + n y^4;  IV.44b: x^9 - m y^4, x^9 - n y^4
  my(L3 = [["IV.42a", 1, -1], ["IV.43", m, -n], ["IV.44a", m, n], ["IV.44b", -m, -n]]);
  for (i = 1, #L3, c1 = L3[i][2]; c2 = L3[i][3];
    ZW = ZWdiff(c1, c2); Xc = ZW[1]^2 - c1;
    chk(L3[i][1], [x^9 + c1*y^4 - z^2, x^9 + c2*y^4 - w^2], X4, [q, s],
        [Xc*s^4, Xc^2*s^9, ZW[1]*Xc^4*s^18, ZW[2]*Xc^4*s^18], [(z + w)/y^2, y/x^2]));
  \\ IV.42b: x^9 + y^4 = z^2, y^4 - x^9 = w^2 (Z^2 = 1 + u, W^2 = 1 - u)
  ZW = ZWone(1, -1); Xc = ZW[1]^2 - 1;
  chk("IV.42b", [x^9 + y^4 - z^2, y^4 - x^9 - w^2], X4, [k, s],
      [Xc*s^4, Xc^2*s^9, ZW[1]*Xc^4*s^18, ZW[2]*Xc^4*s^18], [(w - y^2)/(z - y^2), y/x^2]);
  \\ IV.44c: m y^4 - x^9 = z^2, n y^4 - x^9 = w^2 (Z^2 = m - u, W^2 = n - u; q = W + Z)
  ZW = ZWdiff(n, m); Xc = n - ZW[1]^2;                                 \\ ZW = [W, Z]
  chk("IV.44c", [m*y^4 - x^9 - z^2, n*y^4 - x^9 - w^2], X4, [q, s],
      [Xc*s^4, Xc^2*s^9, ZW[2]*Xc^4*s^18, ZW[1]*Xc^4*s^18], [(z + w)/y^2, y/x^2]);
  \\ V.4-6: y^4 + al x^9 = z^2, y^4 + be x^9 = w^2: Z^2 = 1 + al u, W^2 = 1 + be u
  my(V46 = [["V.4", m, -n], ["V.5", m, n], ["V.6", -m, -n]]);
  for (i = 1, 3, al = V46[i][2]; be = V46[i][3];
    ZW = ZWone(al, be); Xc = (ZW[1]^2 - 1)/al;
    chk(V46[i][1], [y^4 + al*x^9 - z^2, y^4 + be*x^9 - w^2], X4, [k, s],
        [Xc*s^4, Xc^2*s^9, ZW[1]*Xc^4*s^18, ZW[2]*Xc^4*s^18], [(w - y^2)/(z - y^2), y/x^2]));
}
\\ IV.36-39: one unknown, two conditions: conics
{
  my(ZW, Xc);
  ZW = ZWdiff(m, -n); Xc = ZW[1]^2 - m;                                \\ x + m = Z^2, x - n = W^2
  chk("IV.36", [x^3 + m*x^2 - z^2, x^3 - n*x^2 - w^2], [x, z, w], [q],
      [Xc, ZW[1]*Xc, ZW[2]*Xc], [(z + w)/x]);
  ZW = ZWdiff(m, n); Xc = ZW[1]^2 - m;
  chk("IV.37", [x^3 + m*x^2 - z^2, x^3 + n*x^2 - w^2], [x, z, w], [q],
      [Xc, ZW[1]*Xc, ZW[2]*Xc], [(z + w)/x]);
  ZW = ZWdiff(-m, -n); Xc = ZW[1]^2 + m;
  chk("IV.38", [x^3 - m*x^2 - z^2, x^3 - n*x^2 - w^2], [x, z, w], [q],
      [Xc, ZW[1]*Xc, ZW[2]*Xc], [(z + w)/x]);
  ZW = ZWdiff(n, m); Xc = m - ZW[2]^2;                                 \\ m - x = Z^2, n - x = W^2
  chk("IV.39", [m*x^2 - x^3 - z^2, n*x^2 - x^3 - w^2], [x, z, w], [q],
      [Xc, ZW[2]*Xc, ZW[1]*Xc], [(z + w)/x]);
}

print("\n== Part B: Diophantus' answers (sides of the cubes and squares) and their parameters");
{
dio("IV.1", [x^3 + y^3 - z^2], X3, [8, 4, 24], [x/y, z/y]);
dio("IV.2", [x^3 - y^3 - z^2], X3, [14, 7, 49], [x/y, z/y]);
dio("IV.3", [x^2 + y^2 - z^3], X3, [10, 5, 5], [x/y, y/z]);
dio("IV.4", [x^2 - y^2 - z^3], X3, [15, 3, 6], [x/y, y/z]);
dio("IV.5", [x^2*y^2 - z^3], X3, [2, 4, 4], [x, x*y/z]);
dio("IV.6", [x^3*y^2 - z^2], X3, [4, 2, 16], [z/(x*y), y]);
dio("IV.7", [x^3*y^2 - z^3], X3, [32, 8, 128], [x*y/z, x]);
dio("IV.8-9", [x^3*y^3 - z^2], X3, [2, 8, 64], [z/(x*y), x]);
dio("IV.10", [x^3 + m*x^2 - z^2], [x, z], [6, 24], [z/x], [[m], [10]]);
dio("IV.11", [x^3 - m*x^2 - z^2], [x, z], [10, 20], [z/x], [[m], [6]]);
dio("IV.12", [x^3 + m*x^2 - z^3], [x, z], [10/7, 20/7], [z/x], [[m], [10]]);
dio("IV.13", [x^3 - m*x^2 - z^3], [x, z], [8, 4], [z/x], [[m], [7]]);
dio("IV.14", [a*x - u^3, b*x - v^2], [x, u, v], [4/5, 2, 2], [v/u], [[a, b], [10, 5]]);
dio("IV.16", [a*x - u^3, a*y - u], [x, y, u], [2700, 3, 30], [y], [[a], [10]]);
dio("IV.23", [x^4 + y^4 - z^3], X3, [27/17, 54/17, 81/17], [x/y, z/y]);
dio("IV.24", [x^4 - y^4 - z^3], X3, [50/3, 25/3, 125/3], [x/y, z/y]);
dio("IV.25", [x^6 + y^4 - z^2], X3, [3, 6, 45], [(z + x^3)/y^2, y/x]);
dio("IV.26b", [y^4 - x^6 - z^2], X3, [20, 100, 6000], [(x^3/y^2)/(1 + z/y^2), y/x]);
dio("IV.27", [x^6 + m*y^2 - z^2], X3, [4, 32, 96], [(z + x^3)/y, y/x^2], [[m], [5]]);
dio("IV.28", [y^4 + m*x^3 - z^2], X3, [1/2, 1, 3/2], [z/y^2, x/y], [[m], [10]]);
dio("IV.29", [x^9 + y^4 - z^2], X3, [20, 800, 960000], [z/y^2, y/x^2]);
dio("IV.30", [x^9 - y^4 - z^2], X3, [20, 800, 320000], [z/y^2, y/x^2]);
dio("IV.31", [y^4 - x^9 - z^2], X3, [12, 288, 41472], [z/y^2, y/x^2]);
dio("IV.32", [x^9 + m*x^3*y^2 - z^2], X3, [7/3, 686/27, rt((7/3)^9 + 5*(7/3)^3*(686/27)^2)],
    [y/x^3, z/x^4], [[m], [5]]);
dio("IV.33", [x^9 - m*x^3*y^2 - z^2], X3, [4, 32, 256], [y/x^3, z/x^4], [[m], [3]]);
dio("IV.34", [x^3 + y^2 - z^2, x^3 - y^2 - w^2], X4, [65/4, 65/2, 585/8, 455/8], [(z + w)/y, y/x]);
dio("IV.35", [y^2 + x^3 - z^2, y^2 - x^3 - w^2], X4, [96/25, 960/125, 1344/125, 192/125],
    [(w - y)/(z - y), y/x]);
dio("IV.36", [x^3 + m*x^2 - z^2, x^3 - n*x^2 - w^2], [x, z, w], [21, 105, 84], [(z + w)/x],
    [[m, n], [4, 5]]);
dio("IV.37", [x^3 + m*x^2 - z^2, x^3 + n*x^2 - w^2], [x, z, w],
    [3951/81, 28974/81, 30291/81], [(z + w)/x], [[m, n], [5, 10]]);
dio("IV.38", [x^3 - m*x^2 - z^2, x^3 - n*x^2 - w^2], [x, z, w], [14, 42, 28], [(z + w)/x],
    [[m, n], [5, 10]]);
dio("IV.39", [m*x^2 - x^3 - z^2, n*x^2 - x^3 - w^2], [x, z, w], [3/4, 9/8, 15/8], [(z + w)/x],
    [[m, n], [3, 7]]);
dio("IV.44c", [m*y^4 - x^9 - z^2, n*y^4 - x^9 - w^2], X4, [47, 4418, 4879681, 43917129],
    [(z + w)/y^2, y/x^2], [[m, n], [3, 8]]);
dio("V.1", [y^4 + m*x^3 - z^2, y^4 - n*x^3 - w^2], X4, [98, 49, 3087, 1715],
    [(w - y^2)/(z - y^2), x/y], [[m, n], [4, 3]]);
dio("V.2", [y^4 + m*x^3 - z^2, y^4 + n*x^3 - w^2], X4, [64, 32, 2048, 1536],
    [(w - y^2)/(z - y^2), x/y], [[m, n], [12, 5]]);
dio("V.3", [y^4 - m*x^3 - z^2, y^4 - n*x^3 - w^2], X4, [1, 2, 2, 3],
    [(w - y^2)/(z - y^2), x/y], [[m, n], [12, 7]]);
dio("V.4", [y^4 + m*x^9 - z^2, y^4 - n*x^9 - w^2], X4, [4, 32, 1536, 512],
    [(w - y^2)/(z - y^2), y/x^2], [[m, n], [5, 3]]);
dio("V.5", [y^4 + m*x^9 - z^2, y^4 + n*x^9 - w^2], X4, [4, 32, 2048, 1536],
    [(w - y^2)/(z - y^2), y/x^2], [[m, n], [12, 5]]);
dio("V.6", [y^4 - m*x^9 - z^2, y^4 - n*x^9 - w^2], X4, [8, 192, 20480, 28672],
    [(w - y^2)/(z - y^2), y/x^2], [[m, n], [7, 4]]);
}

print("\n== Part C: the determinate problems (finite sets) and their diorismoi");
\\ pt: Diophantus' answer V satisfies the equations F for his given numbers G
pt(name, F, X, V, G) =
{
  my(F0 = substvec(F, G[1], G[2]), ok = (substvec(F0, X, V) == 0 * F0));
  printf("%-9s answer %s for %s = %s: %s\n", name, V, G[1], G[2], if(ok, "a solution", "NOT A SOLUTION"));
  if (!ok, nfail++);
}
{
  \\ IV.15: a x = u^3, b x = u^2 (the square of the side u of the cube): u = a/b, x = a^2/b^3
  pt("IV.15", [a*x - u^3, b*x - u^2], [x, u], [25/16, 5/2], [[a, b], [10, 4]]);
  \\ IV.17: x = m y (sides of the squares), a x^2 = u^3, a y^2 = u
  printf("IV.17     eliminant %s: y^2 = +-m/a (diorismos: m a a square)\n",
         factor(subst(subst(a*x^2 - u^3, u, a*y^2), x, m*y)));
  pt("IV.17", [x - m*y, a*x^2 - u^3, a*y^2 - u], [x, y, u], [40, 2, 20], [[a, m], [5, 20]]);
  \\ IV.18: x = m y (sides of the cubes), a x^3 = v^2, a y^3 = v
  printf("IV.18     eliminant %s: y^3 = m^3/a (diorismos: a a cube)\n",
         factor(subst(subst(a*x^3 - v^2, v, a*y^3), x, m*y)));
  pt("IV.18", [x - m*y, a*x^3 - v^2, a*y^3 - v], [x, y, v], [9/2, 3/2, 27], [[a, m], [8, 3]]);
  \\ IV.19-22: the two conditions fix the side u (or v) of the power
  printf("IV.19     a x = u^3, b x = u: %s, so u^2 = a/b (diorismos: a b a square)\n",
         factor(b*u^3 - a*u));
  pt("IV.19", [a*x - u^3, b*x - u], [x, u], [2/5, 2], [[a, b], [20, 5]]);
  pt("IV.20", [a*x^3 - v^2, b*x^3 - v], [x, v], [2, 40], [[a, b], [200, 5]]);
  pt("IV.21", [a*x^2 - u^3, b*x^2 - u], [x, u], [3/2, 9/2], [[a, b], [81/2, 2]]);
  pt("IV.22", [a*x^3 - u^3, b*x^3 - u], [x, u], [3/2, 27/4], [[a, b], [729/8, 2]]);
  \\ V.7-12: with x, y = (a +- d)/2 (or (d +- a)/2) the second equation fixes d^2
  printf("V.7       x + y = a: x^3 + y^3 = %s, so d^2 = (4b - a^3)/(3a)\n",
         ((a + d)^3 + (a - d)^3)/8);
  printf("V.8       x - y = a: x^3 - y^3 = %s, so d^2 = (4b - a^3)/(3a)\n",
         ((d + a)^3 - (d - a)^3)/8);
  print("V.9-10    d^2 = a^3/(4m - 3a);  V.11-12  d^2 = 4m - 3a^2 (and the point x + y = 0, resp. x = y)");
  pt("V.7", [x + y - a, x^3 + y^3 - b], [x, y], [12, 8], [[a, b], [20, 2240]]);
  pt("V.8", [x - y - a, x^3 - y^3 - b], [x, y], [13, 3], [[a, b], [10, 2170]]);
  pt("V.9", [x + y - a, x^3 + y^3 - m*(x - y)^2], [x, y], [12, 8], [[a, m], [20, 140]]);
  pt("V.10", [x - y - a, x^3 - y^3 - m*(x + y)^2], [x, y], [15, 5], [[a, m], [10, 65/8]]);
  pt("V.11", [x - y - a, x^3 + y^3 - m*(x + y)], [x, y], [6, 2], [[a, m], [4, 28]]);
  pt("V.12", [x + y - a, x^3 - y^3 - m*(x - y)], [x, y], [6, 2], [[a, m], [8, 52]]);
}

print("\n== Part D: the curves of VI.11 and VI.17");
{
  my(E, T, G, E1, E2, r1, r2, P1, P2, pts, f, n1, n2);
  \\ VI.11: a cube c = x^3 with c + c^2 = s^2. The map (x, s) -> (u, Y) = (1/x, s/x^3) is
  \\ birational onto E: Y^2 = u^3 + 1, with inverse (u, Y) -> (1/u, Y/u^3).
  f = substvec(x^3 + x^6 - s^2, [x, s], [1/u, Y/u^3]) * u^6;
  printf("VI.11     (x^3 + x^6 - s^2)(1/u, Y/u^3) * u^6 = %s\n", f);
  if (f != u^3 + 1 - Y^2, nfail++);
  E = ellinit([0, 0, 0, 0, 1]);
  printf("VI.11     E: Y^2 = u^3 + 1, conductor %s, rank bounds %s (2-descent), torsion %s\n",
         ellglobalred(E)[1], ellrank(E)[1..2], elltors(E)[1..2]);
  if (ellrank(E)[2] != 0, nfail++);
  G = elltors(E)[3][1];
  T = vector(6, k, ellmul(E, G, k));
  printf("VI.11     E(Q) = multiples of %s: %s\n", G, T);
  printf("VI.11     the cubes c = (1/u)^3 for u != 0: %s\n",
         Set(vector(6, k, if(#T[k] == 2 && T[k][1] != 0, (1/T[k][1])^3, "-"))));
  \\ Diophantus: side of the square 3 Cubes, because 3^2 - 1 = 8 = 2^3: the point (u, Y) = (2, 3)
  printf("VI.11     Diophantus' (k, c) = (3, 2) with k^2 - 1 = c^3 is the point %s of order %s\n",
         [2, 3], ellorder(E, [2, 3]));
  \\ VI.17: the squares x^2, x^4, x^8 with x^2 + x^4 + x^8 = s^2; y = s/x
  f = x^6 + x^2 + 1;
  printf("VI.17     y^2 = %s: disc %s, so genus 2\n", f, factor(poldisc(f)));
  E1 = ellinit([0, 0, 0, 1, 1]); E2 = ellinit([0, 1, 0, 0, 1]);
  r1 = ellrank(E1); r2 = ellrank(E2);
  P1 = ellsaturation(E1, r1[4], 100)[1]; P2 = ellsaturation(E2, r2[4], 100)[1];
  printf("VI.17     E_a: Y^2 = u^3 + u + 1 (u = x^2): conductor %s, rank %s, torsion %s, generator %s\n",
         ellglobalred(E1)[1], r1[1..2], elltors(E1)[1], P1);
  printf("VI.17     E_b: Y^2 = v^3 + v^2 + 1 (v = 1/x^2, Y = y/x^3): conductor %s, rank %s, torsion %s, generator %s\n",
         ellglobalred(E2)[1], r2[1..2], elltors(E2)[1], P2);
  n1 = [n | n <- [-12..12], ellmul(E1, P1, n) == [1/4, 9/8]];
  n2 = [n | n <- [-12..12], ellmul(E2, P2, n) == [4, 9]];
  printf("VI.17     Diophantus' x = 1/2: (1/4, 9/8) = %s * %s on E_a, (4, 9) = %s * %s on E_b\n",
         n1, P1, n2, P2);
  \\ Evidence only: the known points are all the points of small height (completeness: Wetherell,
  \\ Flynn-Wetherell, Tho)
  pts = List();
  for (d = 1, 300, for (m = -1000, 1000,
    if (gcd(m, d) == 1 && issquare(m^6 + m^2*d^4 + d^6), listput(pts, m/d))));
  printf("VI.17     x with y^2 = f(x) rational, |num| <= 1000, den <= 300: %s (Evidence)\n", Vec(pts));
}

print("\nFailures: ", nfail);
