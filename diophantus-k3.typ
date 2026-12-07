#set page(paper: "a4", margin: (x: 2.0cm, y: 2.2cm), numbering: "1")
#set text(font: "New Computer Modern", size: 10.5pt)
#set par(justify: true)
#set heading(numbering: "1.")
#set math.equation(numbering: "(1)", supplement: none)
#set enum(numbering: "(a)")
#show link: set text(fill: blue.darken(20%))

#let thm(title, body) = block(stroke: 0.6pt + black, inset: 9pt, radius: 3pt, width: 100%)[
  *#title* #body
]
#let note(body) = block(fill: luma(240), inset: 8pt, radius: 3pt, width: 100%, body)

#align(center)[
  #text(size: 16pt, weight: "bold")[
    The surfaces of Problems III.17 and IV.18 are K3 surfaces
  ]
  #v(2mm)
  #text(size: 10pt)[A hand proof of the singularity claims in §§5--6 of _Diophantus revisited_
  (arXiv:1509.06138), which the preprint takes from Magma, and a check of its appendix]
  #v(1mm)
  #text(size: 9pt, style: "italic")[machine cross-check: `diophantus-k3.py`, output in
  `results/diophantus-k3.txt`]
]

#v(4mm)

The preprint _Diophantus revisited: on rational surfaces and K3 surfaces in the "Arithmetica"_
(arXiv:1509.06138v1, unpublished) calls two surfaces K3 surfaces: the surface
(32) of Problem III.17 in §5, and the surface (35) of Problem IV.18 in §6. In both cases the
argument is that the surface is a complete intersection of the right degrees whose
singularities are all rational double points, followed by Theorem 1 of the appendix (§9),
which says that the minimal resolution of such a surface is a K3 surface. The preprint
establishes the rational double points with Magma. Here they are proved by hand (§2, §3),
and the proof of Theorem 1 is checked (§5). Everything holds, and the singularities turn out
to be the following.

#thm[Theorem A.][Let $X_5 subset PP^5$ and $X_6 subset PP^4$ be the projective closures of (32)
and (35).
+ $X_5$ is a complete intersection of three quadrics. Over $overline(QQ)$ it has exactly
  $11$ singular points: an $A_3$ at each of $(1:0:0:0:0:0)$ and $(0:1:0:0:0:0)$ (at infinity),
  an $A_1$ at the origin of (32), and eight more $A_1$, defined over $QQ(i)$. Type $2A_3 + 9A_1$.
+ $X_6$ is a complete intersection of a cubic and a quadric. Over $overline(QQ)$ it has exactly
  two singular points, both at infinity, both of type $D_4$. The affine surface (35) is smooth.
+ The minimal resolutions $Y_5 -> X_5$ and $Y_6 -> X_6$ are K3 surfaces over $QQ$, and
  $rho(Y_(5, overline(QQ))) >= 16$, $rho(Y_(6, overline(QQ))) >= 9$.]

Two remarks on the preprint's wording. "The singularities of $X$" has to mean the singular
points of $X_(overline(QQ))$, since eight of the eleven points on $X_5$ are not rational. And
both computations must be made on the projective closure: on the affine equations alone one
would miss both $A_3$ points of $X_5$, and on (35) one would find no singularity at all.

= Tools <sec-tools>

Throughout, $k$ is a field of characteristic $0$; singular points are points of
$X(overline(k))$. For homogeneous $F_1, dots, F_r$ in $x_0, dots, x_n$ write
$J = (partial F_i slash partial x_j)$ for the $r times (n+1)$ Jacobian matrix. In an affine
chart $x_l = 1$, Euler's relation $sum_j x_j partial_j F_i = (deg F_i) F_i$ shows that at a point
of $V(F_1, dots, F_r)$ the column $partial F slash partial x_l$ is a combination of the others.
So the rank of $J$ there equals the rank of the affine Jacobian, with column $l$ deleted.

#thm[Lemma 1.1.][Let $X = V(F_1, dots, F_r) subset PP^n_k$. If the set
$Sigma = {P in X(overline(k)) : "rank" J(P) < r}$ is finite, then $X$ has pure dimension $n - r$
(so it is a complete intersection), and $Sigma$ is exactly its set of singular points.]

_Proof._ Every irreducible component of $X_(overline(k))$ has dimension $>= n - r$ (Krull). At
$P in X(overline(k))$ the Zariski tangent space has dimension $n - "rank" J(P) >= n - r$. A component
$Z$ of dimension $> n - r$ would have tangent spaces of dimension $> n - r$ at all its points, so
$Z subset Sigma$, which is impossible for an infinite $Z$ and a finite $Sigma$. So $X$ has pure
dimension $n - r$, and $P$ is a regular point exactly when its tangent space has dimension $n - r$,
that is, when $P in.not Sigma$. #h(1fr) $square$

A rational double point is a surface singularity whose complete local ring over $overline(k)$ is
isomorphic to $overline(k)[[a, b, c]] slash (h)$, with $h$ one of the normal forms
$a^2 + b^2 + c^(n+1)$ ($A_n$), $a^2 + b^2 c + c^(n-1)$ ($D_n$), $E_6, E_7, E_8$
(M. Reid, _Young person's guide to canonical singularities_, or A. Durfee,
_Fifteen characterizations of rational double points_). Only $A_1$, $A_3$ and $D_4$ occur here,
and they are recognised as follows. Here $f in overline(k)[[a, b, c]]$, $f(0) = 0$, with no linear
term, and $tilde$ means that the quotient rings by $f$ and by the normal form are isomorphic.

#thm[Lemma 1.2.][
+ If the quadratic part of $f$ is nondegenerate, then $f tilde a^2 + b^2 + c^2$: an $A_1$.
+ Suppose that the quadratic part of $f$ is a nondegenerate form in $a, b$ alone, that $f$ is
  even in $a$ and in $b$ ($f(-a, b, c) = f(a, -b, c) = f(a, b, c)$), and that
  $f(0, 0, c) = gamma c^(n+1) + O(c^(n+2))$ with $gamma != 0$. Then $f tilde a^2 + b^2 + c^(n+1)$:
  an $A_n$.
+ If $f = c^2 + kappa(a, b)$ with $kappa$ a binary cubic form that has three distinct linear
  factors over $overline(k)$, then $f tilde c^2 + a^2 b + b^3$: a $D_4$.]

_Proof._ (a) is the Morse lemma over $overline(k)[[a, b, c]]$.

(b) By the implicit function theorem, $partial_a f = partial_b f = 0$ has a unique solution
$(a, b) = (alpha(c), beta(c))$ with $alpha(0) = beta(0) = 0$. The splitting lemma (e.g.
Greuel--Lossen--Shustin, _Introduction to singularities and deformations_, Ch. I §2; its proof
shifts $a, b$ by this solution) gives $f tilde q(a, b) + phi(c)$, where $q$ is the quadratic
part and $phi(c) = f(alpha(c), beta(c), c)$. Since $f$ is even in $a$, $partial_a f$ is odd in $a$,
so it vanishes on $a = 0$. Likewise $partial_b f$ vanishes on $b = 0$. Hence
$(alpha, beta) = (0, 0)$ and $phi(c) = f(0, 0, c) = gamma c^(n+1) (1 + O(c))$. In the coordinate
$c' = c dot (gamma (1 + O(c)))^(1 slash (n+1))$ this is $c'^(n+1)$, and diagonalising $q$ gives
$a^2 + b^2 + c'^(n+1)$.

(c) $"PGL"_2 (overline(k))$ acts triply transitively on $PP^1$. So a linear change of $(a, b)$
carries the three roots of $kappa$ to those of $a^2 b + b^3 = b (a + i b)(a - i b)$, and $kappa$
to $lambda (a^2 b + b^3)$ for some $lambda != 0$. Scaling $(a, b)$ by $lambda^(-1 slash 3)$
removes $lambda$. #h(1fr) $square$

We also use the following repeatedly: if near $P$ the surface is cut out of $bb(A)^N$ by $N - 3$
equations with independent differentials, which define a smooth threefold $V$ on which
$t_1, t_2, t_3$ are local coordinates, together with one more equation $h$, then
$hat(cal(O))_(X, P) tilde.equiv overline(k)[[t_1, t_2, t_3]] slash (h|_V)$.

= Problem III.17: the surface $X_5$ <sec-x5>

Homogenising (32) with $z$ gives $X_5 subset PP^5$, with coordinates $(x : y : z : u : v : w)$:
$ Q_1 = x y + x z + y z - u^2, quad Q_2 = x y + x z - v^2, quad Q_3 = x y + y z - w^2 . $
The affine surface (32) is $X_5 inter {z != 0}$. The differences
$Q_1 - Q_2$, $Q_1 - Q_3$, $Q_2 + Q_3 - Q_1$ show that on $X_5$
$ y z = u^2 - v^2, quad x z = u^2 - w^2, quad x y = v^2 + w^2 - u^2 . $ <eq-prod>
The rows $r_1, r_2, r_3$ of the Jacobian matrix are
$ r_1 = (y + z, x + z, x + y, -2u, 0, 0), quad
  r_2 = (y + z, x, x, 0, -2v, 0), quad
  r_3 = (y, x + z, y, 0, 0, -2w) . $

#thm[Proposition 2.1.][The points of $X_5 (overline(QQ))$ at which $"rank" J < 3$ are
$ e_x = (1:0:0:0:0:0), quad e_y = (0:1:0:0:0:0), quad e_z = (0:0:1:0:0:0), $
$ (0 : 1 : -1 : plus.minus i : 0 : plus.minus i), quad (1 : 0 : -1 : plus.minus i : plus.minus i : 0)
  quad ("all four sign choices each") . $
In particular $X_5$ is a complete intersection, and these $11$ points are its singular points.]

_Proof._ Distinguish cases by how many of $u, v, w$ vanish.

_None._ The minor on the last three columns is $-8 u v w != 0$.

_Exactly one._ Say $u = 0$. Every nonzero combination of $r_2, r_3$ has a nonzero entry in
column 5 or 6, where $r_1$ vanishes, so $"rank" J < 3$ only if $r_1 = 0$. That means
$y + z = x + z = x + y = 0$, so $x = y = z = 0$, and then (@eq-prod) gives
$v^2 = u^2 - y z = 0$, a contradiction. In the same way, if $v = 0$ then the rank drops exactly
when $r_2 = 0$, i.e. $x = 0$ and $y = -z$. Then (@eq-prod) gives $w^2 = u^2$ (from $x z = 0$) and
$u^2 = -z^2$ (from $y z = -z^2$). Here $z != 0$, since otherwise every coordinate vanishes.
Scaling to $y = 1$ gives the four points $(0 : 1 : -1 : plus.minus i : 0 : plus.minus i)$, which
do lie on $X_5$. If $w = 0$, the rank drops exactly when $r_3 = 0$, i.e. $y = 0$ and $x = -z$.
Then $u^2 = v^2$ and $u^2 = -z^2$, giving $(1 : 0 : -1 : plus.minus i : plus.minus i : 0)$.

_Exactly two._ If $v = w = 0 != u$, then (@eq-prod) gives $y z = x z = u^2 != 0$ and
$x y = -u^2$. So $x = y$, $x^2 = -u^2$, $z = -x$, which gives the points
$(1 : 1 : -1 : plus.minus i : 0 : 0)$. There the first three columns of $J$ are
$(0, 0, 2), (0, 1, 1), (1, 0, 1)$, with determinant $-2$, so the rank is $3$. If $u = w = 0 != v$,
then $x z = 0$ and $y z = -v^2 != 0$ force $x = 0$, but then $x y = 0 != v^2$. So there are no
points. The case $u = v = 0 != w$ is the same with $x$ and $y$ exchanged.

_All three._ By (@eq-prod), $x y = y z = x z = 0$, so the point is $e_x$, $e_y$ or $e_z$, and all
three lie on $X_5$. At $e_x$, $r_1 = r_2 = (0, 1, 1, 0, 0, 0)$. At $e_y$,
$r_1 = r_3 = (1, 0, 1, 0, 0, 0)$. At $e_z$, $r_1 = (1, 1, 0, 0, 0, 0) = r_2 + r_3$. So the rank
is $2$ at each.

The rest follows from Lemma 1.1. #h(1fr) $square$

Two charts cover all of $X_5$ except $e_z$: if $x = y = 0$ on $X_5$, then $Q_1, Q_2, Q_3$ give
$u = v = w = 0$. In each chart two of the equations are linear in two coordinates, so the chart
is a hypersurface in $bb(A)^3$.

#thm[Lemma 2.2.][
+ On $x = 1$: $Q_1 - Q_3 = z - u^2 + w^2$ and $Q_2 = y + z - v^2$. So $z = u^2 - w^2$,
  $y = v^2 - u^2 + w^2$, and $X_5 inter {x != 0} tilde.equiv {g = 0} subset bb(A)^3_(u, v, w)$, with
  $ g = (v^2 - u^2 + w^2)(u^2 - w^2) - u^2 + v^2 . $
+ On $y = 1$: $Q_1 - Q_2 = z - u^2 + v^2$ and $Q_3 = x + z - w^2$. So $z = u^2 - v^2$,
  $x = w^2 - u^2 + v^2$, and $X_5 inter {y != 0} tilde.equiv {f = 0} subset bb(A)^3_(u, v, w)$, with
  $ f = (w^2 - u^2 + v^2)(1 + u^2 - v^2) - v^2 . $]

_Proof._ (a) With $x = 1$, $Q_1 = Q_2 + (y z - u^2 + v^2)$. Once $z$ and $y$ are eliminated,
$Q_2 = 0$ and $Q_3 = Q_1$, and both are equal to $y z - u^2 + v^2 = g$. (b) With $y = 1$, after
eliminating $z$ and $x$, $Q_1 = Q_2 = x(1 + z) - v^2 = f$. #h(1fr) $square$

#thm[Proposition 2.3.][$e_x$ and $e_y$ are of type $A_3$. $e_z$ and the eight points with
coordinates $plus.minus i$ are of type $A_1$.]

_Proof._ Write $epsilon, epsilon' in {plus.minus 1}$ and $s = epsilon epsilon'$.

_$e_x$_ is the origin of the chart in Lemma 2.2(a). The quadratic part of $g$ is $v^2 - u^2$, $g$
is even in $u$ and $v$, and $g(0, 0, w) = w^2 dot (-w^2) = -w^4$. Lemma 1.2(b) with $n = 3$ gives
$A_3$.

_$e_y$_ is the origin of the chart in Lemma 2.2(b). The quadratic part of $f$ is $w^2 - u^2$, $f$
is even in $u$ and $w$, and $f(0, v, 0) = v^2 (1 - v^2) - v^2 = -v^4$. This is again $A_3$, with
$v$ in the role of $c$.

_$(1 : 0 : -1 : epsilon i : epsilon' i : 0)$_ is $(u, v, w) = (epsilon i, epsilon' i, 0)$ in chart
(a). Put $u = epsilon i + a$, $v = epsilon' i + b$, $w = c$. Then
$v^2 - u^2 + w^2 = 2 i (epsilon' b - epsilon a) + O(2)$ and $u^2 - w^2 = -1 + 2 epsilon i a + O(2)$,
while $-u^2 + v^2 = 2 i (epsilon' b - epsilon a) + b^2 - a^2$. The linear terms of $g$ cancel, and its
quadratic part is
$ -(c^2 + b^2 - a^2) - 4 epsilon a (epsilon' b - epsilon a) + b^2 - a^2
  = 4 a^2 - 4 s a b - c^2 , $
whose Gram matrix $mat(4, -2s, 0; -2s, 0, 0; 0, 0, -1)$ has determinant $4$. So the point is an
$A_1$ by Lemma 1.2(a).

_$(0 : 1 : -1 : epsilon i : 0 : epsilon' i)$_ is $(u, v, w) = (epsilon i, 0, epsilon' i)$ in chart
(b). Put $u = epsilon i + a$, $v = b$, $w = epsilon' i + c$. Both factors of the product in $f$
vanish at the point:
$w^2 - u^2 + v^2 = 2 i (epsilon' c - epsilon a) + O(2)$ and $1 + u^2 - v^2 = 2 epsilon i a + O(2)$. So
the quadratic part of $f$ is
$ 2 i (epsilon' c - epsilon a) dot 2 epsilon i a - b^2 = 4 a^2 - 4 s a c - b^2 , $
with Gram matrix $mat(4, 0, -2s; 0, -1, 0; -2s, 0, 0)$ of determinant $4$. This is an $A_1$.

_$e_z$_ is the origin of the affine chart $z = 1$, i.e. of (32) itself. There
$Q_2 = x (1 + y) - v^2$ and $Q_3 = y (1 + x) - w^2$ have differentials $d x$ and $d y$. So near the
origin they cut out a smooth threefold $V$ on which $u, v, w$ are coordinates and
$x = v^2 + O(3)$, $y = w^2 + O(3)$. The remaining equation can be taken to be
$Q_1 - Q_2 - Q_3 = -x y - u^2 + v^2 + w^2$. On $V$ it has quadratic part $-u^2 + v^2 + w^2$,
because $x y = O(4)$. This is an $A_1$. #h(1fr) $square$

#note[Over $QQ$: $e_x, e_y$ (at infinity) and $e_z$ (the origin of (32)) are rational points. In the
affine coordinates of (32), the other eight are $(x, y, u, v, w) = (0, -1, plus.minus i, 0, plus.minus i)$ and
$(-1, 0, plus.minus i, plus.minus i, 0)$. They form four closed points of $X_5$ with residue field
$QQ(i)$, and complex conjugation swaps the two $A_1$ points of each pair. The minimal resolution
has $2 dot 3 + 9 = 15$ exceptional $(-2)$-curves over $overline(QQ)$.]

= Problem IV.18: the surface $X_6$ <sec-x6>

Homogenising (35) with $z$ gives $X_6 subset PP^4$, with coordinates $(x : y : u : v : z)$:
$ F = x^3 + y z^2 - u^3, quad G = x z + y^2 - v^2 , $
with Jacobian rows $(3x^2, z^2, -3u^2, 0, 2 y z)$ and $(z, 2y, 0, -2v, x)$. The affine surface (35)
is $X_6 inter {z != 0}$.

#thm[Proposition 3.1.][The points of $X_6 (overline(QQ))$ at which $"rank" J < 2$ are
$P_(plus.minus) = (0 : 1 : 0 : plus.minus 1 : 0)$. In particular $X_6$ is a complete intersection,
$P_(plus.minus)$ are its only singular points, and the affine surface (35) is smooth.]

_Proof._ _On $z = 1$_, the affine Jacobian has rows $(3x^2, 1, -3u^2, 0)$ and $(1, 2y, 0, -2v)$. The
first is never zero, so the rank drops only if the second is $lambda$ times the first. Comparing
entries gives $lambda = 2y$, $v = 0$, $lambda u^2 = 0$ and $1 = 3 lambda x^2 = 6 x^2 y$. So
$lambda != 0$, $x != 0$ and $u = 0$. On $X_6$ this means $y = -x^3$ (from $F$) and $x + y^2 = 0$
(from $G$), so $x^5 = -1$ and $6 x^2 y = -6 x^5 = 6 != 1$. Hence no such point exists.

_On $z = 0$_, the points of $X_6$ satisfy $x^3 = u^3$ and $y^2 = v^2$, and the rows are
$(3x^2, 0, -3u^2, 0, 0)$ and $(0, 2y, 0, -2v, x)$. If $x != 0$, the minor on columns 1 and 5 is
$3x^3 != 0$. If $x = 0$, then $u = 0$ and the first row vanishes. Then $y^2 = v^2$ with $y != 0$,
so the point is $P_(plus.minus)$. Lemma 1.1 finishes the proof. #h(1fr) $square$

#thm[Proposition 3.2.][$P_+$ and $P_-$ are both of type $D_4$.]

_Proof._ In the chart $y = 1$, $F = x^3 + z^2 - u^3$ does not involve $v$, and
$G = x z + 1 - v^2$ has $partial G slash partial v = -2v = minus.plus 2 != 0$ at $P_(plus.minus)$. So
near $P_(plus.minus)$, $G = 0$ is a smooth threefold with coordinates $x, u, z$ (on which
$v = plus.minus sqrt(1 + x z)$), and $hat(cal(O))_(X_6, P_(plus.minus)) tilde.equiv
overline(QQ)[[x, u, z]] slash (z^2 + x^3 - u^3)$. Here
$x^3 - u^3 = (x - u)(x - omega u)(x - omega^2 u)$, with $omega$ a primitive cube root of unity,
has three distinct linear factors. Lemma 1.2(c) gives $D_4$. #h(1fr) $square$

Both $P_(plus.minus)$ are rational, and the minimal resolution has $2 dot 4 = 8$ exceptional curves.

= The K3 conclusion <sec-k3>

#thm[Theorem 4.1.][The minimal resolutions $Y_5 -> X_5$ and $Y_6 -> X_6$ (over $QQ$) are K3 surfaces.
Moreover $rho(Y_(5, overline(QQ))) >= 16$ and $rho(Y_(6, overline(QQ))) >= 9$.]

_Proof._ Lemma 1.1 with Propositions 2.1 and 3.1 shows that $X_5$ is of type (iii) and $X_6$ of
type (ii) in Theorem 1 of the preprint. Propositions 2.3 and 3.2 show that all singular points
over $overline(QQ)$ are rational double points. Theorem 1, whose proof is checked in §5, gives the
K3 property.

For the Picard numbers, let $H$ be the pullback of a hyperplane class, with $H^2 = deg X = 8$
resp. $6$. Let $E_1, dots, E_m$ be the exceptional curves over $overline(QQ)$, with $m = 15$
resp. $8$. The $E_j$ are disjoint from the pullback of a general hyperplane, so $H dot E_j = 0$.
They span a root lattice of type $2A_3 + 9A_1$ resp. $2D_4$, which is negative definite. So
$H, E_1, dots, E_m$ are linearly independent in $"NS"(Y_(overline(QQ)))$. #h(1fr) $square$

#note[The proof of Theorem 1 shows that $X_5$ and $X_6$ are geometrically integral. Their affine
parts are nonempty open subsets, so the schemes cut out by the homogenised equations are the
projective closures of (32) and (35). "The surface $X$ defined by (32)" is therefore unambiguous.]

= The appendix of the preprint (Theorem 1) <sec-appendix>

The proof of Theorem 1 is correct. The steps are:

+ $omega_X tilde.equiv cal(O)_X$ by adjunction for a complete intersection, since
  $sum d_i = n + 1$ in all three cases.
+ The minimal resolution $f : Y -> X$ is crepant at rational double points, so
  $omega_Y = f^* omega_X = cal(O)_Y$.
+ $H^1 (X, cal(O)_X) = 0$, by induction along the hypersurfaces.
+ $X_(overline(k))$ is connected.
+ $X_(overline(k))$ is integral, because its local rings are domains.
+ $f_* cal(O)_Y = cal(O)_X$, since $X$ is normal (Zariski's main theorem).
+ $R^1 f_* cal(O)_Y = 0$, since rational double points are rational singularities. The five-term
  sequence of the Leray spectral sequence then gives
  $H^1 (Y, cal(O)_Y) tilde.equiv H^1 (X, cal(O)_X) = 0$.
+ Uniqueness of the minimal model: $Y$ contains no $(-1)$-curve, because $K_Y = 0$.

Four places need a small repair.

+ *Typo.* "locally free of rank $r - 2$" should read "locally free of rank $n - 2$".
+ *Exactness of (50).* The sequence
  $0 -> cal(O)_(X_(r-1)) (m - d) -> cal(O)_(X_(r-1)) (m) -> cal(O)_(X_r) (m) -> 0$ needs the new
  form to be a nonzerodivisor on $X_(r-1)$. This holds because homogeneous forms cutting out a
  complete intersection form a regular sequence in $k[x_0, dots, x_n]$, in any order. The proof
  should say so.
+ *Connectedness.* The step $H^0 (X_r, cal(O)) = H^0 (X_(r-1), cal(O))$ also uses
  $H^0 (X_(r-1), cal(O)(-d)) = 0$, for injectivity, and the preprint does not prove this. It is
  not needed. The vanishing of $H^1 (X_(r-1), cal(O)(-d))$ makes
  $k = H^0 (X_(r-1), cal(O)) -> H^0 (X_r, cal(O))$ surjective, and the target is a nonzero ring,
  so it equals $k$. Flat base change then gives $H^0 (X_(overline(k)), cal(O)) = overline(k)$.
+ *Normality.* The phrase "analytically isomorphic to hypersurface singularities of codimension
  $>= 2$" is unclear. Simpler: $X$ is Cohen--Macaulay, being a complete intersection, with isolated
  singularities, so it satisfies $R_1$ and $S_2$ and is normal by Serre's criterion.

In the statement, "all singularities of $X$ are rational double points" should read
"... of $X_(overline(k))$". The minimal resolution over $k$ exists and commutes with the base
change to $overline(k)$: it is unique, hence Galois-stable, and $k$ is perfect.

= Machine cross-check <sec-machine>

#thm[Computation.][`diophantus-k3.py` (sympy, exact arithmetic; output in
`results/diophantus-k3.txt`) checks the following.
- In every standard chart of $PP^5$ resp. $PP^4$, the ideal of the equations together with the
  maximal minors of $J$ is zero-dimensional or the unit ideal. Its points are exactly those of
  Propositions 2.1 and 3.1.
- The eliminations of Lemma 2.2 are identities.
- The singular points of $g$ and $f$ have the Hessian ranks used above (2 at the origin, 3 at the
  other four points).
- $dim_QQ QQ[u, v, w] slash (f, f_u, f_v, f_w) = 7 = 3 + 4 dot 1$, and likewise for $g$. This is the
  total Tjurina number. At an $A_n$, which is quasi-homogeneous, $tau = mu = n$, so this confirms
  independently that the origins are $A_3$ and the other points $A_1$.
- The local equation of $X_6$ at $P_(plus.minus)$ has Milnor number $4$, Hessian rank $1$, and a
  cubic part of nonzero discriminant.]
