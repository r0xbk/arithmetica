#set page(paper: "a4", margin: (x: 1.8cm, y: 2.0cm), numbering: "1")
#set text(font: "New Computer Modern", size: 10.5pt)
#set par(justify: true)
#set heading(numbering: "1.")
#set enum(numbering: "(a)")
#show link: set text(fill: blue.darken(20%))

#let thm(title, body) = block(stroke: 0.6pt + black, inset: 9pt, radius: 3pt, width: 100%)[
  *#title* #body
]
#let note(body) = block(fill: luma(240), inset: 8pt, radius: 3pt, width: 100%, body)

#align(center)[
  #text(size: 16pt, weight: "bold")[Stably rational, but not rational]
  #v(2mm)
  #text(size: 10pt)[An example over $QQ$, the framework behind it, and what it says about Diophantus' surfaces]
  #v(1mm)
  #text(size: 9pt, style: "italic")[companion file: `arithmetica-stable-rationality.gp`; output in
  `results/arithmetica-stable-rationality-gp.txt`]
]

#v(3mm)

The note `arithmetica-rationality-threefolds.typ` reduces IV.7 to a surface $Sigma$ times a line, and observes that
$Sigma$ is not rational. That alone does not show that $Sigma times PP^1$ is not rational, because rationality of
surfaces is not a _stable_ property. Some surfaces $X$ over a field $k$ are not rational, while $X times PP^n$ is
rational for some $n$. (An earlier version of that note said "after multiplying by a line". That is more than is known:
for the classical examples rationality is proved after multiplying by $PP^2$, and for $PP^1$ the question is open;
see §1.)

This note
- gives the classical example, the surface $y^2 + 3 z^2 = x^3 - 2$ over $QQ$ (§2);
- explains the framework (§3). There are birational invariants of two kinds: _stable_ ones, which do not change when
  one multiplies by $PP^n$, and finer ones that do. The stable ones are governed by the Galois module $"Pic"(overline(X))$,
  and they are computed by the Brauer group over all finite extensions. The finer ones come from Iskovskikh's
  theory of minimal surfaces. In the example the stable invariants vanish and the finer ones do not. A mechanism (torsors
  under tori) explains why the product with a projective space then becomes rational;
- computes the stable invariant for conic bundles over the line (§4), and applies it to the example;
- applies it to Diophantus' non-rational surfaces (§5). None of them is even stably rational. For IV.32 this is seen
  only over the extension $QQ(sqrt(7))$, which illustrates why the framework needs all extensions.

The general theory is quoted from the literature, with references. Everything specific to the examples is proved here
or computed exactly ("Comp.": an exact computation in `arithmetica-stable-rationality.gp`).

= Between rational and unirational <sec-notions>

Let $X$ be a smooth projective geometrically integral variety of dimension $d$ over a field $k$. The following notions
are listed in decreasing strength (@colliot-garda, Lemme 2.1).
+ $X$ is _rational_: birational to $PP^d$.
+ $X$ is _stably rational_: $X times PP^n$ is rational for some $n >= 0$.
+ $X$ is a _direct factor_ of a rational variety: $X times Y$ is rational for some variety $Y$.
+ $X$ is _retract rational_: there are rational maps $X arrow.r.dashed PP^N arrow.r.dashed X$ whose composite is
  defined and is the identity on a dense open set.
+ $X$ is _unirational_: there is a dominant rational map $PP^N arrow.r.dashed X$.
Each implies the next (for (c) ⇒ (d) when $k$ is infinite). In terms of function fields, (b) says that
$k(X)(y_1, dots, y_n)$ is purely transcendental over $k$ although $k(X)$ itself may not be.

_Over $CC$, for curves and surfaces, these notions coincide._ For curves this is Lüroth's theorem; for surfaces it is
Castelnuovo's theorem (a unirational complex surface is rational). Zariski asked in 1949 whether, in general,
$X times PP^n$ rational implies $X$ rational (the _cancellation problem_). Beauville, Colliot-Thélène, Sansuc and
Swinnerton-Dyer answered this in the negative in 1985 @bctssd. Their examples are
- surfaces over a non-closed field $k$ (§2), and
- threefolds $V$ over $CC$, obtained from such surfaces over $k = CC(t)$.

_How large must $n$ be?_ For their complex threefolds $V$, $V times PP^3$ is rational @bctssd, and a different
construction of Shepherd-Barron shows that $V times PP^2$ is rational @shepherd-barron. Whether $V times PP^1$ is
rational is not known (@beauville-luroth, §5). So for these examples it is not known whether multiplying by a single line
suffices.

= The example <sec-example>

Let $k$ be a field of characteristic $!= 2$, and let $P(x) in k[x]$ be an irreducible cubic whose splitting field has
Galois group $S_3$. Let $a$ be its discriminant, which is then not a square in $k$. The _Châtelet surface_
$ X : y^2 - a z^2 = P(x) $
(more precisely, a smooth projective model of it) is stably rational but not rational over $k$ @bctssd; see also
@colliot-garda, §4, and @kunyavskii-lg, §4.

Over $QQ$ take $P(x) = x^3 - 2$. Its splitting field $QQ(root(3, 2), sqrt(-3))$ has Galois group $S_3$, and its
discriminant is $-108 = -3 dot 6^2$, so $a = -3$ (Comp.):
$ X : y^2 + 3 z^2 = x^3 - 2. $
It has the rational point $(x, y, z) = (3, 5, 0)$.

_Why $X$ is not rational._ This needs only the tools of the companion note `arithmetica-rationality.typ`. Projecting to
$x$ makes $X$ a conic bundle over the line. The generic fibre is the conic $y^2 + 3 z^2 = P(x) w^2$ over $QQ(x)$, with
quaternion algebra $gamma = (-3, x^3 - 2)$. Its residues (Comp.):
- at the place $x^3 - 2$, of degree 3, the residue is $-3$. The residue field is $QQ(root(3, 2))$, which has a real
  embedding, so $-3$ is not a square there;
- at $x = infinity$, where $x^3 - 2$ has odd order $-3$, the residue is $-3$ up to squares, not a square in $QQ$;
- at all other places it is trivial.
So $delta = 3 + 1 = 4$. Since $X$ has a rational point, Proposition 1(b) of the companion note says that $X$ is not
rational over $QQ$. Geometrically: $X$ is a minimal surface with $K^2 = 4$, and Iskovskikh's analysis of birational
maps shows that no chain of elementary links leads from it to the plane.

_Why $X times PP^n$ is rational_ is the content of @bctssd, and §3.4 explains the mechanism. First, the framework.

= The framework: stable and non-stable invariants <sec-framework>

== Two kinds of invariants

A birational invariant of varieties is _stable_ if it takes the same value on $X$ and on $X times PP^n$. Since it is
trivial on $PP^N$, a stable invariant that is non-trivial on $X$ shows that $X$ is not even stably rational. This is
how the Brauer group was used for IV.7. Two classical cases illustrate the difference.
- _Curves._ A conic $C$ without a rational point is not rational, and neither is $C times PP^n$: by Lang--Nishimura
  (companion note, §1) a smooth projective variety birational to $PP^N$ has a rational point, and a rational point of
  $C times PP^n$ gives one of $C$. In dimension 1 this stable obstruction decides everything.
- _Surfaces._ Iskovskikh's criterion (companion note, Theorem B) decides rationality by the minimal models: a
  minimal geometrically rational surface with a rational point is rational if and only if $K^2 >= 5$. This is not a
  stable invariant. It rests on a rigidity of _surfaces_: every birational map between surfaces factors into elementary
  links, and from a minimal surface with $K^2 <= 4$ no chain of links reaches the plane. A birational map
  $X times PP^n arrow.r.dashed PP^(n + 2)$ is a map between varieties of dimension at least 3. It need not respect the
  projection to $X$, and the surface theory says nothing about it.

So the right question is: which invariants survive multiplication by $PP^n$, and what do they see?

== The stable invariant: the Picard group up to permutation modules

Let $X$ be geometrically rational, $overline(X) = X times_k overline(k)$, and $G = "Gal"(overline(k)\/k)$. The Picard group
$"Pic"(overline(X))$ is a free abelian group of finite rank with an action of $G$. A _permutation module_ is a module of
the form $ZZ[Omega]$ for a finite $G$-set $Omega$: a free module whose basis $G$ permutes.

#thm[Theorem (Voskresenskiĭ, Manin, Colliot-Thélène--Sansuc).][If $X$ and $Y$ are birational (smooth, projective), then
$"Pic"(overline(X)) ⊕ P_1 tilde.equiv "Pic"(overline(Y)) ⊕ P_2$ for permutation modules $P_1$, $P_2$. If $X$ is
retract rational (in particular if it is stably rational), then $"Pic"(overline(X))$ is a direct factor of a permutation
module. (See @colliot-garda, Théorème 3.17.)]

_Why permutation modules._ For surfaces, every birational map factors into blow-ups and blow-downs of closed points. A
closed point of $X$ is a Galois orbit $Omega$ of points of $overline(X)$, and blowing it up adds the exceptional curves,
that is, the summand $ZZ[Omega]$. Multiplying by $PP^n$ adds the class of a hyperplane, the trivial module $ZZ$. For
$PP^N$ itself the Picard group is $ZZ$. So the class of $"Pic"(overline(X))$ modulo permutation modules is a stable
birational invariant, and it is trivial for stably rational $X$.

_How to compute it._ For a permutation module $ZZ[Omega]$ and a closed subgroup $H subset G$, $H^1(H, ZZ[Omega])$ is a
sum of groups $H^1(H', ZZ) = "Hom"(H', ZZ) = 0$ (Shapiro's lemma; profinite groups have no non-zero continuous
homomorphisms to $ZZ$). So if $X$ is retract rational, then $H^1(H, "Pic"(overline(X))) = 0$ for _every_ closed subgroup
$H$. Taking $H = "Gal"(overline(k)\/k')$ for a finite extension $k'$, this group is a Brauer group:
$ H^1(k', "Pic"(overline(X))) tilde.equiv "Br"(X_(k')) \/ "Br"(k') $
for $X$ geometrically rational over a number field @colliot-skorobogatov. So:

#thm[Corollary.][If $"Br"(X_(k')) != "Br"(k')$ for some finite extension $k'$ of $k$, then $X$ is not retract rational
over $k$, in particular not stably rational.]

(Directly: $"Br"(X_(k') times PP^n) = "Br"(X_(k'))$, and if $X times PP^n$ is rational over $k$, it is rational over
$k'$, so this group is $"Br"(k')$.) The Brauer group over $k$ alone is not enough: §5 has an example where it vanishes over
$QQ$ but not over $QQ(sqrt(7))$.

== The gap

For a geometrically rational surface with a rational point there are now two questions.
+ _Stable:_ is $"Pic"(overline(X))$ stably permutation? The Brauer groups over all finite extensions test this.
+ _Non-stable:_ do the minimal models have $K^2 >= 5$? This is Iskovskikh's criterion.
By Iskovskikh, (b) is equivalent to rationality, and it implies (a). Condition (a) is what stable rationality can
see: it is necessary for stable (even retract) rationality. The gap is (a) without (b). The Châtelet surfaces of §2 are
in it: (a) holds (@bctssd, Théorème 2, as reported in @kunyavskii-lg, §4; §4 below checks the Brauer groups), (b)
fails, and they are stably rational. Conversely, Kunyavskiĭ, Skorobogatov and Tsfasman
showed that this is essentially the only way the gap occurs for del Pezzo surfaces of degree 4 with
$"Pic"(X) tilde.equiv ZZ^2$. Any such surface that is stably rational but not rational is birational to a Châtelet surface
of this kind (@kst, Theorem E, as quoted in @hkt-families, Theorem 3). In general it is an open question of
Colliot-Thélène and Sansuc whether a geometrically rational surface with a rational point, whose $"Pic"(overline(X))$ is a
direct factor of a permutation module, is a direct factor of a rational variety (@colliot-garda, Question 1).

== The mechanism: torsors under tori

Why should $X times PP^n$ be rational when $X$ is not? The explanation of Colliot-Thélène and Sansuc
(@ct-sansuc-descente; @colliot-garda, §4) uses the torus $S$ whose character group is $"Pic"(overline(X))$, the
_Néron--Severi torus_. Over $overline(k)$ it is $GG_m^rho$ with $rho = "rank" "Pic"(overline(X))$, and $G$ acts on its
characters as on $"Pic"(overline(X))$.
- If $X$ has a rational point, there is a _universal torsor_ $cal(T) -> X$: a variety of dimension $2 + rho$ on which $S$
  acts freely, with quotient $X$. (Over $overline(k)$, for a basis $L_1, dots, L_rho$ of $"Pic"(overline(X))$, it is the
  fibre product over $X$ of the line bundles $L_i$ with their zero sections removed.)
- For conic bundles over $PP^1$ with at most 4 geometric degenerate fibres, such as the example, the universal torsors
  with a rational point are rational over $k$ (@colliot-garda, §4).

So $X = cal(T)\/S$ is the quotient of a rational variety by a torus acting freely. Quotients of rational varieties need
not be rational, and Iskovskikh's criterion shows that this one is not. But a quotient map can still be a product
_birationally_, and then the torus can be put back:

#thm[Lemma (the torsor mechanism).][Suppose that $S times P_1 tilde.equiv P_2$ for _quasi-trivial_ tori $P_1$, $P_2$
(products of tori $R_(K\/k) GG_m$, i.e. $hat(S)$ is stably permutation). Then $cal(T)$ is birational to $X times S$,
and if $cal(T)$ is rational, so is $X times AA^N$ with $N = dim P_2$.]

_Proof._ For a quasi-trivial torus $P = R_(K\/k) GG_m$ and any field $F supset k$, $H^1(F, P) = H^1(K times.o_k F, GG_m) = 0$
by Shapiro's lemma and Hilbert's Theorem 90. From $S times P_1 tilde.equiv P_2$ we get
$H^1(F, S) ⊕ H^1(F, P_1) tilde.equiv H^1(F, P_2) = 0$, so $H^1(F, S) = 0$. Take $F = k(X)$. The generic fibre of
$cal(T) -> X$ is an $S$-torsor over $k(X)$, hence trivial, i.e. isomorphic to $S$ over $k(X)$. So
$k(cal(T)) = k(X)(S) = k(X times S)$. Then
$ cal(T) times P_1 tilde.op X times S times P_1 tilde.equiv X times P_2, $
birationally. A quasi-trivial torus $R_(K\/k) GG_m$ is an open subset of the affine space $R_(K\/k) AA^1 = AA^([K : k])$,
so $P_1$ and $P_2$ are rational. If $cal(T)$ is rational, so is $cal(T) times P_1$, and hence $X times AA^N$.
#h(1fr) $square$

In this picture the torus $S$ "absorbs" the twisting of $X$. The stable invariant of §3.2 asks whether $S$ is
cohomologically trivial (stably permutation). The non-stable invariant asks whether one can do without $S$. For the
Châtelet surfaces of §2 both hypotheses of the lemma hold, so $X times AA^N$ is rational, with $N = dim P_2$. The
actual argument of @bctssd is more explicit; for their complex threefolds it gives $V times PP^3$, and Shepherd-Barron's
construction gives $V times PP^2$ (§1).

= The stable invariant of a conic bundle over the line <sec-br>

For a conic bundle over $PP^1$ the Brauer group, and hence the stable invariant over each finite extension, is a finite
computation with residues. Let $k$ be a number field, $X -> PP^1$ a standard conic bundle (companion note, §4) with
generic conic $gamma$ over $k(t)$, and let $P_1, dots, P_m$ be its ramified places, with residues
$r_i in kappa(P_i)^* \/ kappa(P_i)^(* 2)$ (non-trivial). Write $N_i : kappa(P_i)^* -> k^*$ for the norm.

#thm[Proposition 1.][
$ "Br"(X) \/ "Br"(k) tilde.equiv { epsilon in (ZZ\/2)^m : product_i N_i (r_i)^(epsilon_i) in k^(* 2) } \/ chevron.l (1, dots, 1) chevron.r . $
The class belonging to $epsilon$ is the quaternion algebra over $k(t)$ with residue $r_i$ at the places with
$epsilon_i = 1$ and trivial residue elsewhere.]

_Proof._ Four facts.
+ _Every class comes from the base._ $"Br"(X)$ injects into the Brauer group of the generic fibre $C$, a smooth conic over
  $K = k(t)$. Since $overline(C) tilde.equiv PP^1$ has trivial Brauer group and $H^1(K, "Pic"(overline(C))) = H^1(K, ZZ) = 0$,
  every class on $C$ comes from $"Br"(K)$ @colliot-skorobogatov.
+ _Unramified classes._ A class $beta in "Br"(K)$ is unramified on $X$ if and only if $partial_(P_i)(beta) in {1, r_i}$
  for each $i$ and $partial_P (beta) = 1$ at all other places (`arithmetica-rationality-threefolds.typ`, §1.3).
+ _Which residues occur (Faddeev)._ A family of residues $rho_P in kappa(P)^* \/ kappa(P)^(* 2)$ (including the place
  $infinity$) is the family of residues of some $beta in "Br"(K)$ if and only if $product_P N_(kappa(P)\/k)(rho_P)$ is a
  square in $k$, and then $beta$ is unique up to $"Br"(k)$ (@gille-szamuely, Ch. 6). This is the reciprocity law of the
  companion note, §3, together with Faddeev's theorem there.
+ _Which classes become constant._ By Witt and Amitsur (`arithmetica-rationality-threefolds.typ`, §1.3),
  $beta$ becomes constant on $X$ if and only if $beta - c in {0, gamma}$ for some $c in "Br"(k)$. Since $gamma$ has residue
  $r_i$ at every $P_i$, these are the $epsilon in {0, (1, dots, 1)}$.
Together these give the formula. #h(1fr) $square$

_What a class is, in words._ The subsets with $epsilon_i = 1$ are Galois-stable sets of degenerate fibres (a place of
degree $e$ stands for $e$ conjugate fibres). A Brauer class is such a set, other than none and all, whose total twist
$product N_i (r_i)$ is trivial. Two degenerate fibres whose lines are defined over the same quadratic field always pair
up. Three conjugate fibres permuted by $S_3$ cannot be split.

== The example

For $y^2 + 3 z^2 = x^3 - 2$ the ramified places are $x^3 - 2$ (degree 3, residue $-3$) and $infinity$ (residue $-3$).
The norm of $-3$ from $QQ(root(3, 2))$ is $-27 = -3 dot 3^2$, which is not a square. So only $epsilon = (0, 0)$ and
$(1, 1)$ occur, and $"Br"(X) = "Br"(QQ)$ (Comp.). The same holds over every finite extension that matters:
- The action of $G$ on $"Pic"(overline(X))$ factors through $"Gal"(QQ(root(3, 2), sqrt(-3))\/QQ) tilde.equiv S_3$, and
  $H^1(H, -)$ only depends on the image of $H$ there. So it suffices
  to look at the fixed fields of the subgroups of $S_3$: $QQ$, the three conjugate cubic fields, $QQ(sqrt(-3))$, and the
  splitting field. (The subgroup fixing the splitting field acts trivially, and it has no non-zero continuous
  homomorphisms to a torsion-free module.)
- Over $QQ(sqrt(-3))$ and the splitting field, $-3$ is a square, so $gamma$ splits: $X$ is rational there.
- Over $L = QQ(root(3, 2))$, with $theta = root(3, 2)$,
  $ x^3 - 2 = (x - theta)(x^2 + theta x + theta^2), $
  and the quadratic factor has discriminant $-3 theta^2$ (Comp.). So its residue field is $L(sqrt(-3))$, where $-3$ is a
  square, and that place becomes unramified. The ramified places are $x = theta$ and $infinity$, both with residue $-3$.
  So $delta = 2$, $X$ is rational over $L$ by Proposition 1(a) of the companion note, and $"Br"(X_L) = "Br"(L)$.
So $H^1(H, "Pic"(overline(X))) = 0$ for all $H$, as it must be, since $"Pic"(overline(X))$ is stably permutation.
Over $QQ$, however, $delta = 4$, and $X$ is not rational.

= Diophantus' surfaces <sec-diophantus>

The companion note found six surfaces with $delta = 4$, hence not rational over $QQ$: IV.32 (for Diophantus' given
number $n = 6$, and for every $n$ such that none of $n - 1$, $-(n + 1)$, $n^2 - 1$ is a square), VI.3, VI.4, VI.5,
VI.12 and VI.13. The note on the threefolds added $Sigma$ (for IV.7). Are any of them stably rational, like the
Châtelet surface? None is.

#thm[Theorem 1.][The following surfaces are not retract rational over $QQ$, in particular not stably rational:
+ VI.3 and VI.5 with given number $a$ not a square, VI.4 with $-a$ not a square, and VI.12, VI.13. For these
  $"Br"(X)\/"Br"(QQ) tilde.equiv (ZZ\/2)^2$, generated by $(t(t - 1), c)$ and $(t(t + 1), c)$, where $c$ is the residue
  of $gamma$ ($c = a$, $-a$, $a$, $-2$ respectively).
+ $Sigma$, and so IV.7: $"Br"(Sigma)\/"Br"(QQ) tilde.equiv ZZ\/2$, generated by $(-1, mu(mu + 2))$.
+ IV.32 for every $n$ for which it is not rational. Here $"Br"(X)\/"Br"(QQ)$ can vanish, for instance for
  Diophantus' $n = 6$. But over $k' = QQ(sqrt(n + 1))$ the class $(-1, t(t + 1))$ is unramified and not constant, so
  $"Br"(X_(k')) != "Br"(k')$.]

_Proof._ (a) In all five cases the ramified places are $t = 0, 1, -1, infinity$, each of degree 1, and the residue of
$gamma$ is the same class $c$ at all four (companion note, §§6--7; Comp.). By Proposition 1, every $epsilon$ with an even
number of ones occurs, which gives $8$ elements, so $(ZZ\/2)^2$ modulo $(1, 1, 1, 1)$. The class $(t(t - 1), c)$ has residue
$c$ at $t = 0$ and $t = 1$ and none elsewhere ($t(t - 1)$ has even order at $infinity$). It is unramified, not constant,
and differs from $gamma$ by a non-constant class (Comp.).

(b) The ramified places are $mu = 0$ and $mu = -2$ (residue $-1$), and $mu^2 - 2 mu + 4$ (residue $-1$, residue field
$QQ(sqrt(-3))$, norm $(-1)^2 = 1$). The subsets with square norm product are generated by ${0, -2}$ and
${mu^2 - 2 mu + 4}$, so modulo all three places there is one class, $(-1, mu(mu + 2))$
(`arithmetica-rationality-threefolds.typ`, Theorem 2; Comp.).

(c) The residues of $gamma$ at $t = 0, 1, -1, n$ are $-1$, $n - 1$, $-(n + 1)$, $n^2 - 1$ (companion note, §5), and IV.32 is
not rational exactly when none of them is a square. Over $k' = QQ(sqrt(n + 1))$ (or $k' = QQ$ if $n + 1$ is a square) they
become $-1$, $n - 1$, $-1$, $n - 1$ modulo squares.
- $-1$ is a square in $k'$ only if $k' = QQ(i)$, i.e. if $-(n + 1)$ is a square, which is excluded.
- $n - 1$ is a square in $k'$ only if $n - 1$ or $(n - 1)(n + 1)$ is a square in $QQ$, which is excluded.
So all four places stay ramified over $k'$, and the residues at $t = 0$ and $t = -1$ are now equal. The class
$(-1, t(t + 1))$ has residue $-1$ at both and is trivial elsewhere, so it is unramified. Its residue at $t = 0$ shows that
it is not constant, and its difference with $gamma$ still has the residue $n - 1 != 1$ at $t = 1$. By the Corollary of
§3.2, $X$ is not retract rational over $QQ$. For $n = 6$: $"Br"(X)\/"Br"(QQ) = 0$ and $"Br"(X_(QQ(sqrt(7))))\/"Br"(QQ(sqrt(7))) tilde.equiv ZZ\/2$
(Comp.). As a check of the argument, the gp file confirms it for all 416 values $n = p\/q$ with $|p| <= 30$,
$q <= 12$ for which IV.32 is not rational (Ev.). #h(1fr) $square$

_IV.32 over $QQ$._ By Proposition 1, $"Br"(X) != "Br"(QQ)$ exactly when two residues have a square product, i.e. when
$n + 1$, $-(n - 1)$ or $-(n^2 - 1)$ is a square. For $n = 6$ these are $7$, $-5$ and $-35$. Over $QQ$ the four degenerate
fibres of IV.32 have their lines over four different quadratic fields, $QQ(sqrt(-7))$, $QQ(sqrt(5))$, $QQ(sqrt(35))$ and
$QQ(i)$, and no two of them pair up. Over $QQ(sqrt(7))$ the fields $QQ(sqrt(-7))$ and $QQ(i)$ become the same, and so do
$QQ(sqrt(5))$ and $QQ(sqrt(35))$: the fibres over $t = -1$ and $t = 0$ pair up, and so do those over $t = 1$ and $t = 6$.
The two pairings give the same class modulo $gamma$. This is the kind of phenomenon the stable invariant must allow for, and the
reason the framework uses all subgroups $H$, not only $G$ itself.

So for the surfaces of the companion note and for $Sigma$, rational, stably rational and retract rational over $QQ$
coincide. The Châtelet phenomenon needs three degenerate fibres permuted by $S_3$, together with a fourth that is twisted
by the discriminant of the cubic. Diophantus' conic bundles have their degenerate fibres over rational points (for
$Sigma$: two over rational points and a conjugate pair), and their residues repeat, at once or over a quadratic
extension.

= Summary <sec-summary>

#table(columns: (auto, auto, auto, 1fr), stroke: 0.4pt + luma(170), inset: 4pt,
  [*Surface*], [*$delta$ over $QQ$*], [*Rational?*], [*Stable invariant*],
  [$y^2 + 3z^2 = x^3 - 2$], [$4$], [no], [trivial over every extension: stably rational @bctssd],
  [VI.3, VI.4, VI.5, VI.12, VI.13], [$4$], [no], [$"Br"\/"Br"(QQ) tilde.equiv (ZZ\/2)^2$: not stably rational],
  [$Sigma$ (IV.7)], [$4$], [no], [$"Br"\/"Br"(QQ) tilde.equiv ZZ\/2$: not stably rational],
  [IV.32 ($n = 6$)], [$4$], [no], [trivial over $QQ$, $ZZ\/2$ over $QQ(sqrt(7))$: not stably rational],
)

The framework, in one sentence. Rationality of a geometrically rational surface has a stable part, measured by the
Galois module $"Pic"(overline(X))$ up to permutation modules (and computed by Brauer groups over all finite
extensions), and a non-stable part, measured by Iskovskikh's minimal models. Multiplying by $PP^n$ forgets the second.
When the first is trivial, a universal torsor can make $X times PP^n$ rational even though $X$ is not.

#bibliography("arithmetica-inventory.bib", title: "References", style: "springer-mathphys")
