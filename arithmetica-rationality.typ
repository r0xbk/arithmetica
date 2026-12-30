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
  #text(size: 16pt, weight: "bold")[Which of Diophantus' surfaces are rational over $QQ$?]
  #v(2mm)
  #text(size: 10pt)[IV.32, VI.3--5 and VI.12--15: conic bundles, residues and Iskovskikh's criterion]
  #v(1mm)
  #text(size: 9pt, style: "italic")[companion file: `arithmetica-rationality.gp`; output in
  `results/arithmetica-rationality-gp.txt`]
]

#v(3mm)

In the note `arithmetica-methods.typ` (on the branch `diophantus-methods`), Diophantus' constructions for IV.32, VI.3--5, VI.14 and VI.15 turned out to be
dominant maps from the plane of degree 2 or 4. Such a map shows that the surface is _unirational_ over $QQ$. It does not
show whether the surface is _rational_ over $QQ$, i.e. whether there is a birational map from the plane, a
parametrization that reaches almost every rational point exactly once. All these surfaces are rational over
$overline(QQ)$ (inventory), so the question is purely arithmetic. This note settles it, and also for VI.12 and VI.13,
which are surfaces of the same kind (there Diophantus finds only curves).

#table(columns: (auto, auto, auto, 1fr, auto), stroke: 0.4pt + luma(170), inset: 4pt,
  [*Problem*], [*Fibred over*], [*$delta$*], [*Rational over $QQ$?*], [*Diophantus*],
  [IV.32 (given number $n$)], [the second part], [$4$ for $n = 6$], [iff $n - 1$, $-(n + 1)$ or $n^2 - 1$ is a square; so _not_ for $n = 6$], [degree 2],
  [VI.3, VI.5 (given $a$)], [the shape of the triangle], [$4$], [iff $a$ is a square; _not_ for $a = 5, 10$], [degree 4],
  [VI.4 (given $a$)], [the shape], [$4$], [iff $-a$ is a square; _not_ for $a = 6$], [degree 4],
  [VI.12, VI.13], [the shape], [$4$], [_no_], [a curve],
  [VI.14, VI.15], [the shape], [$3$], [_yes_: the plane blown up in four conjugate points], [degree 2],
)

The number $delta$ counts the "essential" degenerate fibres of a fibration in conics; §§2--4 explain what it is and why
it decides the question. §§5--7 treat the problems. The tools are classical: conics and quaternion algebras, their
residues over the function field $QQ(t)$ (Faddeev), and Iskovskikh's theory of minimal rational surfaces over a
non-closed field. The general theory is quoted from the literature, with references; everything specific to the
_Arithmetica_ is proved here or computed exactly ("Comp.": an exact computation in `arithmetica-rationality.gp`).

= Rational and unirational <sec-rat>

Let $X$ be a smooth projective surface over $QQ$ (any surface has such a model, and everything below depends only on the
function field $QQ(X)$).
- $X$ is _rational over $QQ$_ if there is a birational map $PP^2 arrow.r.dashed X$ defined over $QQ$. Equivalently,
  $QQ(X)$ is a purely transcendental extension $QQ(s, t)$.
- $X$ is _unirational over $QQ$_ if there is a dominant rational map $phi : PP^2 arrow.r.dashed X$ over $QQ$; it has a
  degree $d = [QQ(s, t) : QQ(X)]$, and $phi$ reaches a Zariski-dense set of rational points.
- $X$ is _geometrically rational_ if it is rational over $overline(QQ)$.

Over $CC$, Castelnuovo's theorem says that a unirational surface is rational. Over $QQ$ this fails, and the surfaces of
this note are examples: they are unirational (Diophantus' maps) and geometrically rational, and yet some of them are not
rational over $QQ$. For those, _no_ construction, Diophantus' or anyone's, gives a parametrization of degree 1. His maps
of degree 2 or 4 are then as good as possible in this sense.

One more general fact is used throughout.

#thm[Lang--Nishimura.][Let $X$ and $Y$ be smooth projective varieties over $QQ$ that are birational over $QQ$. If $X$ has
a rational point, so does $Y$. (See @poonen.)]

So "the surface has a rational point" does not depend on the model, and Diophantus' solutions provide one in every case.

= Conics and quaternion algebras <sec-conics>

== Conics over a field

A conic over a field $K$ (of characteristic 0) can be written in diagonal form $a_1 X^2 + a_2 Y^2 + a_3 Z^2 = 0$, with
$a_i in K^*$. Dividing by $a_1$, it is $X^2 = alpha Y^2 + beta Z^2$ with $alpha = -a_2\/a_1$ and $beta = -a_3\/a_1$.
To it belongs the _quaternion algebra_ $(alpha, beta)_K$: the four-dimensional $K$-algebra with basis $1, i, j, i j$ and
relations $i^2 = alpha$, $j^2 = beta$, $i j = -j i$. The point of this algebra is the following classical dictionary
@gille-szamuely (Ch. 1).

#thm[Theorem (Witt).][
+ The conic $X^2 = alpha Y^2 + beta Z^2$ has a $K$-rational point if and only if $(alpha, beta)_K$ is isomorphic to the
  matrix algebra $M_2(K)$ ("the algebra is split").
+ Two conics over $K$ are isomorphic over $K$ if and only if their quaternion algebras are isomorphic.]

A conic with a rational point is isomorphic to the line $PP^1$: draw lines through the point (Diophantus' own method
for the double equations of Book II). So a conic over $K$ either is the line, or has no point at all, and which one is
recorded by an element of order at most 2 of the Brauer group $"Br"(K)$, the class of $(alpha, beta)_K$; it is $0$ iff the
conic has a point.

== Over $QQ$: Hilbert symbols

Over $QQ$ the algebra is determined by local data. At each prime $p$, and at $p = infinity$ (meaning $RR$), the Hilbert
symbol $(alpha, beta)_p in {plus.minus 1}$ is $+1$ iff $X^2 = alpha Y^2 + beta Z^2$ has a point over $QQ_p$ (resp.
$RR$). It is $+1$ at all odd $p$ not dividing $alpha beta$. Hasse's theorem says that the conic has a rational point iff
all its symbols are $+1$, and more precisely that two quaternion algebras over $QQ$ are isomorphic iff their symbols agree
at every place.

_Example._ In VI.14, the fibre over the shape $t = 2$ (§7) is the conic $-4U^2 + 5V^2 - 6W^2 = 0$. Its symbols are $-1$ at
$p = 2$ and $p = 3$ and $+1$ elsewhere (Comp.), so it has no rational point. The shape $t = 2$ is the triangle
$(3, 4, 5)$, and this is Diophantus' own first observation in VI.14: the triangle $(3, 4, 5)$ fails.

= Conics over $QQ(t)$, and their residues <sec-residues>

Our surfaces come with a map to a line, $X arrow.r.dashed PP^1$, whose fibres are conics: the coordinate $t$ is the
second part in IV.32, and the shape of the triangle in Book VI. Over each value $t = t_0$ the fibre is a conic over $QQ$,
and all fibres together are one conic $C$ over the field $QQ(t)$, the _generic fibre_. The basic observation is that
$QQ(X) = QQ(t)(C)$: a rational function on $X$ is a rational function on the conic $C$ with coefficients in $QQ(t)$.
- If $C$ has a point over $QQ(t)$, i.e. the fibration has a rational _section_, then $C tilde.equiv PP^1$ over $QQ(t)$, so
  $QQ(X) = QQ(t)(u)$ and $X$ is rational over $QQ$.
- If not, $X$ may or may not be rational. What decides it is where the conic $C$ degenerates, read off from its
  _residues_.

== Places and residues

The role of the primes of $QQ$ is played, for $QQ(t)$, by the _places_: the monic irreducible polynomials $P(t) in QQ[t]$,
and the place $infinity$ (where $1\/t$ vanishes). Each place has a valuation $v_P$ (the order of vanishing at $P$) and a
residue field $kappa(P) = QQ[t]\/(P)$: for $P = t - c$ this is $QQ$, and reducing means evaluating at $t = c$; for
$P = t^2 + 1$ it is $QQ(i)$. The _degree_ of $P$ is $[kappa(P) : QQ]$, the number of points of $PP^1(overline(QQ))$
that it stands for.

For a quaternion algebra $(alpha, beta)$ over $QQ(t)$ and a place $P$, the _residue_ (tame symbol) is the class
$ partial_P (alpha, beta) = (-1)^(v(alpha) v(beta)) alpha^(v(beta)) beta^(-v(alpha)) quad "reduced at " P,
  quad "in" kappa(P)^* \/ kappa(P)^(* 2), $
with $v = v_P$. It is trivial at all places where $alpha$ and $beta$ are units, so only finitely many places matter.

_What a residue means._ Choose a model of the conic bundle over $PP^1$ that is as simple as possible (a _standard_
model, §4). Over a place with trivial residue the fibre is then a smooth conic (in other models it may be two lines, each
defined over $kappa(P)$). Over a place with residue $r != 1$, the fibre is a pair of lines, defined over $kappa(P)(sqrt(r))$ and
interchanged by its Galois group: a degenerate fibre that cannot be simplified over $QQ$. Such a place is called
_ramified_, and
$ delta = sum_(P "ramified") deg P $
is the number of these essential degenerate fibres over $overline(QQ)$.

_Example (IV.32, §5)._ The conic is $(t - 1) u^2 - (t + 1) v^2 + 2t(n - t) = 0$. Over $t = 1$ it becomes
$-2 v^2 + 2(n - 1) = 0$, two lines $v = plus.minus sqrt(n - 1)$; the residue there is $n - 1$ (Comp.). So the fibre is
essential unless $n - 1$ is a square.

There is a reciprocity law, the analogue of the product formula: the product over all ramified places of the norms
$N_(kappa(P)\/QQ)(partial_P)$ is a square. (In IV.32: $(-1)(n - 1)(-(n + 1))(n^2 - 1) = (n^2 - 1)^2$.)

== Faddeev's theorem

#thm[Theorem (Faddeev).][Two quaternion algebras over $QQ(t)$ with the same residues at every place differ by a constant
algebra, i.e. one defined over $QQ$. The constant can be computed in any single fibre $t = t_0$ where both algebras are
unramified. (See @gille-szamuely, Ch. 6.)]

So the residues determine the conic up to a constant, and the constant is found by comparing Hilbert symbols in one
fibre. This is how §7 identifies VI.14 with a known rational surface.

== Base change, and what Diophantus does <sec-basechange>

Substituting $t = g(w)$ pulls a conic over $QQ(t)$ back to a conic over $QQ(w)$: geometrically, a fibration over a
covering line. The residues transform simply. If $Q$ is a place of $QQ(w)$ over $P$, with ramification index $e$ and
residue field $kappa(Q) supset kappa(P)$, then
$ partial_Q = partial_P^e quad "read in" kappa(Q)^* \/ kappa(Q)^(* 2). $
So a residue dies if $e$ is even, or if it becomes a square in the larger field $kappa(Q)$. If all residues die, the
pulled-back algebra is constant by Faddeev's theorem; if moreover some fibre has a point, it is zero, and the pulled-back
conic acquires a section: a rational parametrization of the covering surface.

This is exactly the structure of Diophantus' constructions of degree 2. In IV.32 and VI.14 he restricts the parameter
$t$ to values of a special form, $t = (w^2 + 1)\/(w^2 - 1)$ resp. $t = w^2$. That is a double cover of the line which
kills every residue, and on the cover he solves each conic by a line through a known point. The degree of his map is
the degree of the cover. §§5 and 7 verify this.

= Conic bundles, minimal surfaces, and Iskovskikh's criterion <sec-isk>

== The canonical class and $K^2$

Every smooth surface $X$ has a canonical class $K_X$ (the divisor class of a 2-form), and $K_X^2$ is its
self-intersection. It is not a birational invariant, but it changes in a controlled way. The plane has $K^2 = 9$ and
$PP^1 times PP^1$ has $K^2 = 8$. Blowing up a point (replacing it by a curve $E$ with $E^2 = -1$, an _exceptional_ or
$(-1)$-curve) lowers $K^2$ by 1, and contracting a $(-1)$-curve raises it by 1. Castelnuovo's theorem says that every curve
$E$ with $E^2 = -1$ and $K dot E = -1$ (a smooth rational curve) can be contracted.

== Conic bundles

A _conic bundle_ is a surface $X$ with a morphism $pi : X -> PP^1$ whose fibres are conics. A degenerate fibre is a pair
of lines, each a $(-1)$-curve, meeting in a point. If both lines are defined over the field of their base point, one of
them can be contracted over $QQ$, and the fibre becomes smooth. Doing this wherever possible gives a _standard_ conic
bundle. In it the degenerate fibres are exactly those over the ramified places, so there are $delta$ of them over
$overline(QQ)$. Over $overline(QQ)$ a standard conic bundle is $PP^1 times PP^1$ (or a Hirzebruch surface) blown up in
$delta$ points, so
$ K_X^2 = 8 - delta. $
Its Picard rank over $QQ$ (the rank of the Galois-invariant divisor classes) is $rho(X) = 2$, spanned rationally by $K_X$
and the class $F$ of a fibre. These satisfy $K^2 = 8 - delta$, $K dot F = -2$, $F^2 = 0$. @iskovskikh-minimal

== Minimal surfaces over $QQ$

Over $overline(QQ)$ one can contract any $(-1)$-curve. Over $QQ$, a $(-1)$-curve defined over $overline(QQ)$ comes with
its Galois conjugates, and they can be contracted together, over $QQ$, exactly when they are pairwise disjoint. A
surface is _$QQ$-minimal_ if there is no Galois orbit of pairwise disjoint $(-1)$-curves. Contracting such orbits as long
as possible gives a $QQ$-minimal model, and each contraction raises $K^2$.

#thm[Theorem A (Iskovskikh).][A $QQ$-minimal geometrically rational surface is either a del Pezzo surface with Picard rank
1, or a conic bundle (over a conic) with Picard rank 2. (See @iskovskikh-minimal.)]

#thm[Theorem B (Iskovskikh's rationality criterion).][Let $X$ be a $QQ$-minimal geometrically rational surface with a
rational point. Then $X$ is rational over $QQ$ if and only if $K_X^2 >= 5$. (See @iskovskikh-minimal,
@iskovskikh-factorization.)]

_Why $K^2$, and why 5._ The surfaces with $K^2 >= 5$ (the plane, quadrics, and del Pezzo surfaces of degrees 5, 6, 7, 8)
are rational as soon as they have a rational point, by classical explicit constructions: for instance, project a quadric
from its point. The hard half is the converse. Iskovskikh analysed all birational maps between minimal surfaces. Every
such map factors into elementary "links", and he showed that from a minimal surface with $K^2 <= 4$ no chain of links
reaches the plane. (Manin's earlier tool, the Brauer group, proves non-rationality only when $"Br"(X) != "Br"(QQ)$;
Iskovskikh's criterion is sharper, and it decides every question here.)
@manin-cubic @ksc

== The criterion for our conic bundles

All surfaces of this note are conic bundles over $PP^1$ over $QQ$ with a rational point, and for them the criterion
becomes a statement about $delta$.

#thm[Proposition 1.][Let $X$ be a surface over $QQ$ with a rational point, birational to a conic bundle over $PP^1$, and
let $delta$ be the number of essential degenerate fibres (the sum of the degrees of the ramified places of its generic
fibre).
+ If $delta <= 3$, $X$ is rational over $QQ$.
+ If $delta = 4$, $X$ is not rational over $QQ$.
+ If $delta >= 5$, $X$ is not rational over $QQ$ either.
So $X$ is rational over $QQ$ if and only if $delta <= 3$. (This is Iskovskikh's theorem for conic bundles; the surfaces
of this note need only (a) and (b).)]

_Proof._ Pass to a standard model; this does not change $QQ(X)$ or $delta$, and by Lang--Nishimura it still has a
rational point. It has $K^2 = 8 - delta$ and $rho = 2$.

(a) If $delta <= 3$ then $K^2 >= 5$. A $QQ$-minimal model is obtained by contractions, which only raise $K^2$, so it has
$K^2 >= 5$ and a rational point, and Theorem B says it is rational.

(b) If $delta = 4$ then $K^2 = 4$. We show that the standard model is already $QQ$-minimal; then Theorem B says it is
not rational. Suppose there were a Galois orbit of $r >= 1$ pairwise disjoint $(-1)$-curves $E_1, dots, E_r$. Their sum
$D$ is Galois-invariant, so $D = alpha K + beta F$ with rational $alpha, beta$, because $rho = 2$. Since
$E_i^2 = K dot E_i = -1$ and $E_i dot E_j = 0$, we get $D^2 = K dot D = -r$. With $K^2 = 4$, $K dot F = -2$, $F^2 = 0$:
$ K dot D = 4 alpha - 2 beta = -r, quad D^2 = 4 alpha^2 - 4 alpha beta = -r. $
Eliminating $beta$ gives $4 alpha^2 + 2 r alpha - r = 0$, whose discriminant $4(r^2 + 4r)$ must be a square. But
$r^2 < r^2 + 4r < (r + 2)^2$, and $r^2 + 4r = (r + 1)^2$ would need $2r = 1$. So $alpha$ is irrational, a contradiction.

(c) The same computation with $d = K^2 = 8 - delta$ in place of $4$ gives
$ d alpha^2 + 2 r alpha - r = 0, quad "so" quad alpha = (-r plus.minus sqrt(r^2 + d r)) \/ d quad (d != 0). $
One more fact helps: the fibre class $F$ is _nef_, i.e. $F dot C >= 0$ for every curve $C$, because fibres move in a
pencil and can be taken disjoint from any given curve that is not itself in a fibre. Since $D$ is effective,
$D dot F = -2 alpha >= 0$, so $alpha <= 0$. Now go through the values of $delta$.
- $delta = 6, 7$ ($d = 2, 1$): $r^2 + d r$ lies strictly between $r^2$ and $(r + 1)^2$, so it is not a square, and
  $alpha$ is irrational, a contradiction. The model is $QQ$-minimal, with $K^2 = 2$ or $1$.
- $delta = 8$ ($d = 0$): the equation gives $alpha = 1\/2 > 0$. For $delta >= 9$ ($d < 0$) both roots, if real, are
  positive, since $sqrt(r^2 + d r) < r$. Either way $alpha <= 0$ fails. The model is $QQ$-minimal, with $K^2 <= 0$.
- $delta = 5$ ($d = 3$): $r^2 + 3r$ is a square only for $r = 1$, and then $alpha = -1$ (the root $alpha = 1\/3$ is
  positive), $beta = -1$: a single $(-1)$-curve over $QQ$ in the class $-K - F$. This can happen. Blow up a $QQ$-minimal
  del Pezzo surface of degree 4 at a rational point $P$ (not on a line); its hyperplane sections tangent at $P$ form a
  conic bundle with $delta = 5$, and the exceptional curve over $P$ has class $-K - F$. If there is no such curve, the
  model is $QQ$-minimal with $K^2 = 3$. If there is one, contracting it gives a surface with $rho = 1$ and $K^2 = 4$,
  which cannot be contracted further (that would need $rho >= 2$), so it is $QQ$-minimal.

In every case the $QQ$-minimal model has $K^2 <= 4$ and a rational point, and Theorem B says it is not rational.
#h(1fr) $square$

= IV.32 <sec-IV32>

_Problem._ To divide a given number $n$ into three parts such that the product of the first two, plus or minus the
third, is a square: $x + y + z = n$, $x y - z = u^2$, $x y + z = v^2$. For $n in.not {0, plus.minus 1}$ this is a smooth
del Pezzo surface of degree 4 (inventory).

_The conic bundle._ Fix the second part, $y = t$. Then $z = n - x - t$, and the two conditions read
$x(t + 1) = u^2 + n - t$ and $x(t - 1) = v^2 - n + t$. Eliminating $x$ leaves the conic
$ (t - 1) u^2 - (t + 1) v^2 + 2t(n - t) = 0 $
over $QQ(t)$ (Comp.). Diophantus' first attempt, the second part 2, is the fibre $t = 2$.

_Residues_ (Comp.):

#table(columns: (auto, auto, 1fr), stroke: 0.4pt + luma(170), inset: 4pt,
  [*Place*], [*Residue*], [*The fibre there*],
  [$t = 0$], [$-1$], [$u^2 + v^2 = 0$: two lines over $QQ(i)$],
  [$t = 1$], [$n - 1$], [$v^2 = n - 1$: two lines over $QQ(sqrt(n - 1))$],
  [$t = -1$], [$-(n + 1)$], [$u^2 = -(n + 1)$: over $QQ(sqrt(-(n + 1)))$],
  [$t = n$], [$n^2 - 1$], [$(n - 1) u^2 = (n + 1) v^2$: over $QQ(sqrt(n^2 - 1))$],
  [$t = infinity$], [$1$], [a smooth conic],
)

The residue at $t = 0$ is never trivial. The product of the four is $(n^2 - 1)^2$, so if three of them were trivial the
fourth would be too.

#thm[Theorem 1.][For $n in QQ$, $n in.not {0, plus.minus 1}$, the surface of IV.32 is rational over $QQ$ if and only if one of
$n - 1$, $-(n + 1)$, $n^2 - 1$ is a square in $QQ$. For Diophantus' $n = 6$ it is not rational over $QQ$.]

_Proof._ The surface has rational points for every $n$: Diophantus' map of degree 2 is defined over $QQ(n)$
(`arithmetica-methods`, §2). If one of the three numbers is a square, $delta <= 3$, and Proposition 1(a) applies. If none
is, all four residues are non-squares, $delta = 4$, and Proposition 1(b) applies. For $n = 6$ the residues are $-1$, $5$,
$-7$, $35$, none a square (Comp.). #h(1fr) $square$

So $n = 2$ ($n - 1 = 1$) and $n = 5\/4$ ($n^2 - 1 = 9\/16$) give rational surfaces (Comp.: $delta = 3$ and $2$), and
$n = 6$ does not.

_What Diophantus did._ He needs the second part $t$ with $(t + 1) : (t - 1)$ a ratio of squares, $t = (w^2 + 1)\/(w^2 - 1)$:
a double cover of the $t$-line. Over it, the places $t = plus.minus 1$ become $w = 0, infinity$, both ramified, so
their residues die. The place $t = 0$ becomes $w^2 + 1$, with residue field $QQ(i)$, where $-1$ is a square. The place
$t = n$ becomes $w^2 = (n + 1)\/(n - 1)$, where $n^2 - 1$ is a square. All four residues die (Comp.), the conic acquires a
section, and its lines through that section are his parametrization. For $n = 6$, Theorem 1 shows that nothing better
exists: a birational parametrization of IV.32 over $QQ$ does not exist, and Diophantus' degree 2 is optimal. The
preprint @preprint (§7) shows that IV.32 is dominated by a rational surface; whether it is itself rational over $QQ$ is
answered here.

= VI.3, VI.4 and VI.5 <sec-VI3>

_Problems._ A right triangle whose area plus a given number $a$ (VI.3), minus $a$ (VI.4), or subtracted from $a$ (VI.5),
is a square. The inventory finds del Pezzo surfaces of degree 4 with two nodes, conjugate over $QQ(sqrt(plus.minus a))$.

_The conic bundle._ Every rational right triangle is $k(t^2 - 1, 2t, t^2 + 1)$, with shape $t$ and scale $k$; its area is
$k^2 t(t^2 - 1)$. Fixing the shape, VI.3 asks for $u^2 - t(t^2 - 1) k^2 = a$, i.e. the conic
$u^2 - t(t^2 - 1) k^2 - a w^2 = 0$ over $QQ(t)$. VI.4 replaces $a$ by $-a$, and VI.5 replaces the area by its negative.

_Residues_ (Comp.): at $t = 0, 1, -1, infinity$ the residue is $a$ for VI.3 and VI.5, and $-a$ for VI.4; elsewhere it is
trivial. Over each of these four shapes the triangle degenerates (a leg is $0$), and the fibre is $u^2 = a w^2$ (resp.
$-a w^2$): two lines over $QQ(sqrt(plus.minus a))$, each through one of the two nodes.

#thm[Theorem 2.][VI.3 and VI.5 with given number $a$ are rational over $QQ$ if and only if $a$ is a square; VI.4 if and only
if $-a$ is a square. For Diophantus' values $a = 5$, $6$, $10$ none of them is rational over $QQ$.]

_Proof._ Diophantus' map (level R) gives rational points for every $a$. If $plus.minus a$ is a square, all residues
vanish ($delta = 0$): the conic has a section and the surface is rational (projecting from a node, now rational, gives
the same). Otherwise $delta = 4$, and Proposition 1(b) applies. #h(1fr) $square$

Diophantus' degree 4 is therefore optimal at his values. His triangle "formed from $m$ and $1\/m$" has shape $t = m^2$,
a double cover that kills the residues at $t = 0$ and $t = infinity$ but not those at $t = plus.minus 1$. The remaining
factor 2 of his degree comes from the further square root in his choice of $c$ (`arithmetica-methods`, §2).

= VI.12--15 <sec-VI12>

_Problems._ A right triangle such that the area plus each leg (VI.12), minus each leg (VI.13), minus the hypotenuse and
a leg (VI.14), or plus the hypotenuse and a leg (VI.15), are squares. The inventory finds geometrically rational surfaces
with a simple elliptic singularity.

_The conic bundle._ Take the triangle $k(2t, t^2 - 1, t^2 + 1)$, with legs $p = 2 k t$ and $b = k(t^2 - 1)$, hypotenuse
$h$, and area $A = k^2 t (t^2 - 1)$. For VI.14 the conditions are $A - h = u^2$ and $A - p = v^2$. Put $k = 1\/s$,
$U = u s$, $V = v s$. Then
$ U^2 = t(t^2 - 1) - (t^2 + 1) s, quad V^2 = t(t^2 - 1) - 2 t s, $
and eliminating $s$ gives the conic
$ (t^2 + 1) V^2 - 2 t U^2 = t (t^2 - 1)(t - 1)^2 $
over $QQ(t)$ (Comp.). VI.15 gives the same conic, and VI.12 and VI.13 give
$2 t V^2 - (t^2 - 1) U^2 = -t(t^2 - 1)(t^2 - 2t - 1)$ (Comp.). The fibre over a fixed shape is thus a conic, a rational
curve. For a fixed shape the two conditions read $u^2 = k(c k - h_0)$ and $v^2 = k(c k - p_0)$, with
$c = t(t^2 - 1)$, $h_0 = t^2 + 1$, $p_0 = 2t$. The intersection of two such quadrics would in general have genus 1; here it
has genus 0, because both branch at $k = 0$.

== VI.12 and VI.13

_Residues_ (Comp.): $-2$ at $t = 0, 1, -1, infinity$, trivial elsewhere. So $delta = 4$.

#thm[Theorem 3.][VI.12 and VI.13 are not rational over $QQ$ (they are rational over $QQ(sqrt(-2))$).]

_Proof._ Diophantus' solutions are rational points, and Proposition 1(b) applies. Over $QQ(sqrt(-2))$ all residues
vanish. #h(1fr) $square$

== VI.14 and VI.15

_Residues_ (Comp.):

#table(columns: (auto, auto, 1fr), stroke: 0.4pt + luma(170), inset: 4pt,
  [*Place*], [*Residue*], [*The fibre there*],
  [$t = 0$], [$2$], [the leg $p$ vanishes; two lines over $QQ(sqrt(2))$],
  [$t = -1$], [$-1$], [the leg $b$ vanishes; two lines over $QQ(i)$],
  [$t = infinity$], [$-2$], [the leg $p$ vanishes again; two lines over $QQ(sqrt(-2))$],
  [$t = 1$, $t^2 + 1$], [$1$], [split or smooth],
)

So $delta = 3$, and by Proposition 1(a) the surface is rational over $QQ$. Here is a direct proof, which also shows _what_
the surface is.

#thm[Theorem 4.][VI.14 and VI.15 are rational over $QQ$. More precisely, their fibration by the shape of the triangle is,
birationally over $QQ$, the pencil of conics in the plane through the four conjugate points $(plus.minus sqrt(2) : plus.minus i : 1)$.]

_Proof._ Consider the pencil of plane conics
$ s (x^2 - 2 z^2) + (y^2 + z^2) = 0, $
which pass through the four points $x = plus.minus sqrt(2) z$, $y = plus.minus i z$. Every point of the plane off these four
lies on exactly one member, so the function field of the plane is $QQ(s)(D)$, with $D$ the generic member, a conic over
$QQ(s)$. The pencil has three degenerate members:
- $s = infinity$: $x^2 = 2 z^2$, two lines over $QQ(sqrt(2))$;
- $s = 0$: $y^2 = -z^2$, two lines over $QQ(i)$;
- $s = 1\/2$: $x^2 + 2 y^2 = 0$, two lines over $QQ(sqrt(-2))$.

With $s = (t + 1)\/(2t)$ these sit over $t = 0, -1, infinity$, exactly as in VI.14. Multiplied by $2t$, the member is
$(t + 1) x^2 + 2t y^2 - 2 z^2 = 0$. Its residues agree with those of the conic of VI.14 at every place (Comp.), so by
Faddeev's theorem the two quaternion algebras differ by a constant algebra. At $t = 2$ both are unramified, and their
Hilbert symbols agree at every place ($-1$ at 2 and 3, $+1$ elsewhere; Comp.), so the constant is $0$. By Witt's theorem
the two conics are isomorphic over $QQ(t)$, hence
$ QQ("VI.14") = QQ(t)(C) tilde.equiv QQ(t)(D) = QQ(PP^2). $
VI.15 has the same conic. #h(1fr) $square$

_What Diophantus did._ He forms the triangle from "similar plane numbers" $kappa^2$ and $1$: the shape $t = kappa^2$. This
double cover is ramified at $t = 0$ and $t = infinity$, and over $t = -1$ it has the place $kappa^2 + 1$ with residue field
$QQ(i)$. It kills all three residues (Comp.). On the cover the conic has a section (his known value $z_0$), and the Lemma
to VI.15 runs along it; that is his map of degree 2. Theorem 4 shows that here a birational parametrization does exist.
Writing it down requires an explicit isomorphism between the two conics over $QQ(t)$. It is given, with the
resulting birational map from the plane to VI.14, in `lean/Arithmetica/Parametrizations.lean` (`VI14_ratParam`),
where it is checked in Lean: a projectivity $M(t)$ of degree 3 in $t$ sends four conjugate sections of the conic bundle,
defined over $QQ(sqrt(2), i)(t)$, to the four points $(plus.minus sqrt(2) : plus.minus i : 1)$. Such a
parametrization goes beyond Diophantus (level M in the terms of the methods note).

= Summary <sec-summary>

#table(columns: (auto, auto, 1fr), stroke: 0.4pt + luma(170), inset: 4pt,
  [*Problem*], [*Rational over $QQ$*], [*Consequence for Diophantus' construction*],
  [IV.32, $n = 6$], [no (Theorem 1)], [degree 2 is optimal; his base change kills all four residues],
  [VI.3, VI.4, VI.5], [no, at his values (Theorem 2)], [degree 4 is optimal],
  [VI.12, VI.13], [no (Theorem 3)], [he finds curves; no birational parametrization exists],
  [VI.14, VI.15], [yes (Theorem 4)], [degree 2 is not optimal; a birational parametrization exists],
)

_Not treated._ The threefolds whose rationality over $QQ$ is open are III.10, III.11, III.15 and III.16 (rational over
$QQ(sqrt(plus.minus a))$ resp. $QQ(i)$), and IV.7 (over $overline(QQ)$). For threefolds there is no analogue of
Iskovskikh's criterion, and these questions are much harder.

#bibliography("arithmetica-inventory.bib", title: "References", style: "springer-mathphys")
