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
  #text(size: 16pt, weight: "bold")[Which of Diophantus' threefolds are rational over $QQ$?]
  #v(2mm)
  #text(size: 10pt)[III.10, III.11, III.15, III.16 and IV.7: an explicit parametrization, and a Brauer class]
  #v(1mm)
  #text(size: 9pt, style: "italic")[companion file: `arithmetica-rationality-threefolds.gp`; output in
  `results/arithmetica-rationality-threefolds-gp.txt`]
]

#v(3mm)

The companion note `arithmetica-rationality.typ` decides which of the geometrically rational _surfaces_ of the
_Arithmetica_ are rational over $QQ$. This note does the same for the five _threefolds_ whose rationality over $QQ$ the
inventory leaves open:
- III.10 and III.11: three numbers whose pairwise products plus (minus) a given number $a$ are squares;
- III.15 and III.16: three numbers whose pairwise products plus (minus) their sum are squares;
- IV.7: the same square added to a cube and to a square makes a square and a cube.

Before this note, the inventory proved III.10, III.11, III.15 and III.16 rational over $QQ(sqrt(plus.minus a))$ (with
$a = -1$ for III.15 and III.16), and IV.7 rational over $overline(QQ)$ (Lemmas 3.2 and 3.8 there); it now records the
results below.

#table(columns: (auto, auto, 1fr), stroke: 0.4pt + luma(170), inset: 4pt,
  [*Problem*], [*Over $QQ$*], [*How*],
  [III.10, III.11 (every $a != 0$)], [rational], [a conic bundle over a rational quadric, with the quadric of regular triples as a section (Theorem 1)],
  [III.15, III.16], [rational], [the same, after $x |-> x plus.minus 1$ (Theorem 1)],
  [IV.7], [not stably rational,\ so not rational], [a nonzero Brauer class (Theorem 2)],
)

So the guess "not rational" is wrong for the first four and right, in the strongest form, for IV.7. For surfaces,
Iskovskikh's criterion decided everything (companion note, §4). For threefolds there is no such criterion, and the two
directions need different tools. Rationality is shown by writing down a parametrization. Non-rationality is shown by
an invariant that rational varieties do not have; the one used here is the Brauer group (§1.2), which even rules out
stable rationality.

= Two tools for threefolds <sec-tools>

== Rationality: a conic bundle with a section

If a threefold $X$ maps to a rational surface $S$ with conics as fibres, then $QQ(X) = QQ(S)(C)$ with $C$ the generic
fibre, a conic over the field $QQ(S)$. If $C$ has a point over $QQ(S)$ (a rational section), then
$C tilde.equiv PP^1$ over $QQ(S)$. In that case $QQ(X) = QQ(S)(lambda)$, and $X$ is rational over $QQ$ as $S$ is. So for
rationality it is enough to find one rational section. This is the argument of §2.

== Non-rationality: the Brauer group

Here are the relevant notions, in increasing strength.
- $X$ is _rational_ over $QQ$ if $QQ(X) tilde.equiv QQ(x_1, dots, x_n)$.
- $X$ is _stably rational_ if $X times PP^m$ is rational for some $m$, i.e. $QQ(X)(y_1, dots, y_m)$ is purely
  transcendental. Over $QQ$ there are stably rational surfaces that are not rational @bctssd, so this is a genuinely
  weaker property.

For a smooth projective variety $X$ over $QQ$ the _Brauer group_ $"Br"(X)$ consists of the classes of central simple
algebras (for us, quaternion algebras) over $QQ(X)$ that are _unramified_: their residue at every divisor of $X$ is
trivial. The residue at a divisor $V$ is defined exactly as over $QQ(t)$ (companion note, §3). For a quaternion algebra
$(alpha, beta)$ it is the class of $(-1)^(v(alpha) v(beta)) alpha^(v(beta)) beta^(-v(alpha))$ in $kappa(V)^* \/ kappa(V)^(*2)$,
with $v$ the order of vanishing along $V$ and $kappa(V)$ the function field of $V$. The constant algebras $"Br"(QQ)$
are always unramified.

#thm[Theorem (stable birational invariance).][$"Br"(X)\/"Br"(QQ)$ depends only on the stable birational class of
$X$, and it is $0$ for projective space. So if $"Br"(X) != "Br"(QQ)$, $X$ is not stably rational over $QQ$, and in
particular not rational. (See @colliot-skorobogatov.)]

This is the obstruction that Artin and Mumford used, over $CC$, for their unirational non-rational threefolds
@artin-mumford. Over $QQ$, for a geometrically rational $X$, every class in $"Br"(X)$ becomes trivial over $overline(QQ)$,
and $"Br"(X)\/"Br"(QQ)$ is computed by Galois cohomology. We shall not need that, because the class in §3 is written down
and checked by hand.

== Brauer classes on a conic bundle surface

The class of §3 lives on a surface $Sigma$ fibred in conics over the line, with generic fibre a conic $C$ over $QQ(t)$
whose quaternion algebra is $gamma in "Br"(QQ(t))$. A class $beta in "Br"(QQ(t))$ pulls back to $QQ(Sigma) = QQ(t)(C)$,
and two facts decide whether the pull-back is unramified and non-trivial.

#thm[Theorem (Witt, Amitsur).][The kernel of $"Br"(QQ(t)) -> "Br"(QQ(t)(C))$ consists of $0$ and $gamma$. (See
@gille-szamuely, Ch. 5.)]

#thm[Criterion (conic bundles over the line).][The pull-back of $beta$ to $Sigma$ is unramified if and only if, at
every place $P$ of $QQ(t)$, the residue $partial_P (beta)$ is trivial or equal to $partial_P (gamma)$. (See
@colliot-skorobogatov.)]

The reason is visible in the fibres. Over a place where $gamma$ is unramified the fibre is a smooth conic, a curve over
$kappa(P)$ in which $kappa(P)$ is algebraically closed, so the residue of $beta$ along it is $partial_P (beta)$ itself and
must be trivial. Over a ramified place with residue $r$ the fibre is two lines, defined only over $kappa(P)(sqrt(r))$,
and there $r$ becomes a square: so the residue of $beta$ along the lines is trivial if $partial_P (beta)$ is $1$ or $r$.
Divisors that dominate the line see no residue at all, since $beta$ comes from $QQ(t)$.

= III.10, III.11, III.15 and III.16 <sec-III10>

_Problems (Heath, pp. 159--165)._ III.10: three numbers whose pairwise products plus $a$ are squares,
$x y + a = u^2$, $y z + a = v^2$, $z x + a = w^2$. III.11 is the same with $-a$. III.15 and III.16 ask for $x y plus.minus (x + y)$
etc. to be squares. Since $(x + 1)(y + 1) - 1 = x y + x + y$, III.15 is III.10 with $a = -1$ in the variables
$x + 1, y + 1, z + 1$, and III.16 likewise with $x - 1$ etc.

_The threefold._ III.10 is the threefold $X subset AA^6$ of triples $(x, y, z)$ together with the three square roots,
$ x y + a = u^2, quad y z + a = v^2, quad z x + a = w^2. $
Changing the signs of $u$, $v$, $w$, and permuting $x$, $y$, $z$ (and $u$, $v$, $w$ with them), are automorphisms of $X$
over $QQ$. The theorem states the geometry that makes $X$ rational; the formulas are in the proof.

#thm[Theorem 1.][Let $a != 0$.
+ _A conic bundle._ Forgetting the third number, $pi : X -> S$, $(x, y, z, u, v, w) |-> (x, y, u)$, maps $X$ onto the
  surface $S : x y + a = u^2$ of admissible pairs, and its generic fibre is a smooth conic over $QQ(S)$.
+ _A rational base._ $S$ is a smooth quadric surface, rational over $QQ$.
+ _A section._ The _regular triples_
  $ Q(x, y, z) := x^2 + y^2 + z^2 - 2 x y - 2 y z - 2 z x = 4a, $
  with the square roots $u = (z - x - y)\/2$, $v = (x - y - z)\/2$, $w = (y - z - x)\/2$, form a smooth quadric surface
  $R subset X$, and $pi$ maps $R$ isomorphically onto $S$. So $R$ is a section of $pi$ defined over $QQ$: it meets the
  conic over each pair in exactly one point.
+ _Projection from the section._ Hence $X$ is birational over $QQ$ to $S times PP^1$, and so to $PP^3$. A point $p$
  of $X$ goes to the pair $pi(p)$ and to the line, in the conic $pi^(-1)(pi(p))$, through $p$ and the point of $R$.
So III.10 and III.11 are rational over $QQ$ for every $a$, and so are III.15 and III.16, which are III.10 with $a = -1$
after $x |-> x plus.minus 1$ etc.]

_Proof._ (a) Over a point $(x, y, u)$ of $S$ with $y != 0$ the fibre is given by $y z + a = v^2$ and $x z + a = w^2$.
These are linear in $z$; eliminating $z = (v^2 - a)\/y$ identifies the fibre with the conic
$ x v^2 - y w^2 = a(x - y) $
in the $(v, w)$-plane. Its diagonal form $chevron.l x, -y, -a(x - y) chevron.r$ is non-degenerate when
$x y (x - y) != 0$, so the conic is smooth there. The fibre does not involve $u$: it is the conic over the pair
$(x, y)$, whichever root is chosen.

(b) The gradient $(y, x, -2u)$ of $x y - u^2$ vanishes only at the origin, which is not on $S$, so $S$ is smooth. Its
equation is linear in $y$, so the projection $(x, y, u) |-> (x, u)$ is birational, with inverse $y = (u^2 - a)\/x$.

(c) The form $Q$ is symmetric, and
$ Q(x, y, z) = (z - x - y)^2 - 4 x y = (x - y - z)^2 - 4 y z = (y - z - x)^2 - 4 z x $
(Comp.). So on $Q = 4a$ the numbers $x y + a$, $y z + a$, $z x + a$ are the squares of the given roots, and $R$ lies in
$X$. The Gram matrix of $Q$ has determinant $-4$, so $R$ is a smooth quadric for $a != 0$. The inverse of $pi|_R$ is
$z = x + y + 2u$: indeed $Q(x, y, x + y + 2u) = 4(u^2 - x y)$, which is $4a$ on $S$ (Comp.). Over the pair $(x, y, u)$,
$R$ meets the fibre in the point
$ z = x + y + 2u, quad (v, w) = (-(u + y), -(u + x)). $

(d) A smooth conic over a field $K$ with a $K$-point $p_0$ is isomorphic to $PP^1_K$: the lines through $p_0$ are
parametrized by their slope $lambda$, and each meets the conic in exactly one further point. Take $K = QQ(S)$ and $p_0$
the point of $R$. Then $QQ(X) = QQ(S)(lambda) = QQ(x, u, lambda)$. Explicitly: put $y = (u^2 - a)\/x$,
$v_0 = -(u + y)$ and $w_0 = -(u + x)$. The line $v = v_0 + s$, $w = w_0 + lambda s$ meets the conic again at one value
of $s$, rational in $(x, u, lambda)$, and then $z = (v^2 - a)\/y$. The inverse is $lambda = (w - w_0)\/(v - v_0)$. The
map lands on $X$, its Jacobian matrix has rank 3, and the inverse composes to the identity, all with $a$ symbolic
(Comp.). III.11 is the case $-a$. For III.15 and III.16 the translations are defined over $QQ$ (Comp.).
#h(1fr) $square$

_Euler and Diophantus._ The point of $R$ over a pair is Euler's general solution, in Heath's note to III.10: if
$x y + a = u^2$, the third number $z = x + y + 2u$ makes $y z + a = (u + y)^2$ and $x z + a = (u + x)^2$. It is also
Diophantus' own: the "regular" third number of his indeterminate triples in IV.19 ($x + 2$, $x$, $4x + 4$), and of the
Porism in V.3 ("twice their sum minus 1", which equals $x + y + 2u$ there). As an equation in $z$, $Q(x, y, z) = 4a$ has
the two roots $z = x + y plus.minus 2u$: the two regular third numbers of a pair.

_The other sections._ The part of $X$ over the quadric $Q = 4a$ in the space of triples consists of eight surfaces, one
for each choice of signs of the three roots; the sign changes of $u$, $v$, $w$ permute them. All eight are sections of $pi$
defined over $QQ$, and together they meet the conic over $(x, y, u)$ in the eight points with $z = x + y plus.minus 2u$.
Since $Q$ is symmetric and the roots are permuted along with $x$, $y$, $z$, the surface $R$ is at the same time a section
of the three conic bundles obtained by forgetting $x$, $y$ or $z$. The inventory used a different surface: the plane
$z = 0$ of degenerate triples. It meets each conic in the four points $(v, w) = (plus.minus sqrt(a), plus.minus sqrt(a))$,
which are defined only over $QQ(sqrt(a))$.

_Why there is a section._ By Witt's theorem (companion note, §2), a conic has a point exactly when its quaternion
algebra is split. By (a), the conic over a pair does not depend on the root $u$, so it is already defined over the
field $QQ(x, y)$ of all pairs, and $X$ is pulled back from a conic bundle over the plane of pairs.

#thm[Lemma 1.][Over $QQ(x, y)$ the conic $x v^2 - y w^2 = a(x - y)$ has the class $(a, x y)$. This class is not split
over $QQ(x, y)$ unless $a$ is a square, and it is split over $QQ(S) = QQ(x, y)(sqrt(x y + a))$.]

_Proof._ The conic $alpha X^2 + beta Y^2 + gamma Z^2 = 0$ has the class $(-alpha gamma, -beta gamma)$. Here that is
$(a A, a B)$ with $A = x(x - y)$ and $B = -y(x - y)$. By bilinearity, and since $(a, a) = (a, -1)$,
$ (a A, a B) = (a, -A B) + (A, B). $
Now $-A B = x y (x - y)^2$, so the first term is $(a, x y)$. And $(A, B) = 0$, because $A + B = (x - y)^2$ is a square:
$B = (x - y)^2 - A$ is a norm from $QQ(x, y)(sqrt(A))$. So the class is $(a, x y)$. Its residue along $x = 0$ is the
class of $a$ in $QQ(y)^* \/ QQ(y)^(*2)$, which is non-trivial unless $a$ is a square in $QQ$. On $S$, $x y = u^2 - a$ is
the norm of $u + sqrt(a)$ from $QQ(S)(sqrt(a))$, so $(a, x y) = 0$ there. #h(1fr) $square$

(A sampled check of the class, comparing Hilbert symbols at random rational $a$, $x$, $y$, is in the gp file.) So the
conic bundle over the plane of pairs has no rational section (for $a$ not a square). The first condition, "$x y + a$ is
a square", passes to the double cover $S$ of the plane, and that is exactly what kills the class. The surface $R$ is an
explicit witness of this.

_For the methods note._ Diophantus' own constructions for III.10 and III.11 have degree 4 (`arithmetica-methods.typ`,
§6), and those for III.15 and III.16 degree 2. With his regular third number from IV.19 or V.3, and lines through the
resulting point in each conic, his own methods give a birational parametrization (level T).

= IV.7 <sec-IV7>

_Problem (Heath, p. 170)._ To add the same square $m^2$ to a cube $x^3$ and to a square $y^2$, so that the first sum is a
square and the second a cube: $x^3 + m^2 = d^2$ and $y^2 + m^2 = c^3$. Diophantus' two solutions lie on the surface
where the two cubes coincide, $c = x$ (`arithmetica-methods.typ`, §6).

== A reduction to a surface

#thm[Lemma 2.][IV.7 is birational over $QQ$ to $Sigma times AA^1$, where $Sigma$ is the surface $D^2 = X^3 + (t^2 + 1)^2$.]

_Proof._ The second equation, $y^2 + m^2 = c^3$, is solved by $m = (t^2 + 1) s^3$, $c = (t^2 + 1) s^2$, $y = t m$, with
inverse $t = y\/m$, $s = m\/c$. Put $x = s^2 X$ and $d = s^3 D$. Then the first equation becomes
$s^6 (X^3 + (t^2 + 1)^2 - D^2) = 0$. So the coordinates $(t, X, D, s)$ identify IV.7 with $Sigma times AA^1_s$
(Comp.). #h(1fr) $square$

So IV.7 is rational if $Sigma$ is, and IV.7 is stably rational exactly when $Sigma$ is. Over $overline(QQ)$, $Sigma$ is
rational (inventory, Lemma 3.8), and over $QQ$ everything depends on $Sigma$.

== The surface $Sigma$

$Sigma$ is a rational elliptic surface over the $t$-line. Its fibres are the curves $D^2 = X^3 + b$ with $j = 0$, and it
has three singular fibres of Kodaira type IV, at $t = plus.minus i$ and at $t = infinity$ (Comp.). It has the 3-torsion section
$T = (X, D) = (0, t^2 + 1)$. Lines through $T$ in each fibre give a conic bundle structure: on the line
$D = (t^2 + 1) + mu X$, the equation of $Sigma$ becomes, after dividing by $X$,
$ X^2 - mu^2 X - 2 mu (t^2 + 1) = 0 $
(Comp.). For fixed $mu$ this is a conic in $(X, t)$, so $Sigma$ is a conic bundle over the $mu$-line. Completing the
square, the generic fibre is $(X - mu^2\/2)^2 - 2 mu t^2 - mu(mu^3 + 8)\/4 = 0$, with quaternion algebra
$gamma = (2 mu, mu(mu^3 + 8))$ over $QQ(mu)$.

_Residues_ (Comp.):

#table(columns: (auto, auto, 1fr), stroke: 0.4pt + luma(170), inset: 4pt,
  [*Place*], [*Residue of $gamma$*], [*Remark*],
  [$mu = 0$], [$-1$], [two lines over $QQ(i)$],
  [$mu = -2$], [$-1$], [two lines over $QQ(i)$],
  [$mu^2 - 2mu + 4$], [$-1$], [residue field $QQ(sqrt(-3))$, which does not contain $i$; a pair of conjugate fibres],
  [$mu = infinity$], [$1$], [],
)

So $delta = 1 + 1 + 2 = 4$. By Proposition 1(b) of the companion note, $Sigma$ is not rational over $QQ$ ($Sigma$ has the
rational point $T$). That does not yet decide IV.7, because rationality of surfaces is not a stable property: some non-rational
surfaces become rational after multiplying by a projective space (`arithmetica-stable-rationality.typ`; whether a line
can suffice is not known). The Brauer group decides it.

== The Brauer class

All residues of $gamma$ are $-1$, so over $QQ(i)$ the conic splits, and $gamma = (-1, mu(mu^3 + 8))$ up to a constant
algebra (both have the same residues; Comp.). Consider instead
$ beta = (-1, mu(mu + 2)) in "Br"(QQ(mu)). $
Its residues are $-1$ at $mu = 0$ and at $mu = -2$, and trivial elsewhere, including at $mu = infinity$ (where
$mu(mu + 2)$ has even order) and at $mu^2 - 2mu + 4$.

#thm[Theorem 2.][The class $beta$ is unramified on $Sigma$, and its image in $"Br"(Sigma)$ is not constant. Hence
$"Br"(Sigma) != "Br"(QQ)$, and $Sigma$ and IV.7 are not stably rational over $QQ$; in particular IV.7 is not rational
over $QQ$.]

_Proof._ _Unramified._ By the criterion of §1.3, check each place. At $mu = 0$ and $mu = -2$, $partial(beta) = -1 = partial(gamma)$.
At every other place, $partial(beta) = 1$. So $beta$ is unramified on $Sigma$ (Comp.: all places checked).

_Not constant._ If the image of $beta$ were a constant $c in "Br"(QQ)$, then $beta - c$ would lie in the kernel
$\{0, gamma\}$ of Witt and Amitsur. But $beta - c$ has the non-trivial residue $-1$ at $mu = 0$, so it is not $0$. And
$beta - c - gamma$ has the residue of $gamma$ at $mu^2 - 2mu + 4$ (residues are classes modulo squares), namely $-1$, which is not a square in $QQ(sqrt(-3))$,
so it is not $0$ either (Comp.).

So $"Br"(Sigma)\/"Br"(QQ) != 0$. By stable birational invariance, $Sigma$ is not stably rational. By Lemma 2, IV.7 is
stably birational to $Sigma$, so IV.7 is not stably rational, and not rational. #h(1fr) $square$

_The geometry behind it._ Over $QQ(i)$ all degenerate fibres of $Sigma$ split, and so does $beta$. The class $beta$
records the arithmetic of $i$: it pairs the two degenerate fibres over $mu = 0$ and $mu = -2$, whose lines are
interchanged by $i |-> -i$. Over $overline(QQ)$, $Sigma$ is rational and $beta$ vanishes.

= Summary <sec-summary>

#table(columns: (auto, auto, 1fr), stroke: 0.4pt + luma(170), inset: 4pt,
  [*Problem*], [*Over $QQ$*], [*Inventory before*],
  [III.10, III.11], [rational (Theorem 1)], [rational over $QQ(sqrt(plus.minus a))$],
  [III.15, III.16], [rational (Theorem 1)], [rational over $QQ(i)$],
  [IV.7], [not stably rational (Theorem 2)], [rational over $overline(QQ)$],
)

_Not treated._ Whether IV.7 is unirational over $QQ$. Diophantus' own constructions give only a surface in it, the locus
where the two cubes coincide.

#bibliography("arithmetica-inventory.bib", title: "References", style: "springer-mathphys")
