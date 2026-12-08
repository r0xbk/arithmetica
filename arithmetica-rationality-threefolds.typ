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

The inventory proves III.10, III.11, III.15 and III.16 rational over $QQ(sqrt(plus.minus a))$ (with $a = -1$ for III.15 and
III.16), and IV.7 rational over $overline(QQ)$ (Lemmas 3.2 and 3.8 there).

#table(columns: (auto, 1fr, auto), stroke: 0.4pt + luma(170), inset: 4pt,
  [*Problem*], [*Over $QQ$*], [*How*],
  [III.10, III.11 (every $a != 0$)], [rational], [Euler's third number is a section of a conic bundle (Theorem 1)],
  [III.15, III.16], [rational], [the same, after $x |-> x plus.minus 1$ (Theorem 1)],
  [IV.7], [not stably rational, in particular not rational], [a nonzero Brauer class (Theorem 2)],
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

_The conic bundle._ The first condition defines the surface $S : x y + a = u^2$, which is rational over $QQ$: $(x, u)$ are
coordinates, with $y = (u^2 - a)\/x$. For a point of $S$, the other two conditions say $y z + a = v^2$ and
$x z + a = w^2$. Eliminating $z = (v^2 - a)\/y$ leaves the conic
$ x v^2 - y w^2 = a(x - y) $
in $(v, w)$. So III.10 is a conic bundle over $S$. The inventory notes the point $v = w = sqrt(a)$ on it, which gives
rationality over $QQ(sqrt(a))$.

_Euler's section._ In his note to III.10, Heath gives Euler's general solution: if $x y + a = u^2$, take
$z = x + y + 2u$. Then $y z + a = (u + y)^2$ and $x z + a = (u + x)^2$. So $(v, w) = (u + y, u + x)$ is a point of the
conic over the field $QQ(S)$, a rational section (Comp.). It is in fact Diophantus' own device. The "regular" third
number $x + y + 2u$ is the third number of his indeterminate triples in IV.19 ($x + 2$, $x$, $4x + 4$), and of the
Porism in V.3 ("twice their sum minus 1", which equals $x + y + 2u$ there).

#thm[Theorem 1.][For every $a != 0$, III.10 and III.11 are rational over $QQ$, and so are III.15 and III.16. Explicitly:
for $(x, u, lambda)$, put $y = (u^2 - a)\/x$, take the line $v = u + y + s$, $w = u + x + lambda s$ through Euler's point,
let $s$ be its second intersection with the conic, and put $z = (v^2 - a)\/y$. This is a birational map from
$(x, u, lambda)$-space to III.10, with inverse $lambda = (w - u - x)\/(v - u - y)$.]

_Proof._ The map lands on the threefold, its Jacobian matrix has rank 3, and the inverse composes to the identity, all
with $a$ symbolic (Comp.). III.11 is the case $-a$. III.15 and III.16 are the case $a = -1$ after the translations, which
are defined over $QQ$ (Comp.). #h(1fr) $square$

_For the methods note._ Diophantus' own constructions for III.10 and III.11 have degree 4 (`arithmetica-methods.typ`,
§6), and those for III.15 and III.16 degree 2. With his regular third number from IV.19 or V.3, and lines through the
resulting point in each conic, his own methods give a birational parametrization (level T).

= IV.7 <sec-IV7>

_Problem (Heath, p. 170)._ To add the same square $m^2$ to a cube $x^3$ and to a square $y^2$, so that the first sum is a
square and the second a cube: $x^3 + m^2 = d^2$ and $y^2 + m^2 = c^3$. Diophantus' two solutions lie on the surface
where the two cubes coincide, $c = x$ (`arithmetica-methods.typ`, §6).

== A reduction to a surface

#thm[Lemma 1.][IV.7 is birational over $QQ$ to $Sigma times AA^1$, where $Sigma$ is the surface $D^2 = X^3 + (t^2 + 1)^2$.]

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
rational point $T$). That does not yet decide IV.7: a non-rational surface can become rational after multiplying by a
line. The Brauer group decides it.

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

So $"Br"(Sigma)\/"Br"(QQ) != 0$. By stable birational invariance, $Sigma$ is not stably rational. By Lemma 1, IV.7 is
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
