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
#let sq = $square$

#align(center)[
  #text(size: 16pt, weight: "bold")[Which rational points do Diophantus' solutions give?]
  #v(2mm)
  #text(size: 10pt)[The constructions of the _Arithmetica_, read as maps to the varieties of its
  problems]
  #v(1mm)
  #text(size: 9pt, style: "italic")[companion file: `arithmetica-methods.gp`; output in
  `results/arithmetica-methods-gp.txt`. Work in progress.]
]

#v(3mm)

For every problem of the _Arithmetica_ the note `arithmetica-inventory.typ` determines the variety
$X$ that it defines. This note asks a second question, as in the preprint @preprint: which
rational points of $X$ does Diophantus' own construction give? Diophantus gives a single
solution, but his method usually gives many more, and often a parametrization of $X$ or of a
curve on it. The preprint answered the question for six problems (II.20, II.31, III.17, IV.18,
IV.32, V.29). This note extends it, starting with the problems whose geometry needed an argument in
the inventory.

= Conventions <sec-conv>

#note[*Working assumptions.* The aim is to understand Diophantus' arguments in terms of modern
algebraic geometry. Everything in this section is a tool for that purpose, and provisional: the
two rules of the preprint, the levels of interpretation, and the classes of outcomes. They will be
revised when a problem calls for it. Even the assumption that each of Diophantus' constructions
amounts to a rational map from an affine space to $X$ is a working assumption.]

*From a solution to a map.* The preprint @preprint (§1) reads Diophantus' solutions by two rules:
#enum(numbering: "(i)",
  [at each point where Diophantus makes a seemingly arbitrary choice, substitute a general
  parameter;],
  [at each point where he chooses a quantity subject to a condition that the text alludes to,
  substitute the generic solution of that condition, in the generality in which the _Arithmetica_
  itself can solve it.])

Rule (ii) is recursive, with rule (i) as its base case. The result is assumed to be a rational map
$phi : AA^m arrow.r.dashed X$ over $QQ$, and the points obtained are $phi(QQ^m)$ (where $phi$ is defined).

*Given numbers.* Many problems contain a "given number", and Diophantus always picks a value for
it (12 in V.1, 6 in IV.32). We assume that he means the problem in general, and that he picks a
value only for ease of exposition, since his notation allows only one unknown at a time. So a
given number is a parameter of the variety: $X$ becomes a family $X_a$, and we also record any
condition on $a$ that the construction needs.

*Faithfulness.* The _Arithmetica_ is a textbook: Diophantus expects his readers to learn from his
examples. So applying his own ideas where he does not tell us to stays faithful to the work, but
adding ideas of our own does not. The rules leave room for interpretation, and how much of it is
acceptable is not settled here. Instead every problem is read at up to four levels, and the outcome
is reported at each level where it differs. The levels are a provisional classification:

#table(columns: (auto, 1fr), stroke: 0.4pt + luma(170), inset: 4pt,
  [*Level*], [*What is allowed*],
  [L (literal)], [Diophantus' steps in their general form. A number is a parameter (rule (i)) if his
    later steps work for every value of it, and a condition that the text states is solved
    generically (rule (ii)). Any other number keeps his value.],
  [R (implicit)], [as L, and rule (ii) also for a condition that his steps need but the text does
    not state.],
  [T (transferred)], [as R, and a step may be replaced by one of Diophantus' own methods from another
    problem, which is cited.],
  [M (modern)], [anything beyond the _Arithmetica_, such as the group law on an elliptic curve or
    Fermat's iteration. Reported separately, and never credited to Diophantus.],
)

*Outcomes.* For each level, with $X$ of dimension $d$, provisionally:

#table(columns: (auto, 1fr, auto), stroke: 0.4pt + luma(170), inset: 4pt,
  [*Outcome*], [*Meaning*], [*In the preprint*],
  [birational], [$phi$ is dominant and birational, so $X$ is rational over $QQ$ and $phi$ reaches all
    rational points of a dense open subset], [II.20, II.31],
  [degree $n$], [$phi$ is dominant of degree $n > 1$: the points obtained are dense but form a thin set], [IV.32 ($n = 2$)],
  [subvariety], [the image is a proper subvariety, such as a rational curve], [III.17, IV.18, V.29],
  [failure], [the construction works only for special values; we record where Diophantus' own
    way out leads], [],
)

In III.17 the image is a section of an elliptic fibration, and the preprint shows that it has
infinite order, so that its multiples are Zariski dense. Multiples on an elliptic curve are not in
the _Arithmetica_, so in this note that is a level-M fact, and the outcome is a curve.

*Status labels.* As in the inventory: a Lemma is proved by hand, and "Comp." marks an exact
computation in `arithmetica-methods.gp`. For each map it checks that $phi$ lands on $X$, the rank
of its Jacobian matrix over $QQ("parameters")$ (equal to $dim X$ exactly when $phi$ is dominant,
since $X$ is irreducible), an inverse map where $phi$ is birational, and that Diophantus' values of
the parameters give his numbers. Where $phi$ is not birational, its degree is computed exactly at
the generic point: all parameter values mapping to $phi("generic parameters")$ are found, over the
function field, and counted.

*Sources.* The solutions are read in Heath @heath, and checked in Tannery's Greek text @tannery
where a reading depends on the wording. Plain-text copies of both are in `sources/`.

= Quartic del Pezzo surfaces <sec-dp4>

The twelve problems II.20--25, II.30, IV.13, IV.32 and VI.3--5 define quartic del Pezzo surfaces
(inventory, §2.1). II.20 and IV.32 are in the preprint and serve as a calibration.

== II.20 <sec-II20>

_Problem._ To find two numbers such that the square of either added to the other gives a square:
$A^2 + B = u^2$, $B^2 + A = v^2$, for the numbers $A, B$.

_Solution (Heath, p. 152)._ The numbers $x$, $2x + 1$ satisfy the first condition. The second gives
$4x^2 + 5x + 1 = (2x - 2)^2$, so $x = 3\/13$, and the numbers are $3\/13$, $19\/13$.

_Map._ The first choice is $B = 2 lambda A + lambda^2$ with $u = A + lambda$, the second
$v = 2 lambda A + mu$ (rule (i) twice, as in the preprint). Then
$ A = (mu^2 - lambda^4) / (4 lambda^3 - 4 lambda mu + 1), quad B = 2 lambda A + lambda^2, quad u = A + lambda, quad v = 2 lambda A + mu, $
with inverse $lambda = u - A$, $mu = v - 2 lambda A$. Diophantus has $(lambda, mu) = (1, -2)$.

#note[The preprint prints the denominator as $4 lambda^3 - 2 lambda mu + 1$. That is a slip:
$(2 lambda A + mu)^2 = 4 lambda^2 A^2 + 4 lambda mu A + mu^2$, and only the corrected formula gives
Diophantus' $3\/13$.]

_Outcome: birational_ at level L (Comp.). Geometrically, $u - A = lambda$ is a conic bundle on $X$,
and $v = 2 lambda A + mu$ is the pencil of lines through the point at infinity of the fibre.

== II.21 <sec-II21>

_Problem._ To find two numbers such that the square of either minus the other gives a square:
$A^2 - B = u^2$, $B^2 - A = v^2$. (Over $QQ$ this is isomorphic to II.20; inventory, Lemma 3.1.)

_Solution (Heath, p. 152)._ The numbers $x + 1$, $2x + 1$ satisfy the first condition, as
$(x + 1)^2 - (2x + 1) = x^2$. The second gives $4x^2 + 3x = 9x^2$, so $x = 3\/5$, and the numbers
are $8\/5$, $11\/5$.

_Analysis._ The first choice is again a fibre of a conic bundle: $A = x + lambda$,
$B = 2 lambda x + lambda^2$ gives $A^2 - B = x^2$, so $u = x$ and $A - u = lambda$. The second
condition becomes the conic
$ v^2 = 4 lambda^2 x^2 + (4 lambda^3 - 1) x + lambda^4 - lambda. $
Diophantus' square $9x^2 = (mu x)^2$ is the pencil of lines through the point $x = v = 0$ of this
conic. That point exists only because the constant term $lambda^4 - lambda$ vanishes at his
$lambda = 1$. So for general $lambda$ his second step fails: it gives a quadratic equation for $x$.
The three levels differ.
- _Level L._ The value $lambda = 1$ is needed by the second step and is not stated as a condition,
  so it is kept, and only $mu$ is free. Then the map
  $mu |-> (x + 1, 2x + 1, x, mu x)$ with $x = 3\/(mu^2 - 4)$ parametrizes the single conic
  $A - u = 1$. _Outcome: subvariety_ (a conic; Comp.).
- _Level R._ The value $lambda = 1$ is a choice subject to the condition that makes the second step work,
  namely that $lambda^4 - lambda$ be a square, and rule (ii) asks for the generic solution of
  $s^2 = lambda^4 - lambda$. With $lambda = 1\/t$ and $t = -T$ this is the elliptic curve
  $Y^2 = T^3 + 1$, which has rank 0 and six torsion points (Euler; Comp.). So
  $lambda in {0, 1, -1\/2, infinity}$, and the construction gives three conics. For $lambda = -1\/2$
  the numbers are $x - 1\/2$ and $1\/4 - x$, never both positive, and $lambda = 0$ gives $B = 0$.
  With Diophantus' positivity only his $lambda = 1$ remains, as at level L.

- _Level T._ The value $lambda = 1$ is only for exposition, and the second step is done for general
  $lambda$ by Diophantus' method of II.20, with the square $(2 lambda x + nu)^2$, which uses the point at infinity of the conic.
  Then $x = (nu^2 - lambda^4 + lambda)\/(4 lambda^3 - 4 lambda nu - 1)$, with inverse
  $lambda = A - u$, $nu = v - 2 lambda u$. _Outcome: birational_ (Comp.).

So II.21 gives a conic at levels L and R, and a birational parametrization at level T.

== II.22 and II.23 <sec-II22>

_Problems._ To find two numbers such that the square of either added to (II.22), or minus (II.23),
the sum of both gives a square: $A^2 plus.minus (A + B) = u^2$, $B^2 plus.minus (A + B) = v^2$.

_Solutions (Heath, p. 152)._ In both the numbers are $x$, $x + 1$, which satisfy one condition. Then
II.22 needs $x^2 + 4x + 2 = (x - 2)^2$, so $x = 1\/4$ and the numbers are $1\/4$, $5\/4$; and II.23
needs $x^2 - 2x - 1 = (x - 3)^2$, so $x = 5\/2$ and the numbers are $5\/2$, $7\/2$.

_Maps._ As in II.20 the first choice is a fibre of a conic bundle, and the second square cancels
the leading term:
- II.22: $A = x$, $A^2 + A + B = (x + lambda)^2$, so $B = (2 lambda - 1) x + lambda^2$, and
  $v = (2 lambda - 1) x + mu$; Diophantus has $(lambda, mu) = (1, -2)$. Inverse: $lambda = u - A$,
  $mu = v - (2 lambda - 1) A$.
- II.23: $A = x$, $B^2 - A - B = (B - lambda)^2$, so $B = (x + lambda^2)\/(2 lambda - 1)$, and
  $u = x + mu$; Diophantus has $(lambda, mu) = (1, -3)$. Inverse: $lambda = B - v$, $mu = u - A$.

_Outcome: birational_ at level L, for both (Comp.).

== II.24 and II.25 <sec-II24>

_Problems._ To find two numbers such that either added to (II.24), or subtracted from (II.25), the
square of their sum gives a square: $(A + B)^2 plus.minus A = u^2$, $(A + B)^2 plus.minus B = v^2$.

_Solutions (Heath, p. 153)._ II.24: since $1 + 3$ and $1 + 8$ are squares, the numbers are $3x^2$,
$8x^2$ and their sum is $x$; so $11 x^2 = x$, $x = 1\/11$, and the numbers are $3\/121$, $8\/121$.
II.25: since $16 - 12$ and $16 - 7$ are squares, the numbers are $12x^2$, $7x^2$ and their sum is
$4x$; so $19x^2 = 4x$, $x = 4\/19$, and the numbers are $192\/361$, $112\/361$.

_Maps._ The conditions on $3, 8$ and on $12, 7$ are stated, so rule (ii) applies, and the $16$ is
free.
- II.24: $3 = s^2 - 1$, $8 = t^2 - 1$; the numbers are $(s^2 - 1) x^2$, $(t^2 - 1) x^2$ with sum $x$,
  so $x = 1\/(s^2 + t^2 - 2)$. Diophantus has $(s, t) = (2, 3)$. Inverse: $s = u\/(A + B)$,
  $t = v\/(A + B)$.
- II.25: $16 = k^2$, $12 = k^2 - s^2$, $7 = k^2 - t^2$; the numbers are $(k^2 - s^2) x^2$,
  $(k^2 - t^2) x^2$ with sum $k x$. Scaling $(k, s, t)$ does not change the numbers, so $k = 1$, and
  $x = 1\/(2 - s^2 - t^2)$. Diophantus' $(k, s, t) = (4, 2, 3)$ becomes $(s, t) = (1\/2, 3\/4)$.
  Inverse: $s = u\/(A + B)$, $t = v\/(A + B)$.

_Outcome: birational_ at level L, for both (Comp.). The device is the one of II.31 in the preprint:
the unknown enters as the scale $x^2$ of the numbers, so that the last equation is linear.

== II.30 <sec-II30>

_Problem._ To find two numbers such that their product plus or minus their sum gives a square:
$A B + A + B = u^2$, $A B - A - B = v^2$.

_Solution (Heath, p. 154)._ Since $m^2 + n^2 plus.minus 2 m n$ is a square, take $m, n = 2, 3$, the
product $13 x^2$ and the sum $12 x^2$. The product being $13 x^2$, let the numbers be $x$, $13 x$. Then
$14 x = 12 x^2$, $x = 7\/6$, and the numbers are $7\/6$, $91\/6$.

_Map._ $m$, $n$ and the split of the product are free: the numbers are $kappa x$ and
$(m^2 + n^2) x \/ kappa$, with sum $2 m n x^2$, so $x = (kappa + (m^2 + n^2)\/kappa)\/(2 m n)$. Scaling
$(m, n, kappa)$ does not change the numbers, so $n = 1$, and Diophantus' $(m, n, kappa) = (2, 3, 1)$
becomes $(m, kappa) = (2\/3, 1\/3)$. Then $u = (m + 1) x$, $v = (m - 1) x$, and the inverse is
$m = (u + v)\/(u - v)$, $kappa = 2A\/(u - v)$.

_Outcome: birational_ at level L (Comp.).


== IV.13 <sec-IV13>

_Problem._ To find two numbers such that either, or their sum, or their difference, added to
unity gives a square: $A + 1 = r^2$, $B + 1 = s^2$, $A + B + 1 = w^2$, $B - A + 1 = z^2$.

_Solution (Heath, p. 174)._ The first number is any square less 1, say $9x^2 + 6x = (3x + 1)^2 - 1$.
The difference $9x^2 + 6x$ of the squares $B + 1$ and $A + B + 1$ is split into the factors $9x + 6$
and $x$, which gives $B + 1 = (4x + 3)^2$ and $A + B + 1 = (5x + 3)^2$. The last condition is
$7x^2 + 18x + 9 = (3 - 3x)^2$, so $x = 18$, and the numbers are $3024$, $5624$.

_Map._ The last step cancels the constant term $9$. For the general square $(alpha x + beta)^2$ that
works only with $beta = 1$, although the text says "any square"; so level L keeps $beta = 1$, and
$alpha$ can be absorbed into $x$. Then $A = x(x + 2)$, the factors are $kappa (x + 2)$ and
$x \/ kappa$ (Diophantus' $kappa = 3$, after $x |-> x\/3$), the constant term of $B - A + 1$ is $kappa^2$,
and the last square is $(kappa + nu x)^2$ (Diophantus' $nu = -1$). The inverse is $x = r - 1$,
$kappa = x\/(w - s)$, $nu = (z - kappa)\/x$.

_Outcome: birational_ at level L (Comp.). This fits the geometry: the two nodes of the surface are
rational points (inventory, Cert. A), and projecting from one of them already shows that it is
rational over $QQ$.

== IV.32 <sec-IV32>

_Problem._ To divide a given number $n$ into three parts such that the product of the first two,
plus or minus the third, gives a square: $P_1 + P_2 + P_3 = n$, $P_1 P_2 - P_3 = u^2$,
$P_1 P_2 + P_3 = v^2$.

_Solution (Heath, pp. 190--191; the preprint, §7)._ With $n = 6$, the second part $2$ leads to a double equation
that cannot be solved, as the ratio of its linear coefficients is not a square. So Diophantus asks
for a second part $P_2$ with $(P_2 + 1) : (P_2 - 1)$ the ratio of two squares, takes $4 : 1$, so
$P_2 = 5\/3$. The double equation $260 - 24x = sq$, $65 - 24x = sq$ is then solved by splitting the
difference $195 = 15 dot 13$, and the parts are $5\/3$, $5\/3$, $8\/3$.

_Map._ The condition on $P_2$ is stated, so at level L
$P_2 = (t^2 + 1)\/(t^2 - 1)$. With $D = P_2 (n - P_2)$ the double equation becomes
$t^2 v^2 - u^2 = (t^2 - 1) D$, and the free split is $t v + u = lambda$. Diophantus has
$(t, lambda) = (2, 5)$.

_Outcome: degree 2_ at level L, for every $n$ (Comp.; the degree is computed exactly at the generic
point, with $n$ symbolic). The two preimages of a point are $(t, lambda)$ and
$(-t, u - t v)$. This is the parametrization of the preprint: the conic bundle $P_2 = "const"$ has no
section, and Diophantus' condition is the base change $t |-> (t^2 + 1)\/(t^2 - 1)$. Whether the
surface is rational over $QQ$ is not settled.

== VI.3, VI.4 and VI.5 <sec-VI3>

_Problems._ To find a right-angled triangle (legs $p, b$, hypotenuse $h$) such that its area plus a
given number (VI.3), its area minus a given number (VI.4), or a given number minus its area
(VI.5), is a square $u^2$.

_Solutions (Heath, pp. 226--228)._ The same in all three. The triangle $(3x, 4x, 5x)$ fails: VI.3
needs $6x^2 + 5 = 9x^2$, so $3x^2 = 5$. So Diophantus looks for an auxiliary triangle, formed from
$(m, 1\/m)$, with legs $2$, $m^2 - 1\/m^2$, and a number $N$ such that $a (N^2 - "area")$ is a square
(for VI.4 $a ("area" - N^2)$, for VI.5 $a ("area" + N^2)$):
- VI.3, $a = 5$: $N = m + 10\/m$, and $100 m^2 + 505 = (10 m + 5)^2$, so $m = 24\/5$;
- VI.4, $a = 6$: $N = m - 3\/m$, and $36 m^2 - 60 = (6 m - 2)^2$, so $m = 8\/3$;
- VI.5, $a = 10$: $N = 1\/m + 5 m$, and $65 m^2 + 25 = (8 m + 5)^2$, so $m = 80$.

The required triangle is the auxiliary one scaled by $x$, with $x^2 = a\/(N^2 - "area")$ (and so on).

_Analysis._ The form of $N$ makes the terms in $m^2$ or $1\/m^2$ cancel, and the numbers $10, 3, 5$
are chosen so that $2 a c$ is a square ($c = 10, 3, 5$), which the last step needs; the text does
not say so.
- _Level L._ $c$ keeps Diophantus' value. Then the last step works only if $a$ lies in the square
  class of his given number ($5 a$, $6 a$, $10 a$ a square), and the second coefficient of the last
  square is the only free parameter. _Outcome: subvariety_, a curve (Comp.), and _failure_ for
  other $a$.
- _Level R._ Rule (ii) for the condition gives $c = sigma^2\/(2a)$. With the free second coefficient
  this is a map from two parameters. _Outcome: degree 4_, for every $a$ (Comp.). The four
  preimages of a point have $m = plus.minus m_0$ and $sigma = plus.minus sqrt(2 a c)$; the point
  itself determines $m^2$, $N$ and the scale $x$.

The two nodes of these surfaces are conjugate over $QQ(sqrt(plus.minus a))$ (inventory, Cert. A),
so projection from a node does not decide whether the surfaces are rational over $QQ$, and that
is not settled here.

== Summary for the quartic del Pezzo surfaces <sec-dp4-summary>

#table(columns: (auto, auto, auto, auto), stroke: 0.4pt + luma(170), inset: 4pt,
  [*Problem*], [*Level L*], [*Level R*], [*Level T*],
  [II.20], [birational], [], [],
  [II.21], [a conic], [three conics, one with positive numbers], [birational (method of II.20)],
  [II.22, II.23], [birational], [], [],
  [II.24, II.25], [birational], [], [],
  [II.30], [birational], [], [],
  [IV.13], [birational], [], [],
  [IV.32], [degree 2], [], [],
  [VI.3, VI.4, VI.5], [a curve (failure outside one square class of $a$)], [degree 4], [],
)
An empty cell means the same outcome as the level to its left.

= K3 surfaces <sec-k3>

The twelve problems III.14, III.17, III.18, IV.18, IV.26--28, V.1, V.2, VI.17, VI.19 and VI.22 define
K3 surfaces (inventory, §2.2). III.17 and IV.18 are in the preprint.

A K3 surface is not unirational: it has a nonzero holomorphic 2-form, which a dominant rational map
from $PP^2$ would pull back to a nonzero 2-form on a rational surface, and rational surfaces have
none. So, as long as Diophantus' constructions are rational maps from an affine space (the working
assumption of §1), their image is a curve or a set of points at every level, and the question becomes
which curves he finds. In eleven of the twelve problems his construction has exactly
one free parameter, and the image is a rational curve (Comp.); in VI.17 it is a single point.

== The constructions

- _III.17 (Heath, p. 165; preprint, §5)._ The numbers $x$, $4x - 1$ make the product plus the first a
  square, $4x^2$; the remaining double equation has the difference $x = 4x dot 1\/4$, and
  $x = 65\/224$. In general the second number is $t^2 x - 1$ (rule (ii)); the split of the difference is
  then forced (it must cancel the $x^2$ terms), so $t$ is the only parameter. The curve is a section of
  the elliptic fibration $v\/A = t$ (Comp.), and the preprint shows that it has infinite order, so its
  multiples are Zariski dense (level M).
- _III.18 (Heath, pp. 165--166)._ The same with the numbers $x + 1$, $4x$; in general $x + 1$, $t^2 x$.
  Diophantus' numbers $9\/4$, $5$.
- _IV.18 (Heath, pp. 177--178; preprint, §6)._ Fixing $u$, the square $v = x^3 + u^3$ needs $4u^3$ to be
  a square, so $u = t^2$ (stated), and $x = 1\/(2t^3)$.
- _IV.26 and IV.27 (Heath, pp. 185--187)._ The first number is "of the form $m^3 x$" (IV.26), resp.
  $m^3 x + 1$ (IV.27, after a first attempt that gives a negative value), the second $x^2 - 1$, resp.
  $x^2$, and the last cube is $(m x - 1)^3$; so $x = (m^3 + 3m)\/(3m^2 + 1)$, with $m$ free.
- _IV.28 (Heath, pp. 187--188)._ The cubes are taken on the sides $z plus.minus 1$, and the square
  $(3z^2 - 6z + 1)^2$ gives $z = 9\/8$. In general the sides are $z plus.minus k$ (the symmetric choice
  is needed for the constant term to be a square), and $z = 9\/(8k^2)$.
- _V.1 and V.2 (Heath, pp. 200--201)._ A square $s_0^2$ exceeding $a$ (V.1), or falling short of it
  (V.2), by a square, generically by II.10; the numbers $s_0^2$, $s_0 x$, $x^2$; the double equation has
  the factors $x$, $x - s_0$, and only this split gives a linear equation. In V.2 Diophantus' first
  square gives a negative value ("absurd"), and he backtracks to a square $s_0^2 > 4a$: $(9 1\/2)^2$.
- _III.14 (Heath, p. 161)._ The numbers $x$, $4x + 4$, $1$ make two conditions squares. This choice is
  forced: both squares of linear forms need a leading coefficient $alpha$ with $alpha^3 = 8$. The last
  condition $x + (4x + 4)^2 = (4x + nu)^2$ has $nu$ free (Diophantus: $-5$).
- _VI.19 (Heath, pp. 242--243)._ The triangle formed from the odd number $2x + 1$ and divided by
  $x + 1$ has area plus leg $2x + 1$ and perimeter $4x + 2$; so a cube that is twice a square is
  needed ("of course 8"), generically $(2k^2)^3 = 2(2k^3)^2$.
- _VI.22 (Heath, pp. 244--245)._ The perimeter is a number that is both a square and a cube, $k^6$
  ($64$); the area $m$ comes from a double equation, whose first split gives an impossible area, and
  the second (chosen so that the constants agree) gives $m = 39424\/225$.
- _VI.17 (Heath, pp. 241--242)._ Area $x$, hypotenuse $s^2 - x$ and legs $2$, $x$ (the $2$ is forced:
  $x$ must cancel from the perimeter, which becomes $s^2 + 2$). Then $s^2 + 2$ must be a cube, and
  Diophantus' substitution $(m + 1)^2 + 2 = (m - 1)^3$ factors as $(m - 4)(m^2 + 1) = 0$: $s = 5$, cube
  $27$, and $x = 621\/50$. The curve $s^2 + 2 = c^3$ has rank 1 (Comp.), but within the _Arithmetica_
  only its point $(5, 3)$ is found. So the construction gives a single point; the other rational
  points of that curve, by the chord-and-tangent method, are level M.

== Summary for the K3 surfaces <sec-k3-summary>

#table(columns: (auto, 1fr), stroke: 0.4pt + luma(170), inset: 4pt,
  [*Problem*], [*Outcome (levels L and R)*],
  [III.14, III.17, III.18, IV.18, IV.26, IV.27, IV.28, V.1, V.2, VI.19, VI.22], [a rational curve],
  [VI.17], [a single point],
)
At level T a curve is still the most one can get. Whether another method of the _Arithmetica_ gives more
points of $s^2 + 2 = c^3$ in VI.17 has not been examined.

= Other surfaces <sec-other>

The remaining surfaces: II.31 and V.29 (in the preprint), VI.12--15 (rational, with a simple
elliptic singularity), Lemma I to VI.12 (elliptic ruled), VI.18, VI.20, VI.21, VI.23 (Kodaira
dimension 1) and VI.24 (general type).

== Lemma I to VI.12, VI.12 and VI.13 <sec-VI12>

_Lemma I (Heath, p. 232)._ A right triangle whose greater leg $b$, difference of legs $b - p$, and
area plus lesser leg are squares. The triangle formed from $x$, $2x$ has legs $4x^2$, $3x^2$, which
makes $b$ and $b - p$ squares, and then $6 x^2 + 3$ must be a square: "one such number is 1, and there
are an infinite number of others". The condition is stated, so its generic solution is level L:
_outcome: a rational curve_ (Comp.). All its triangles are similar to $(3, 4, 5)$. Geometrically, the
surface is ruled over the elliptic curve $C$ of the inventory (Lemma 3.6), the ratio $2$ is one rational
point of $C$, and the curve is the conic over it. Fermat's triangles of other shapes are not in the
_Arithmetica_ (level M).

_VI.12 and VI.13 (Heath, pp. 233--236)._ Area plus (VI.12), or minus (VI.13), either leg a square. The
auxiliary triangle is the $(3, 4, 5)$ of Lemma I, so the triangle is $(3x, 4x, 5x)$; the first condition
gives $x = 4\/(m^2 minus.plus 6)$, and the second needs $12 m^2 + 24$ to be a square, which Lemma II
solves ($12 + 24 = 36$): VI.12 takes $m = 5$, triangle $(12\/19, 16\/19, 20\/19)$; VI.13 takes $m = 1$,
triangle $(12\/5, 16\/5, 4)$, and adds "if we do not wish to use the value 1 for $m$, let $m = y + 1$".
With Lemma II's method $3m^2 + 6 = (3 - kappa (m - 1))^2$, _outcome: a rational curve_ for both
(Comp.). The shape is fixed, since Lemma I gives no other.

== VI.14 and VI.15 <sec-VI14>

_Problems (Heath, pp. 236--239)._ Area minus the hypotenuse and minus a leg (VI.14), or plus the
hypotenuse and plus a leg (VI.15), squares.

_Solutions._ For a triangle $(h x, p x, b x)$ with area $A x^2$, the condition on the leg gives
$x = p\/(A minus.plus m^2)$, and the condition on the hypotenuse then needs
$m^2 h p - A p (h - p)$ to be a square. VI.14: the triangle $(3, 4, 5)$ fails ($15$ is not a sum of two
squares), so Diophantus forms the triangle from the "similar plane numbers" $4, 1$, which gives
$(8, 15, 17)$ with $m = 6$, and the triangle $(8\/3, 5, 17\/3)$. VI.15: the same triangle, but now the
square must exceed the area, and the Lemma to VI.15 moves along the conic $136 z^2 - 4320 = sq$ from
$z = 6$: $z = mu + 6$ and the square $(16 mu - 24)^2$ give $z = 26$, $x = 1\/77$, and the triangle
$(8\/77, 15\/77, 17\/77)$.

_Maps._ The similar plane numbers are generically $kappa^2, 1$; then $(h, p, b) = (kappa^4 + 1, 2 kappa^2,
kappa^4 - 1)$, the known point of the conic is $z_0 = kappa (kappa^2 - 1)$ with square root
$w_0 = 2 kappa^2 (kappa^2 - 1)$, and the Lemma's coefficient $k$ is free.
- VI.14, _level L:_ $kappa$ only, $m = z_0$. _Outcome: a rational curve_ (Comp.).
- VI.14, _level T:_ with the Lemma to VI.15, $kappa$ and $k$. _Outcome: degree 2_ (Comp.).
- VI.15, _level L:_ the triangle "as before" ($kappa$ free, as in VI.14) and the Lemma's $k$; Diophantus
  has $(kappa, k) = (2, 16)$. _Outcome: degree 2_ (Comp.).

In both degree-2 cases the two preimages of a point are $(kappa, k)$ and $(-kappa, k')$: the point
determines $kappa^2 = (h + b)\/p$, and then $x$, $z$ and $k$. Whether these surfaces are rational over $QQ$ is
not settled here.

== VI.18, VI.20, VI.21 and VI.23 <sec-VI18>

These four surfaces have Kodaira dimension 1 (inventory, Comp. G1), so they are not unirational, and
Diophantus' constructions can give at most curves.
- _VI.18 (Heath, p. 242)._ Area plus hypotenuse a cube, perimeter a square. With legs $x$, $2$ and
  hypotenuse $c^3 - x$ the perimeter is $c^3 + 2$, which must be a square. Diophantus puts $c = m - 1$ and
  the square $(3m\/2 + 1)^2$: this is the tangent at the point $(c, s) = (-1, 1)$ of $s^2 = c^3 + 2$, and
  it meets the curve again in $c = 17\/4$ (Comp.). The substitution needs its constant term $2 - 1$ to be
  a square, which ties it to that one known point. So the construction gives _a single point_. The curve
  has rank 1 (Comp.), and repeating the tangent step would be Fermat's iteration (level M).
- _VI.20 (Heath, p. 243)._ Area plus a leg a cube, perimeter a square; as in VI.19, a square that is
  twice a cube is needed ("this is 16"), generically $(4k^3)^2 = 2(2k^2)^3$. _Outcome: a rational
  curve_ (Comp.), with Diophantus' triangle $(16\/9, 7, 65\/9)$.
- _VI.21 (Heath, pp. 243--244)._ Perimeter a square, perimeter plus area a cube. The triangle from
  $x, 1$; the first condition gives $x = 2\/(m^2 - 2)$, the second needs $2m$ to be a cube, $2m = z^3$.
  Diophantus' first value gives a negative leg, so he looks for $z$ with $2 < m^2 < 4$ and takes
  $z = 3\/2$. _Outcome: a rational curve_ (Comp.).
- _VI.23 (Heath, p. 246)._ The legs $x$, $x^2$ make two conditions automatic, and $x^2 + 1 = (x - 2)^2$
  remains. With $(x - lambda)^2$: _outcome: a rational curve_ (Comp.).

== VI.24 <sec-VI24>

_Problem (Heath, p. 246)._ A right triangle with one leg a cube $u^3$, the other $v^3 - v$, and the
hypotenuse $w^3 + w$: $u^6 + (v^3 - v)^2 = (w^3 + w)^2$, a surface of general type.

_Solution._ Diophantus takes the same side for both, $v = w = x$, so that the other leg is $2x^2$, which
must be "a cube $= x^3$, say": $x = 2$, and the triangle $(6, 8, 10)$. With the cube $(kappa x)^3$:
$x = 2\/kappa^3$, $u = 2\/kappa^2$. _Outcome: a rational curve_ (Comp.), the curve $v = w$ noted in the
inventory (§2.3). On a surface of general type the rational points are expected to lie on finitely many
curves (the Bombieri--Lang conjecture), and this is one of them.

== Summary for the other surfaces <sec-other-summary>

#table(columns: (auto, auto, auto), stroke: 0.4pt + luma(170), inset: 4pt,
  [*Problem*], [*Level L*], [*Level T*],
  [Lemma I to VI.12], [a rational curve], [],
  [VI.12, VI.13], [a rational curve], [],
  [VI.14], [a rational curve], [degree 2 (Lemma to VI.15)],
  [VI.15], [degree 2], [],
  [VI.18], [a single point (one tangent step)], [],
  [VI.20, VI.21, VI.23], [a rational curve], [],
  [VI.24], [a rational curve], [],
)
Level R gives the same as level L in these problems. II.31 (birational) and V.29 (a rational curve) are
in the preprint.

#bibliography("arithmetica-inventory.bib", title: "References", style: "springer-mathphys")
