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
  #text(size: 10pt)[The constructions of the _Arithmetica_, read on the families of varieties of its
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

The central idea of this note is that a problem can be varied. Diophantus states each problem with
particular numbers, and often as one of a series of variations. So we read each problem as a member of
a family of varieties, and his solution as a construction on that family (@sec-families). This turns a
point into a section, and it lets us compare his solutions of different problems. Several of them
turn out to be one construction, and where they are not, the family shows why.

= Framework <sec-conv>

#note[*Working assumptions.* The aim is to understand Diophantus' arguments in terms of modern
algebraic geometry. Everything in this section is a tool for that purpose, and provisional: the
families in which problems are read, the two rules of the preprint, the levels of interpretation, and
the classes of outcomes. They will be revised when a problem calls for it. Even the assumption that
each of Diophantus' constructions amounts to a rational map from an affine space to $X$ is a working
assumption.]

== Problems in families <sec-families>

A problem of the _Arithmetica_ is not a single variety. Diophantus states it with particular numbers,
and he often places it in a series of problems that differ by a sign or a term. So we read every
problem as a member of a family of varieties $cal(X) -> B$, and his solution as a construction on the
family. A point found for one member then becomes a section, whose properties can be studied. The
solutions of different members can also be compared, which shows when two of his solutions are one
construction. Two kinds of variation are used:
#enum(numbering: "(F1)",
  [_The given numbers._ Many problems contain a "given number", and Diophantus always picks a value
  for it (12 in V.1, 6 in IV.32). We assume that he means the problem in general, and that he picks a
  value only for ease of exposition, since his notation allows only one unknown at a time. So a given
  number $a$ is a parameter: the problem defines a family $X_a$ over the space of the given numbers,
  and we record any condition on $a$ that the construction needs.],
  [_The series._ Diophantus often states consecutive problems as variations of one another, with a sign
  changed, a term added, or "as before". A commentator in Heath may extend such a series, as Fermat does
  after VI.7. The coefficients that vary along the series then become parameters too, and the problems
  become members of one family. We take the smallest natural family that contains them all, and say
  which commentator, if any, suggested a member.])

When only a sign varies, rescaling the unknowns (by $-1$, or by a cube) usually identifies the members
(inventory, Lemma 3.1). The family then puts Diophantus' solutions of the members on one variety, where
they can be compared. Sometimes another isomorphism is the one that relates them, as in IV.26 and IV.27.

Four rules govern families:
- _The family is ours._ It is an analytical device, never credited to Diophantus. The construction on
  it is made from his steps only, at one of the levels of @sec-levels, and the level is stated as usual.
- _A construction that works for every member_ gives a rational section $B arrow.r.dashed cal(X)$, or a
  rational map over $B$. In that case "section" refines the outcome (@sec-outcomes). A construction that
  works only after a base change $B' -> B$, or only over a subvariety of $B$, is what "failure" looks like
  on the family. An example is VI.3--5 at level L, where $a$ must lie in one square class.
- _Several members_ are compared by asking whether their solutions are restrictions of one construction.
- _Analysis is not construction._ What we prove about a section is modern analysis and may use any
  mathematics: fibre types, the Mordell--Weil group, heights, infinite order, specializations. Such
  facts are not credited to Diophantus, but they are not level M either. Level M classifies only the
  constructions of further points, such as multiples of a section.

What the families show so far:

#table(columns: (auto, 1fr, auto), stroke: 0.4pt + luma(170), inset: 4pt,
  [*Family*], [*Diophantus' solutions on it*], [*See*],
  [II.20, II.21], [one construction; II.21 at level L is a slice of the map of II.20], [@sec-II21],
  [II.22, II.23; II.24, II.25], [one construction each], [@sec-II22, @sec-II24],
  [VI.3, VI.4, VI.5], [one construction on (F1), after negating the triangle or a leg; at level L only after a base change], [@sec-VI3],
  [III.17, III.18; V.1, V.2], [one construction each], [@sec-k3-series],
  [IV.26, IV.27], [one construction through the translation $(A, B) |-> (A + 1, B + 1)$; the attempt that Diophantus discards in IV.27 works for other values], [@sec-k3-series],
  [VI.12, VI.13; VI.14, VI.15], [one construction each; in VI.14 and VI.15 positivity splits it, and forces the Lemma in VI.15], [@sec-VI12, @sec-VI14],
  [VI.17--VI.22], [no common construction: each device is tied to its linear form, and the devices are shared across the swap of square and cube], [@sec-VI17-22],
  [II.32, II.33; II.34, II.35; III.2--III.4], [one construction each; II.33 at level L is a slice, as II.21 is], [@sec-II32, @sec-II34, @sec-III2],
  [III.10, III.11; V.27, V.28 (F1)], [one construction each], [@sec-III10, @sec-V27],
  [III.15, III.16], [the second method of III.15 and that of III.16 are one construction], [@sec-III15],
  [V.15, V.16, V.17], [V.15 and V.17 one construction (degree 2 at level R); V.16 is V.17 with the cube roots negated, but positivity sends Diophantus to the Porism], [@sec-V15],
  [IV.16, IV.17; V.3, V.4 (F1); V.21--V.26], [one construction each; V.24--26 use the same squares as V.21--23], [@sec-cy],
  [IV.24, VI.6--11 (F1)], [sections of rational elliptic surfaces; the degenerate sections generate the Mordell--Weil group], [@sec-sections],
  [VI.6--VI.11 (F2)], [one section gives all three of Diophantus' solutions; Fermat's third case needs its multiples (level M)], [@sec-sections],
)

== From a solution to a map <sec-map>

The preprint @preprint (§1) reads Diophantus' solutions by two rules:
#enum(numbering: "(i)",
  [at each point where Diophantus makes a seemingly arbitrary choice, substitute a general
  parameter;],
  [at each point where he chooses a quantity subject to a condition that the text alludes to,
  substitute the generic solution of that condition, in the generality in which the _Arithmetica_
  itself can solve it.])

Rule (ii) is recursive, with rule (i) as its base case. The result is assumed to be a rational map
$phi : AA^m arrow.r.dashed X$ over $QQ$, and the points obtained are $phi(QQ^m)$ (where $phi$ is defined).
On a family, the parameters of the family are kept symbolic, and $phi$ is a rational map over the base.

== Faithfulness <sec-levels>

The _Arithmetica_ is a textbook: Diophantus expects his readers to learn from his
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

== Outcomes <sec-outcomes>

For each level, with $X$ of dimension $d$, provisionally:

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

On a family, the outcome is reported for its members, and a section or a base change (@sec-families)
refines it.

== Labels and sources <sec-labels>

_Status labels._ As in the inventory: a Lemma is proved by hand, and "Comp." marks an exact
computation in `arithmetica-methods.gp`. For each map it checks that $phi$ lands on $X$, the rank
of its Jacobian matrix over $QQ("parameters")$ (equal to $dim X$ exactly when $phi$ is dominant,
since $X$ is irreducible), an inverse map where $phi$ is birational, and that Diophantus' values of
the parameters give his numbers. Where $phi$ is not birational, its degree is computed exactly at
the generic point: all parameter values mapping to $phi("generic parameters")$ are found, over the
function field, and counted.

_Sources._ The solutions are read in Heath @heath, and checked in Tannery's Greek text @tannery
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

_On the family (F2)._ II.20 and II.21 form a series: $A^2 + epsilon B = u^2$, $B^2 + epsilon A = v^2$, with
$epsilon = plus.minus 1$, and negation identifies the members. Put $u - A = lambda$ and $v - B = nu$; then two
linear equations give $A$ and $B$. This map $Phi_epsilon (lambda, nu)$ is birational for every $epsilon$
(Comp.). In its terms (Comp.):
- II.20 is $Phi_1 (lambda, mu - lambda^2)$;
- II.21 at level T is $Phi_(-1) (-lambda, nu - lambda^2)$;
- II.21 at level L is $Phi_(-1)$ on the line $lambda = -1$.

Diophantus' first step is the same conic $u - A = epsilon$ in both problems ($lambda = 1$ in II.20,
$lambda = -1$ in II.21). In II.20 his second step leaves $lambda$ free. In II.21 it is a line through a point,
which needs $lambda = epsilon$, and that is why the literal reading keeps $lambda$. So his two solutions are one
construction, and the level-T reading of II.21 is the whole of it.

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

_On the family (F2)._ The series is $A^2 + epsilon (A + B) = u^2$, $B^2 + epsilon (A + B) = v^2$. Again
$u - A = lambda$ and $v - B = nu$ give a map $Phi_epsilon$, birational for every $epsilon$. II.22 is
$Phi_1 (lambda, mu - lambda^2)$, and II.23 is $Phi_(-1) (mu, -lambda)$ (Comp.). In II.23 Diophantus starts
from the other condition, but the map is the same: one construction.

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

_On the family (F2)._ The series is $(A + B)^2 + epsilon A = u^2$, $(A + B)^2 + epsilon B = v^2$. Here
$u = s (A + B)$ and $v = t (A + B)$ give $Phi_epsilon (s, t)$. II.24 is $Phi_1$, and II.25 is $Phi_(-1)$
(Comp.): one construction.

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
section, and Diophantus' condition is the base change $t |-> (t^2 + 1)\/(t^2 - 1)$. The surface is rational
over $QQ$ iff $n - 1$, $-(n + 1)$ or $n^2 - 1$ is a square, so not for $n = 6$, where degree 2 is optimal
(`arithmetica-rationality.typ`, Theorem 1).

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

The two nodes of these surfaces are conjugate over $QQ(sqrt(plus.minus a))$ (inventory, Cert. A). The
surfaces are rational over $QQ$ only when $plus.minus a$ is a square, so not at Diophantus' values, where degree 4 is
optimal (`arithmetica-rationality.typ`, Theorem 2).

_On the family (F1)._ All three problems lie in the family $"area" + d = u^2$, over the $d$-line:
- negating the triangle keeps its area, so VI.4 ($"area" - a = u^2$) is the member $d = -a$;
- negating one leg changes the sign of the area, so VI.5 ($a - "area" = u^2$) is the member $d = a$, with
  one leg negated.

Diophantus' three maps (level R) are one map, with the same parameters (Comp.). The map of VI.4 is that of
VI.3 at $a |-> -a$, with the triangle negated, and the map of VI.5 is that of VI.3 with one leg negated. This
explains his $N = 1\/m + c m$ in VI.5, against $N = m + c\/m$ in VI.3: the leg $m^2 - 1\/m^2$ changes sign
under $m |-> 1\/m$. At level L his number $c$ (10, 3 or 5) is kept. Then the map exists only where $2 a c$ is
a square, that is, over one square class of $a$: a base change of the $d$-line.

== Summary for the quartic del Pezzo surfaces <sec-dp4-summary>

#table(columns: (auto, auto, auto, auto, auto), stroke: 0.4pt + luma(170), inset: 4pt,
  [*Problem*], [*Level L*], [*Level R*], [*Level T*], [*On its family*],
  [II.20], [birational], [], [], [one construction with II.21],
  [II.21], [a conic], [three conics, one with positive numbers], [birational (method of II.20)], [L: a slice of the map of II.20; T: all of it],
  [II.22, II.23], [birational], [], [], [one construction],
  [II.24, II.25], [birational], [], [], [one construction],
  [II.30], [birational], [], [], [],
  [IV.13], [birational], [], [], [],
  [IV.32], [degree 2], [], [], [(F1): for every $n$],
  [VI.3, VI.4, VI.5], [a curve (failure outside one square class of $a$)], [degree 4], [], [one construction on (F1); at L a base change],
)
An empty level cell means the same outcome as the level to its left.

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
  square gives a negative value ("absurd"), and he backtracks to a square $s_0^2 > 4a$: $(19\/2)^2$.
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

== The series among the K3 problems <sec-k3-series>

_III.17 and III.18 (F2)._ The series is $A B + epsilon (A + B)$, $A B + epsilon A$ and $A B + epsilon B$ squares,
and negation identifies the members. III.18 is III.17 negated, with the two numbers exchanged, at
$t |-> -1\/t$ (Comp.). Diophantus squares $A B + A$ in III.17 but $A B - B$ in III.18, and that is the
exchange. So the two are one construction, and his solutions are its values at $t = 2$ and $t = -1\/2$.

_V.1 and V.2 (F1)._ "Minus $a$" and "plus $a$" are one family over the line of the given number, since V.2 is
V.1 at $a |-> -a$. Diophantus' map for V.2 is his map for V.1 at $a |-> -a$, with the same $kappa$ (Comp.; the
square roots agree up to sign). So the two are one construction, and his backtrack in V.2 ("absurd", and then a
square $s_0^2 > 4a$) is positivity on that family.

_IV.26 and IV.27 (F2)._ The series is $A B + epsilon A = u^3$, $A B + epsilon B = v^3$. Its two members are
isomorphic in two ways: by negation, and by the translation $tau(A, B) = (A + 1, B + 1)$. The translation maps
$X_1$ to $X_(-1)$, since $(A + 1)(B + 1) - (A + 1) = A B + B$ (Comp.).

The construction $C_epsilon$ of IV.26 ($A = m^3 x$, $B = x^2 - epsilon$, $A B + epsilon B = (m x - 1)^3$) works
in both members:
- At $epsilon = -1$ it is exactly Diophantus' first attempt in IV.27, "$8x$ and $x^2 + 1$". He abandons it as
  "impossible", because at $m = 2$ it gives $x = -2\/11$.
- But $A - 1 = -(m^2 - 1)^3\/(3m^2 - 1)$, so for $1\/sqrt(3) < m < 1$ all the numbers and both cubes are
  positive. For example, $m = 4\/5$ gives $A = 15104\/14375$ and $B = 68921\/13225$, with cubes
  $(944\/575)^3$ and $(369\/575)^3$ (Comp.).
- His actual solution of IV.27 is $tau$ of his solution of IV.26, for every $m$ (Comp.):
  $125\/13 = 112\/13 + 1$ and $196\/169 = 27\/169 + 1$.

So IV.27 is one construction with IV.26, through $tau$ and not through the sign. The construction carried over
by the sign, which he discarded, works for other values of $m$.

VI.17, VI.19 and VI.22 belong to the series VI.17--22, which is treated with VI.18 in @sec-VI17-22.

== Summary for the K3 surfaces <sec-k3-summary>

#table(columns: (auto, auto, 1fr), stroke: 0.4pt + luma(170), inset: 4pt,
  [*Problem*], [*Outcome (levels L and R)*], [*On its family*],
  [III.14, IV.18, IV.28], [a rational curve], [],
  [III.17, III.18], [a rational curve], [one construction (III.18: negated, the numbers exchanged)],
  [IV.26, IV.27], [a rational curve], [one construction, through $(A, B) |-> (A + 1, B + 1)$],
  [V.1, V.2], [a rational curve], [one construction on (F1), $a |-> -a$],
  [VI.19, VI.22], [a rational curve], [series VI.17--22: devices tied to the linear form],
  [VI.17], [a single point], [likewise],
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

_On the family (F2)._ Negating the triangle maps VI.12 to VI.13, and Diophantus' map for VI.13 is his map for
VI.12, negated, with the same $kappa$ (Comp.): one construction. The sign of $m^2 - 6$ decides which member a
value of $kappa$ serves with positive numbers.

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
determines $kappa^2 = (h + b)\/p$, and then $x$, $z$ and $k$. These surfaces are rational over $QQ$: their shape
fibration is the pencil of conics through four conjugate points of the plane (`arithmetica-rationality.typ`,
Theorem 4). So a birational parametrization exists, and Diophantus' degree 2 is not optimal. VI.12 and VI.13, by
contrast, are not rational over $QQ$ (Theorem 3 there).

_On the family (F2)._ Negation identifies VI.14 and VI.15. Write $Phi(kappa, k)$ for VI.14 at level T. Then
(Comp.):
- VI.15 at level L is $Phi$, negated;
- VI.14 at level L is the limit $k -> infinity$ of $Phi$: the known point $z_0$ itself.

So the two problems are one construction, and positivity splits it. The scale is $x = p\/(A - z^2)$ in VI.14
and $p\/(z^2 - A)$ in VI.15, so VI.14 needs $z^2 < A$ and VI.15 needs $z^2 > A$. At Diophantus'
$kappa = 2$ the known point has $z_0^2 = 36 < 60 = A$. It serves VI.14 directly but not VI.15, and that is
exactly why VI.15 needs the Lemma. The level-T reading of VI.14 is the construction of VI.15.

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

== The series VI.17--VI.22 <sec-VI17-22>

As in VI.6--11 (@sec-sections), a linear form $L$ varies, and there are two families (F2):
- $A + L = sq$ and $P = "cube"$, containing VI.17 ($L = h$), VI.19 ($L$ a leg) and VI.22 ($L = P$);
- $A + L = "cube"$ and $P = sq$, containing VI.18, VI.20 and VI.21, with the same three forms.

The exponents cannot vary, so VI.17 and VI.18 are not members of one family. Diophantus' devices are tied to
$L$:
- _D1_ (VI.17, VI.18): legs $2$ and $x$, so that the area is $x$, and the hypotenuse is the power minus $x$.
  The perimeter is then the power plus $2$. This needs $L = h$: otherwise the hypotenuse is not free to
  choose, or $x$ does not cancel in $P$.
- _D2_ (VI.19, VI.20): the triangle from the odd number $2x + 1$, divided by $x + 1$. Then $A + p = 2x + 1$ and
  $P = 2(2x + 1)$. For the other leg, for $h$ and for $P$, $A + L$ is not linear in $x$ (Comp.).
- _D3_ (VI.21): the triangle from $x, 1$, with the perimeter made a square, $x = 2\/(m^2 - 2)$. Then
  $A + P = 2m^4\/(m^2 - 2)^3$, a cube when $2m$ is one. For the other forms the condition becomes
  $f(m) = "cube"$, with $f$ squarefree of degree 3, 4 or 6: a curve of positive genus (Comp.).
- _D4_ (VI.22): $P = 64$, then the area. It uses only $A$ and $P$, so it needs $L = P$.

So, unlike VI.6--11, his devices do not carry over within a family: each uses a feature of its own $L$. The
series pairs its problems by device instead, across the swap of square and cube. VI.17 and VI.18 share D1, and
VI.19 and VI.20 share D2 (one family of triangles, then different conditions on it). VI.21 and VI.22 use
different devices.

== VI.24 <sec-VI24>

_Problem (Heath, p. 246)._ A right triangle with one leg a cube $u^3$, the other $v^3 - v$, and the
hypotenuse $w^3 + w$: $u^6 + (v^3 - v)^2 = (w^3 + w)^2$, a surface of general type.

_Solution._ Diophantus takes the same side for both, $v = w = x$, so that the other leg is $2x^2$, which
must be "a cube $= x^3$, say": $x = 2$, and the triangle $(6, 8, 10)$. With the cube $(kappa x)^3$:
$x = 2\/kappa^3$, $u = 2\/kappa^2$. _Outcome: a rational curve_ (Comp.), the curve $v = w$ noted in the
inventory (§2.3). On a surface of general type the rational points are expected to lie on finitely many
curves (the Bombieri--Lang conjecture), and this is one of them.

== Summary for the other surfaces <sec-other-summary>

#table(columns: (auto, auto, auto, auto), stroke: 0.4pt + luma(170), inset: 4pt,
  [*Problem*], [*Level L*], [*Level T*], [*On its family*],
  [Lemma I to VI.12], [a rational curve], [], [],
  [VI.12, VI.13], [a rational curve], [], [one construction],
  [VI.14], [a rational curve], [degree 2 (Lemma to VI.15)], [one construction with VI.15; positivity splits it],
  [VI.15], [degree 2], [], [likewise],
  [VI.18], [a single point (one tangent step)], [], [series VI.17--22: devices tied to the linear form],
  [VI.20, VI.21], [a rational curve], [], [likewise],
  [VI.23], [a rational curve], [], [],
  [VI.24], [a rational curve], [], [],
)
Level R gives the same as level L in these problems. II.31 (birational) and V.29 (a rational curve) are
in the preprint.

= Curves <sec-curves>

IV.24 and VI.6--11 define curves of genus one, and IV.25 defines a rational curve (inventory, Comp. G2).
The given number $a$ is a parameter, so each problem defines a family of curves $X_a$ over the $a$-line.

A rational map from an affine space to a curve of genus one is constant. So on the curves of genus one
every construction, at every level, gives finitely many points, and the question is which ones. With $a$ symbolic,
each such point is a point over $QQ(a)$: a section of the family (F1).

Each curve of genus one below has a Weierstrass model $E_a$ over $QQ(a)$, and a few _degenerate points_. These are the
points of the smooth projective model that are not solutions, because a part or a leg is zero or the point
lies at infinity. In every case Diophantus' point $P_D$ lies in the subgroup of $E_a(QQ(a))$ generated by the
degenerate points: in modern terms, chords and tangents lead from the degenerate solutions to his. $P_D$
also has infinite order (Comp.). `ellorder` proves this exactly at Diophantus' value of $a$, and a
specialization of a torsion point is torsion, so it holds over $QQ(a)$ too. Repeating the step would give
infinitely many points, but that is Fermat's iteration (level M), as in VI.18.

== IV.24 <sec-IV24>

_Problem._ To divide a given number $a$ into two parts whose product is a cube minus its side:
$x (a - x) = c^3 - c$.

_Solution (Heath, pp. 184--185)._ With $a = 6$, Diophantus forms the side of the cube "from $x$ with any
coefficient, minus unity" (Tannery's Latin; Heath: "of the form $m x - 1$"), say $2x - 1$. Then
$8x^3 - 12x^2 + 4x = 6x - x^2$ is not linear in $x$, but it would be "if the coefficient of $x$ were the
same on both sides". So the side is $m x - 1$ with $3m - m = 6$, $m = 3$. This gives
$27x^3 - 27x^2 + 6x = 6x - x^2$, so $x = 26\/27$, and the parts are $26\/27$, $136\/27$.

_Curve._ With $C = -c$ and $Y = x - a\/2$, $E_a : Y^2 = C^3 - C + a^2\/4$ (genus one for $27 a^4 != 64$). The
degenerate points are the six points with $x in {0, a}$ and $c in {-1, 0, 1}$ (a zero part), and the point
at infinity, which is the origin.

- _Level L._ The coefficient is free by rule (i), and the stated condition fixes it: $m = a\/2$. The $-1$
  keeps its value, because the next step needs the constant term of the cube minus its side to vanish.
  Then $x = 2(3a^2 - 4)\/a^3$ and $c = 2(a^2 - 2)\/a^2$. The line $c = m x - 1$ is the tangent at the
  degenerate point $T = (x, c) = (0, -1)$, and $P_D = -2T$ (Comp.). _Outcome: a single point_, for every
  $a$; its numbers are positive for $a > 2$.
- _Level R._ The side is $m x + n$ with $n^3 = n$, the implicit condition: these are the tangents at the
  three degenerate points $(0, n)$. Now $n = 0$ gives the negative side $c = -1\/a^2$, and $n = 1$ gives
  $x < 0$. _Outcome: three points_, of which only Diophantus' has positive numbers.

$P_D$ has infinite order, and $E_6$ has rank 2 (Comp.). This is the classical reading of IV.24 as the tangent
method, noted in the inventory's table for Book IV.

== IV.25 <sec-IV25>

_Problem._ To divide a given number $a$ into three parts whose product is a cube, whose side is the sum of the
differences of the parts: $A + B + C = a$ and $A B C = 8 (C - A)^3$, with $A < B < C$.

_Solution (Heath, pp. 185--186)._ With $a = 4$, the product is $8x^3$, so $C - A = x$. The first part is $2x$, the
third $3x$, and the second $8x\/6$, which ought to lie between them. Diophantus observes that "the 2 and 3 are
not two numbers at random but consecutive numbers". So he takes $m$ and $m + 1$, and needs
$m < 8\/(m^2 + m) < m + 1$. To satisfy $m^3 + m^2 < 8$, he equates the larger cube $(m + 1\/3)^3$ to $8$:
$m = 5\/3$. The parts are $25x$, $27x$, $40x$, with $92x = 4$.

_Map._ Diophantus generalizes his own choice here, which is rule (i): $m$ is free, and
$x = a\/(2m + 1 + 8\/(m (m + 1)))$. The curve is a nodal plane cubic (inventory), and $m = A\/(C - A)$ is the
projection from the node.

_Outcome: birational_ at level L, for every $a$ (Comp.). The order $A < B < C$ holds for $m$ in an interval,
about $(1.395, 1.716)$, which contains his $5\/3$.

== VI.6 and VI.7 <sec-VI6>

_Problems._ The area plus a leg $p$ (VI.6), or the area minus a leg $p$ (VI.7), is a given number $a$.

_Solutions (Heath, pp. 228--229)._ For the triangle $(h x, p x, b x)$ with area $A x^2$, the condition is the
quadratic $A x^2 plus.minus p x = a$. It has a rational root when $(p\/2)^2 + a A$ is a square.

With $a = 7$ the triangle $(3, 4, 5)$ fails, so Diophantus looks for a triangle with legs $m$ and $1$, with
$p = 1$. Then $14m + 1$ and $m^2 + 1$ must be squares. He solves this double equation "as usual", by
splitting the difference $m (m - 14)$: $(m - 7)^2 = m^2 + 1$, so $m = 24\/7$. With the triangle
$(24x, 7x, 25x)$, $84 x^2 + 7x = 7$ gives $x = 1\/4$ (VI.6), and $84x^2 - 7x = 7$ gives $x = 1\/3$ (VI.7).

_Level L._ For general $a$ the split is $m (m - 2a)$, and it is forced: any other split $m\/lambda$,
$lambda (m - 2a)$ leaves a term in $m^2$ unless $lambda = plus.minus 1$. So $m = (a^2 - 1)\/(2a)$, and the
triangle is the one formed from $a$ and $1$, as Fermat remarks (Heath, p. 229, note).

Take the legs $p = 2 k t$ and $b = k (t^2 - 1)$, with $X = a t$ and $Y = a (t (t^2 - 1) k plus.minus t)$. This
gives $E_a : Y^2 = X^3 + X^2 - a^2 X$, with the degenerate points $(0, 0)$ (where $p = 0$) and
$(plus.minus a, plus.minus a)$ (where $b = 0$). Then $P_D = (a^2, a^3) = -2 (a, a)$: as in IV.24, it is
the third point of a tangent at a degenerate point (Comp.).

The two roots of the quadratic are $plus.minus P_D$. Negating the triangle maps $X_a$ of VI.7 to $X_a$ of
VI.6, and it takes the solution of VI.7 to the other root $-P_D$ (Comp.).

_Outcome: a single point_ for each problem and every $a$, with positive numbers for $a > 1$. Level R
gives nothing more. $P_D$ has infinite order, and $E_7$ has rank 1 (Comp.).

== VI.8 and VI.9 <sec-VI8>

_Problems._ The area plus (VI.8), or minus (VI.9), the sum of the legs is $a$.

_Solutions (Heath, p. 230)._ Now $((p + b)\/2)^2 + a A$ must be a square. With legs $m$, $1$ and $a = 6$,
$m^2 + 14 m + 1$ and $m^2 + 1$ must be squares. The difference $2m dot 7$ gives $m = 45\/28$ and the triangle
$(45, 28, 53)$, and then $630 x^2 plus.minus 73 x = 6$.

_Level L._ For general $a$ the split $2m dot (a + 1)$ is again forced, and
$m = (a + 3)(a - 1)\/(4(a + 1))$. The quartic model $w^2 = (t^2 + 2t - 1)^2 + 4 a t (t^2 - 1)$ gives
$E_a : Y^2 = (X - 1)(X^2 - (a + 1)^2)$; the map is in the `.gp` file. Then $P_D = 2T$, where $T$ is the
degenerate point over $t = 0$ (where $b = 0$), and the origin is a degenerate point at infinity (Comp.).
Negated, the solution of VI.9 is the other root of the same quadratic (Comp.).

_Outcome: a single point_, with positive numbers for $a > 1$. Level R gives nothing more. $P_D$ has infinite
order, and $E_6$ has rank 1 (Comp.).

== VI.10 and VI.11 <sec-VI10>

_Problems._ The area plus (VI.10), or minus (VI.11), the hypotenuse and one leg is $a$.

_Solutions (Heath, pp. 230--231)._ Now $((h + p)\/2)^2 + a A$ must be a square. Diophantus forms the triangle
from $1$ and $m + 1$, with $p = (m + 1)^2 - 1$, so that $(h + p)\/2 = (m + 1)^2$ is a square. With $a = 4$
the condition is $m^4 + 8m^3 + 18m^2 + 12m + 1 = sq$. The square $(6m + 1 - m^2)^2$ gives $m = 4\/5$, the
triangle $(28, 45, 53)$, and $630 x^2 plus.minus 81 x = 4$.

- _Level L._ For general $a$ the square is $(1 + (a + 2) m - m^2)^2$, whose middle coefficient cancels the linear
  term, as his $6$ does. This gives
  $m = (a^2 + a - 4)\/(3a + 8)$. With $t = m + 1$ the model is $v^2 = t^4 + a t (t^2 - 1)$, and $U = -a\/t$,
  $Y = a v\/t^2$ give $E_a : Y^2 = U^3 - a^2 U + a^2$ (genus one for $4a^2 != 27$). The degenerate points
  are the origin ($t = 0$) and $(-a, plus.minus a)$, $(a, plus.minus a)$, $(0, plus.minus a)$ (over
  $t = 1, -1, infinity$). Then $P_D = -2(-a, a) + (0, a)$ (Comp.): the curve $v = 1 + (a + 2) m - m^2$ is
  tangent to the quartic at the degenerate point $t = 1$, and passes through one of its points at infinity.
  The solution of VI.11, negated, is $-P_D$. _Outcome: a single point_ for each problem, with positive numbers
  for $a^2 + a > 4$. $P_D$ has infinite order, and $E_4$ has rank 1 (Comp.).
- _Level R._ The square needs its leading and constant coefficients to be $plus.minus 1$, an implicit
  condition, and its middle coefficient is then forced. The other choice of signs gives the triangle formed
  from $1$ and $-a$, which has a negative leg. The other evident base point, the triangle from $1$ and
  $m - 1$, gives one more shape, $t = (a - 2)^2\/(3a - 8)$. It degenerates ($t = 1$) exactly at Diophantus'
  $a = 4$, but it is positive for other values: for $a = 5$ it gives the triangle
  $(16\/21, 3, 65\/21)$. _Outcome: three shapes_, each with the two roots of its quadratic. At $a = 4$
  only Diophantus' shape has positive numbers (Comp.).

== Diophantus' points as sections <sec-sections>

On a single curve $X_a$, Diophantus' construction gives one point. On its families (@sec-families) the point
becomes a section, and that shows more of its structure.

*The given number (F1).* As $a$ varies, the curves $X_a$ form a surface over the $a$-line. The given number
appears linearly, so the surface is rational, and the Weierstrass models above make it a rational elliptic
surface: the Euler numbers of its singular fibres add up to 12. $P_D$ is a section, and Shioda's height
pairing gives the following (Comp.):

#table(columns: (auto, auto, auto, auto), stroke: 0.4pt + luma(170), inset: 4pt,
  [*Problem*], [*Singular fibres*], [*Mordell--Weil group*], [*$P_D$ (height)*],
  [IV.24], [$"IV"^*$ at $infinity$, $4 "I"_1$], [$A_2^*$; the six degenerate points are its minimal sections], [$-2T$ ($8\/3$)],
  [VI.6], [$"I"_4$, $"I"_0^*$ at $infinity$, $2 "I"_1$], [$chevron.l 1\/4 chevron.r ⊕ ZZ\/2$, generated by $(a, a)$ and $(0, 0)$], [$-2(a, a)$ ($1$)],
  [VI.8], [$3 "I"_2$, $"I"_0^*$ at $infinity$], [$chevron.l 1\/2 chevron.r ⊕ (ZZ\/2)^2$, generated by $T$ and the 2-torsion], [$2T$ ($2$)],
  [VI.10], [$"IV"$, $"I"_0^*$ at $infinity$, $2 "I"_1$], [$A_2^* (1\/2)$; the six degenerate points are its minimal sections], [$-2T + T'$ ($7\/3$)],
)

In each case the degenerate sections generate the Mordell--Weil group over $overline(QQ)(a)$. They span a
lattice $L$ with $det(F) det(L) = |"torsion"|^2$, where $F$ is the lattice spanned by the components of the
reducible fibres that miss the zero section. Since the Néron--Severi lattice of a rational elliptic surface
is unimodular, no larger group is possible. So the group is already defined over $QQ(a)$, and Diophantus'
point is a small combination of its shortest vectors.

*The series VI.6--11 (F2).* Diophantus solves VI.6, VI.8 and VI.10 by different means:
- in VI.6 and VI.8, a double equation in the legs $(m, 1)$;
- in VI.10, the triangle from $1$ and $m + 1$, and the square of a quadratic.

The three problems are one problem with a varying linear form: area $+ lambda "leg"_1 + mu "leg"_2 + nu h = a$,
with the legs $k(t^2 - 1)$, $2 k t$. This is a family of curves of genus one over a base of dimension three:
$(lambda, mu, nu, a)$ and $(s lambda, s mu, s nu, s^2 a)$ give the same curve. VI.6, VI.8 and VI.10 are the
members $(lambda, mu, nu) = (0, 1, 0)$, $(1, 1, 0)$ and $(1, 0, 1)$. VI.7, VI.9 and VI.11 are the same members,
by $s = -1$.

Every member has the degenerate solution with $"leg"_1 = 0$ and $"leg"_2 = h = a\/(mu + nu)$. Diophantus'
step in VI.10 makes sense at this solution for every member: put $t = m + 1$, and equate $w^2$ to the
square of $-(lambda + nu) m^2 + alpha m + L(1)$, where $alpha$ cancels the linear term. This defines one
section $R$ over $QQ(lambda, mu, nu, a)$ (Comp.). Its restrictions to the three members are exactly
Diophantus' solutions of VI.6, VI.8 and VI.10 (Comp.). So his three solutions are one construction, and the
double equation of VI.6 and VI.8 is this step in other coordinates. As always, the family is our device, and
the section is made from his steps alone: the step of VI.10, which in VI.6 and VI.8 gives the same point as
his own double equation.

*Fermat's third case.* After VI.6 ($"area" + xi = a$) and VI.7 ($"area" - xi = a$), with a leg $xi$, Fermat
poses the third case, $xi - "area" = a$ (Heath, pp. 229--230, note). He observes that Diophantus and Bachet
appear not to have known the solution, but that it can be solved "by our method". It is a member of the
family suggested by Fermat: VI.7 with $a = -b$.

Here Diophantus' section gives the triangle $(2b\/(b + 1), 1 - b, -(b^2 + 1)\/(b + 1))$, which has negative
sides for $b > 1$. Among $n P_D + e T_2$ with $T_2 = (0, 0)$, $1 <= n <= 6$ and $e in {0, 1}$, the first
positive triangle is $2P_D + T_2$ for $b = 2, 3$, then $3P_D + T_2$ for $b = 5$ and $4P_D + T_2$ for $b = 7$
(Comp.; for $b = 2$: $(80\/21, 19\/20, 1649\/420)$).

So this is where the group law (level M) goes beyond Diophantus. It matches Heath's account of Fermat's
method: from a first value that makes a side negative, derive a fresh value that makes all sides positive.

== Summary for the curves <sec-curves-summary>

#table(columns: (auto, auto, auto, auto), stroke: 0.4pt + luma(170), inset: 4pt,
  [*Problem*], [*Level L*], [*Level R*], [*On the families*],
  [IV.24], [a single point (the tangent at a degenerate point)], [three points, one positive], [(F1): a section, $-2T$ in $A_2^*$],
  [IV.25], [birational], [], [],
  [VI.6, VI.7], [a single point (the two roots: one for each problem)], [], [(F2): the section $R$ of VI.6--11],
  [VI.8, VI.9], [a single point (likewise)], [], [(F2): the same $R$],
  [VI.10, VI.11], [a single point (likewise)], [three shapes, one positive at $a = 4$], [(F2): the same $R$],
)
In the genus-one problems, Diophantus' point lies in the subgroup generated by the degenerate points, and it has
infinite order. Its multiples are level M. On (F1) the degenerate sections generate the whole Mordell--Weil
group (@sec-sections). On (F2) the solutions of VI.6, VI.8 and VI.10 are restrictions of one section.

= Threefolds and fourfolds <sec-3folds>

The rational threefolds of the inventory come first, among them the Fano threefolds of degree 8 (II.32, II.33,
III.12, III.13, V.27, V.28), together with the rational fourfold III.19; then the cubic threefolds V.15--17, the Calabi--Yau threefolds and
fourfold, and the Kummer and general-type threefolds. For a threefold a construction can be
birational or of some degree, or its image can be a surface, a curve or a point; all three occur. The problems
come in series, and each series is treated as one family (F2).

== II.32 and II.33 <sec-II32>

_Problems (Heath, p. 155)._ Three numbers such that the square of each plus (II.32), or minus (II.33), the next
is a square: $A^2 plus.minus B$, $B^2 plus.minus C$, $C^2 plus.minus A$ squares.

_Solutions._ II.32: the numbers $x$, $2x + 1$, $4x + 3$ satisfy two conditions, and
$(4x + 3)^2 + x = (4x - 4)^2$ gives $x = 7\/57$. II.33: $x + 1$, $2x + 1$, $4x + 1$, and $16x^2 + 7x = 25x^2$ gives
$x = 7\/9$.

_On the family (F2)._ The series is $A^2 + epsilon B$, $B^2 + epsilon C$, $C^2 + epsilon A$ squares. As for II.20
and II.21 (@sec-II21), $u - A = lambda$, $v - B = mu$ and $w - C = nu$ give three linear equations for $A$, $B$,
$C$. This map $Phi_epsilon$ is birational for every $epsilon$ (Comp.).
- II.32 is $Phi_1$ at level L, with Diophantus' $(lambda, mu, nu) = (1, 1, -7)$. _Outcome: birational_ (Comp.).
- II.33 at level L keeps $lambda = mu = epsilon = -1$, because his last step, a line through the point
  $x = 0$, needs the constant term $(2 mu lambda^2 - mu^2)^2 - lambda$ to vanish. Only the last square
  $(rho x)^2$ is free. _Outcome: a rational curve_, which is $Phi_(-1)$ on $lambda = mu = -1$ (Comp.).
- II.33 at level T, with the last step of II.32, is all of $Phi_(-1)$: _birational_.

So the two problems are one construction, exactly as II.20 and II.21.

== II.34, II.35 and III.1 <sec-II34>

_Problems (Heath, pp. 155--157)._ Three numbers such that the square of each plus the sum $s$ (II.34), the square
of each minus $s$ (II.35), or $s$ minus the square of each (III.1), is a square.

_Solutions._ II.34: $((m - n)\/2)^2 + m n$ is a square, and $12 = 1 dot 12 = 2 dot 6 = 3 dot 4$, so the numbers are
$11\/2 x$, $2x$, $1\/2 x$ with sum $12 x^2$: $x = 2\/3$. II.35 likewise, with $((m + n)\/2)^2 - m n$: $x = 7\/6$.
III.1: the squares $x^2$, $4x^2$ have sum $5x^2 = s$, which makes $x$ and $2x$ two of the numbers; then
$5 = (2\/5)^2 + (11\/5)^2$ (II.9) gives the third, $2\/5 x$, and $x = 17\/25$: the numbers $17\/25$, $34\/25$,
$34\/125$.

_Maps._
- II.34 and II.35 at level L: the number $N$ (his 12) and its three factorizations $m_i dot N\/m_i$ are free
  (the text asks for "a number separable into two factors in three ways"). _Outcome: birational_ for both
  (Comp.). On the family $x_i^2 + epsilon s = u_i^2$ the two problems are one map, with
  $x_i = (m_i - epsilon N\/m_i) x\/2$ (Comp.).
- III.1 at level L: the two squares $p^2$, $q^2$ are free, and the third number is any point of the circle
  $a^2 + b^2 = p^2 + q^2$ by II.9. But the second number $q x$ is the swap of the first representation, so the
  image lies on $s = A^2 + B^2$. _Outcome: a rational surface_ (Comp.).
- III.1 at level T: the second number, too, comes from II.9, which Diophantus uses in this very problem.
  _Outcome: birational_ (Comp.). So III.1 is rational over $QQ$; the inventory, which had $QQ(i)$, now says so
  (Lemma 3.2(a)).

III.1 also belongs to the series: it is the member $x_i^2 - s = -u_i^2$. Its conic $x^2 + u^2 = s$ has no rational
point at infinity, so Diophantus parametrizes it from a finite point (II.9) instead of by factorizations. Tannery
suspects III.1--4 of being an ancient commentary, because they are so like II.34 and II.35 (Heath, p. 156, note).

== III.2, III.3 and III.4 <sec-III2>

_Problems (Heath, pp. 156--157)._ Three numbers such that $s^2$ plus each (III.2), $s^2$ minus each (III.3), or each
minus $s^2$ (III.4), is a square.

_Solutions._ III.2: $s = x$, the numbers $3x^2$, $8x^2$, $15x^2$, and $26x^2 = x$. III.3: $s = 4x$, the numbers $7x^2$,
$12x^2$, $15x^2$, and $34x^2 = 4x$. III.4: $s = x$, the numbers $2x^2$, $5x^2$, $10x^2$, and $17x^2 = x$.

_On the family (F2)._ The series is $s^2 + epsilon x_i = delta u_i^2$, with $(epsilon, delta) = (1, 1)$, $(-1, 1)$ and
$(-1, -1)$; the last is a twist. One formula covers all three: $u_i = k_i s$, $x_i = epsilon (delta k_i^2 - 1) s^2$, and
the sum gives $s$. At level L the $k_i$ are free (the stated conditions). _Outcome: birational_ for each (Comp.),
and the three problems are one construction.

== III.10 and III.11 <sec-III10>

_Problems (Heath, pp. 159--160)._ Three numbers such that the product of any two plus (III.10, $a = 12$), or minus
(III.11, $a = 10$), a given number is a square.

_Solutions._ III.10: $x y = 25 - 12$ and $y z = 16 - 12$ make $52 x^2 + 12$ the last condition, and $52$ is not a
square; "the product is a square if both are squares", so he takes two squares $c^2$, $d^2$ with $c^2 + 12$ and
$d^2 + 12$ squares, namely $4$ and $1\/4$. The numbers $4x$, $1\/x$, $x\/4$ and $x^2 + 12 = (x + 3)^2$ give
$(2, 2, 1\/8)$. III.11 likewise, with $121\/4$ and $49\/4$, and $5929 x^2 - 160 = (77 x - 2)^2$.

_Map._ At level L, $c$ and $d$ come from factorizations (the method of II.34), and the last square $(c d x + kappa)^2$
is free. _Outcome: degree 4_ (Comp.). The image lies in the thin set where $A B$ and $B C$ are squares, and the
signs of $c$ and $d$ can be changed independently, with $kappa$ following.

_On the family (F1)._ III.11 is III.10 at $a |-> -a$, and Diophantus' map for III.11 is that for III.10 at
$a |-> -a$ (Comp.): one construction.

_Level T._ Diophantus has a better third number elsewhere: the "regular" one, $z = x + y + 2u$ when $x y + a = u^2$.
It is the third number of his indeterminate triples in IV.19, and of the Porism in V.3 ("twice their sum minus 1"); in
Heath's note to III.10 it is Euler's. With it, $y z + a = (u + y)^2$ and $x z + a = (u + x)^2$, so the remaining double
equation has a known solution. Moving along its conic from there, as in the Lemma to VI.15, frees one more parameter.
_Outcome: birational_ for III.10 and III.11 (Comp.), with the parameters the first number, the square $u^2$, and the
slope. So both threefolds are rational over $QQ$ (`arithmetica-rationality-threefolds.typ`, Theorem 1; the inventory on
`main` now says so in Lemma 3.2).

== III.12 and III.13 <sec-III12>

_Problems (Heath, p. 161)._ Three numbers such that the product of any two plus (III.12), or minus (III.13), the
third is a square.

_Solutions._ III.12: the square $x^2 + 6x + 9$, the third number $9$, the first $x$, the second $x + 6$; then $10x + 54$
and $10x + 6$ must be squares differing by $48$: $64$ and $16$, so $x = 1$, and the numbers are $(1, 7, 9)$. III.13:
$x$, $x + 4$, third $4x$; then $4x^2 + 15x$ and $4x^2 - x - 4$ are a double equation with difference
$4(4x + 1)$, and $((4x + 5)\/2)^2 = 4x^2 + 15x$ gives $x = 5\/4$: $(5\/4, 21\/4, 5)$.

_Maps._
- III.12 at level L: the square $(x + c)^2$ and the split of the difference $2c(c^2 - 1)$ are free.
  _Outcome: a rational surface_ (Comp.). A square $(alpha x + c)^2$ with $alpha != 1$ would make the
  difference depend on $x$, which his next step does not allow.
- III.13 at level L: in general the numbers are $x$, $x + 2c$, $2 c x$. The split of the difference
  $2c(2 c x + 1)$ gives a linear equation only if $c$ is twice a square, so $c = 2$ is kept, and the split is
  forced. _Outcome: a single point_, his own.
- III.13 at level R: $c = 2 sigma^2$. _Outcome: a rational curve_ (Comp.).

Negation identifies the two problems (inventory), but the two constructions differ: III.12 frees a square,
while III.13 fixes the numbers so that one condition is $x^2$.

== III.15 and III.16 <sec-III15>

_Problems (Heath, pp. 162--165)._ Three numbers such that the product of any two plus (III.15), or minus (III.16),
their sum is a square.

_Solutions._ III.15 has two. First: by the Lemma $a^2 (a + 1)^2 + a^2 + (a + 1)^2 = (a^2 + a + 1)^2$, the numbers
$4$, $9$ and $x$, and the double equation $5x + 4$, $10x + 9$ gives $x = 28$. "Otherwise": two numbers $y$, $4y + 3$,
for which $(A + 1) : (B + 1)$ is a ratio of squares, with $4y^2 + 8y + 3 = (2y - 3)^2$; then the double equation for
the third, by "the usual method": $(3\/10, 21\/5, 7\/10)$. III.16 uses the second method only ("we fall into the
same difficulty"): $(13\/8, 7\/2, 3)$.

_Maps._
- III.15, first method, at level L: $a$ free, $x = 4(a^2 + a + 1)$. _Outcome: a rational curve_ (Comp.).
- III.15, second method, at level L: the ratio of squares $kappa^2$, the square $(kappa (A + 1) - rho)^2$ and the
  split of the double equation are free. _Outcome: degree 2_ (Comp.): the point determines only $kappa^2$.

_On the family (F2)._ Write the conditions as $(A + epsilon)(B + epsilon) - 1 = sq$. One formula gives the second
method of III.15 at $epsilon = 1$ and Diophantus' III.16 at $epsilon = -1$, with his values (Comp.): one
construction, of degree 2.

_Level T._ In the variables $A plus.minus 1$ etc. both problems are III.11 with $a = 1$, and the regular third number of
IV.19 and V.3 gives a birational map, as there (Comp.).

== IV.19 <sec-IV19>

_Problem (Heath, pp. 177--178)._ Three numbers such that the product of any two plus 1 is a square,
"indeterminately".

_Solution._ The products $(k x + 1)^2 - 1$ and $(l x + 1)^2 - 1$, with the second number $x$, make the last
condition a square identically when $k$, $l$ are "any two consecutive numbers"; with $1$, $2$:
$(x + 2, x, 4x + 4)$.

_Map._ At level L, $k$ and $x$ are both free: $(k^2 x + 2k, x, (k + 1)^2 x + 2(k + 1))$. _Outcome: a rational surface_
(Comp.). These are the triples $\{A, B, A + B + 2r\}$ with $A B + 1 = r^2$, the "regular" Diophantine triples.

== III.19 <sec-III19>

_Problem (Heath, pp. 166--167)._ Four numbers such that the square of their sum plus or minus each is a square: a
rational fourfold.

_Solution._ Since $h^2 plus.minus 2 p b$ is a square for a right triangle, four triangles with a common hypotenuse
are needed: "we saw how to divide a square into two squares in an infinite number of ways" (II.8). Diophantus builds
four with hypotenuse 65, and the numbers are $2 p_i b_i x^2$, with sum $65 x$.

_Map._ At level L, the stated method of II.8 gives four points of the circle, with slopes $t_i$; his triangles are
$t = 1\/2, 2\/3, 4\/7, 7\/9$. _Outcome: birational_ (Comp.).

== IV.6 and IV.7 <sec-IV6>

_Problems (Heath, pp. 169--170)._ To add the same square $m^2$ to a cube $x^3$ and a square $y^2$, so that the sums
are a cube and a square (IV.6), or a square and a cube (IV.7, "the opposite").

_Solutions._ IV.6: the square $9 x^2$; the factors $9$, $1$ give the added square $((9 - 1)\/2)^2 x^2 = 16 x^2$; and
$x^3 + 16 x^2 = 8 x^3$, $x = 16\/7$. IV.7: he supposes that the square plus $m^2$ is the cube $x^3$ itself, puts
$x^3 = a^2 + b^2$ and $m^2 = 2 a b$ with $a, b = x, 2x$, and $5 x^2$ a cube: $x = 5$. His second solution makes the
same supposition.

_Maps._
- IV.6 at level L: $y = k x$, the factors of $k^2$, and the cube $(t x)^3$ are free. _Outcome: birational_
  (Comp.).
- IV.7 at level L: $b = 2 k^2 a$ and the cube root are free. _Outcome: a rational surface_ (Comp.), contained in
  the locus where the two cubes coincide, $c = x$.

Rationality of IV.7 over $QQ$ is open (inventory: rational over $overline(QQ)$), and Diophantus' construction does
not decide it.

== IV.38 <sec-IV38>

_Problem (Heath, p. 196)._ Three numbers whose sum times the first is a triangular number, times the second a square,
times the third a cube.

_Solution._ The sum is $X^2$, and the numbers are $T\/X^2$, $Q\/X^2$, $K\/X^2$ with $T + Q + K = X^4$. Then
$Q = (X^2 - 1)^2$, $K = 8$, $T = 2X^2 - 9$, and $8 T + 1 = 16 X^2 - 71 = (4X - 1)^2$ gives $X = 9$.

_Maps._ In general $Q = (X^2 - beta)^2$ and $K = tau^3$. Then $8T + 1$ has leading coefficient $16 beta$, which must
be a square.
- Level L: $beta = 1$ kept; $tau$ and the last square $(4X - rho)^2$ are free. _Outcome: a rational surface_
  (Comp.).
- Level R: $beta = sigma^2$. _Outcome: degree 4_ (Comp.).

== V.27 and V.28 <sec-V27>

_Problems (Heath, pp. 222--223)._ Three squares such that the sum of any two plus (V.27, $a = 15$), or minus
(V.28, $a = 13$), a given number is a square.

_Solutions._ V.27: one square $9$; the other two must each give a square with $24 = 9 + 15$ added, so their sides are
half the differences of the factor pairs $4\/x, 6x$ and $3\/x, 8x$. The last condition
$25\/(4x^2) + 25x^2 - 9 = 25 x^2$ gives $x = 5\/6$. V.28: one square $25$, the factor pairs $(3x, 4\/x)$ and
$(4x, 3\/x)$ of $12$, and the term in $1\/x^2$ kept: $x = 2$.

_Maps._ In general, the first square is $c^2$, $D = c^2 + a$, and the sides are $(alpha_i\/x - (D\/alpha_i) x)\/2$.
The last step needs $alpha_1^2 + alpha_2^2$ to be a square, as his $4^2 + 3^2$ is, and then $x$ is determined.
- Level L: the ratio $3 : 4$ is kept, and $c$ is free. _Outcome: a rational curve_ (Comp.).
- Level R: $alpha$ runs over the Pythagorean pairs. _Outcome: a rational surface_ (Comp.).

_On the family (F1)._ V.28 is V.27 at $a |-> -a$, and Diophantus' squares $25$, $169\/16$, $4$ come from the same map,
with the same ratio (Comp.): one construction.

== V.15, V.16 and V.17: cubic threefolds <sec-V15>

_Problems (Heath, pp. 212--215)._ Three numbers such that the cube of their sum $s$ plus each (V.15), minus each (V.16),
or each minus it (V.17), is a cube. The inventory finds smooth cubic threefolds. V.16 and V.17 are the same variety:
change the sign of the cube roots.

_Solutions._
- V.15: the sides $2, 3, 4$ give the numbers $7x^3$, $26x^3$, $63x^3$, whose sum $96 x^3 = x$ needs $96$ to be a
  square. So Diophantus looks for three cubes, each minus 1, with a square sum. He takes the sides $m + 1$, $2 - m$
  and $2$: the terms in $m^3$ cancel, and the coefficient $9$ of $m^2$ is a square. Then
  $9m^2 - 9m + 14 = (3m - 4)^2$ gives $m = 2\/15$, and $x = 5\/18$.
- V.17: likewise, with the sides $m$, $3 - m$, $1$ and $(3m - 7)^2$: $m = 6\/5$, $x = 5\/17$.
- V.16: the cubes must lie between $0$ and $1$, and $3$ minus their sum must be a square. He takes the square
  $9\/4$, so that $162 = 5^3 + 4^3 - 3^3$ (in sixths), and "we have it in the Porisms" that a difference of two
  cubes is a sum of two cubes: $4^3 - 3^3 = (40\/91)^3 + (303\/91)^3$, as Vieta writes it. Bachet thought the
  square $9\/4$ was found by accident; Fermat disagreed and suggested a method (Heath, p. 213, note).

_Maps._ In general the sides are $m$, $3 kappa^2 - m$ and $gamma$, so that the coefficient $9 kappa^2$ of $m^2$ is a
square, and the square is $(tau - 3 kappa m)^2$.
- V.15 and V.17 at level L: $kappa = 1$ (his $3$), with $gamma$ and $tau$ free. _Outcome: a rational surface_ for
  each (Comp.).
- V.15 and V.17 at level R: $kappa$ free. _Outcome: degree 2_ for each (Comp.): the point determines only
  $kappa^2$. A smooth cubic threefold is not rational over $CC$ (Clemens--Griffiths), so degree 2 is the least a
  dominant map can have. This is the classical degree-2 unirational parametrization, found by Diophantus' own steps.
- V.16 at level L: the square $9\/4$ and the decomposition $162 = 5^3 + 4^3 - 3^3$ are tied to his values, and the
  Porism is applied once. _Outcome: a single point_ (Comp.).

_On the family (F2)._ The series is $x_i - delta s^3 = u_i^3$ with $delta = -1$ (V.15) and $delta = 1$ (V.17, and V.16
after changing the sign of $u$). One formula gives V.15 and V.17: one construction. For V.16 it gives negative
cube roots, and positivity (cubes between $0$ and $1$) is what sends Diophantus to the Porism.

== Summary for the rational and cubic threefolds and the fourfold III.19 <sec-3folds-summary>

#table(columns: (auto, auto, auto, auto), stroke: 0.4pt + luma(170), inset: 4pt,
  [*Problem*], [*Level L*], [*Levels R, T*], [*On its family*],
  [II.32], [birational], [], [one construction with II.33],
  [II.33], [a curve], [T: birational], [a slice of the map of II.32],
  [II.34, II.35], [birational], [], [one construction],
  [III.1], [a surface], [T: birational (so rational over $QQ$)], [in the series of II.34, II.35],
  [III.2, III.3, III.4], [birational], [], [one construction],
  [III.10, III.11], [degree 4], [T: birational (the regular third number of IV.19, V.3)], [one construction on (F1)],
  [III.12], [a surface], [], [],
  [III.13], [a single point], [R: a curve], [],
  [III.15], [a curve (first method); degree 2 (second)], [T: birational], [second method: one construction with III.16],
  [III.16], [degree 2], [T: birational], [likewise],
  [IV.19], [a surface (the regular triples)], [], [],
  [III.19 (fourfold)], [birational], [], [],
  [IV.6], [birational], [], [],
  [IV.7], [a surface ($c = x$)], [], [],
  [IV.38], [a surface], [R: degree 4], [],
  [V.27, V.28], [a curve], [R: a surface], [one construction on (F1)],
  [V.15, V.17 (cubic)], [a surface], [R: degree 2], [one construction],
  [V.16 (cubic)], [a single point (the Porism)], [], [V.17 with the cube roots negated; positivity decides],
)

== Calabi--Yau threefolds and the fourfold IV.20 <sec-cy>

A Calabi--Yau variety is not uniruled, so the image of a construction is at most a surface on a threefold, and at
most a threefold on the fourfold IV.20. In every problem below it is smaller still.

_IV.16 and IV.17 (Heath, p. 176)._ The sum a square, and $A^2 + B$, $B^2 + C$, $C^2 + A$ squares (IV.16), or the same
with minus (IV.17, "precisely similar"). Diophantus takes $B = 4x$; the split $4x = 2x dot 2$ gives $A = x - 1$; then
$C = (4x + 1)^2 - 16 x^2 = 8x + 1$, and the sum $13 x = 169 y^2$. Finally
$C^2 + A = y^2 (10816 y^2 + 221)$, and $(104 y + 1)^2$ gives $y = 55\/52$. His numbers make two constant terms vanish
(that of the sum, and that of $C^2 + A$), and this fixes $B = 4x$, the split and the "$+ 1$". At level L only the
last square $(104 y + kappa)^2$ is free. _Outcome: a rational curve_ (Comp.), for both members of the family
$A^2 + epsilon B$, ..., which share one formula (Comp.).

_IV.20 (Heath, pp. 179--181)._ Four numbers such that each product plus 1 is a square: a fourfold. The first
number is $x$, and the products with it are $(k x + 1)^2 - 1$ for consecutive $k = 1, 2, 3$, so that every condition but
one holds; the last, $9x^2 + 24x + 13 = (3x - 4)^2$, gives $x = 1\/16$. At level L the first coefficient $k$ is free
("the number next following", as in IV.19), and so is the last square. _Outcome: a rational surface_ (Comp.).

_IV.22 and IV.23 (Heath, pp. 183--184)._ The product of the three plus (IV.22) or minus (IV.23) each is a square.
- IV.22: the product $x^2 + 2x$, the first number $1$; the second number $(x + m)^2 - (x^2 + 2x)$ must divide the
  product, which forces $m = 2$; then the third is $x\/2$, and $x^2 + 2x + x\/2 = 4x^2$. At level L only the last
  square $(kappa x)^2$ is free: _a rational curve_ (Comp.). At level R, with the product $(x + psi)^2 - psi^2$ and the
  first number $psi^2$ (the divisibility needs a square): _a rational surface_ (Comp.).
- IV.23: the first number $x$, the product $x^2 + x$, the second $1$, the third $x + 1$; the double equation has the
  difference $x = 1\/2 dot 2x$, and $x = 17\/8$. At level L the square in the product and the second number are free,
  and the split is forced. _Outcome: a rational surface_ (Comp.).

The two are isomorphic (inventory), but the constructions differ: IV.23 frees two numbers that IV.22 must fix.

_V.3 and V.4 (Heath, pp. 201--202)._ Three numbers such that each, and each product, plus (V.3) or minus (V.4) a
given number is a square. "We have it in the Porisms" that two such numbers come from consecutive squares,
$y^2 - a$ and $(y + 1)^2 - a$. The third is twice their sum minus 1, the regular extension, so that only
$(2y + 1)^2 - 3a$ remains to be made a square. At level L its square is free. _Outcome: a rational curve_ (Comp.),
and V.4 is the member $a |-> -a$ of the same construction (F1).

_V.21--V.26 (Heath, pp. 217--222)._ Three squares such that the product plus each (V.21), the product minus each
(V.22), or each minus the product (V.23) is a square; V.24--26 "reduce to" these, with the same squares.
- V.21: the squares $q_i^2 x^2$, with $q_i$ the ratio of the legs of a right triangle, and the product $x^2$; so
  $q_1 q_2 q_3$ must be a square. Diophantus takes $(3, 4, 5)$ arbitrarily, and then "this is easy": $(9, 40, 41)$
  and $(8, 15, 17)$. Heath's reconstruction forms them from $(h_1, p_1)$ and from $(h_1, b_1)$. It reproduces
  Diophantus' squares $16\/9$, $100\/9$, $4\/25$, and with it level L has the first triangle free. _Outcome: a
  rational curve_ (Comp.).
- V.22 and V.23: these need two triangles with areas in the ratio 5. Diophantus takes $(5, 12, 13)$ and $(3, 4, 5)$,
  and derives the triangles $(13\/2, 60\/13, .)$ and $(5\/2, 12\/5, .)$; the method for the auxiliary problem is
  only obscurely indicated (Heath). At level L: _a single point_ each, $x = 65\/48$ and $x = 48\/65$ (Comp.).

== Summary for the Calabi--Yau varieties <sec-cy-summary>

#table(columns: (auto, auto, auto, auto), stroke: 0.4pt + luma(170), inset: 4pt,
  [*Problem*], [*Level L*], [*Level R*], [*On its family*],
  [IV.16, IV.17], [a curve], [], [one construction],
  [IV.20 (fourfold)], [a surface], [], [],
  [IV.22], [a curve], [a surface], [],
  [IV.23], [a surface], [], [isomorphic to IV.22; a different construction],
  [V.3, V.4], [a curve], [], [one construction on (F1)],
  [V.21, V.24], [a curve (Heath's reconstruction)], [], [the same squares],
  [V.22, V.25; V.23, V.26], [a single point], [], [the same squares],
)

== Kummer and general-type threefolds <sec-kummer>

_Lemma II to V.7, V.7 and V.8 (Heath, pp. 203--206)._ The Kummer threefolds of the inventory.
- Lemma II: three right triangles with equal areas. By Lemma I, $x^2 + x + 1 = (x - 2)^2$ gives two numbers $3, 5$
  with $a^2 + a b + b^2 = 7^2$. The triangles formed from $(c, a)$, $(c, b)$ and $(c, a + b)$ then have the equal
  areas $a b c (a + b)$, a property that Diophantus assumes tacitly (Heath's note): $(40, 42, 58)$, $(24, 70, 74)$,
  $(15, 112, 113)$.
- V.7: three numbers whose squares plus or minus their sum are squares. The numbers are the hypotenuses times $x$,
  and their sum is four times the common area.
- V.8: the products of pairs plus or minus the sum are squares. The products are made equal to the squares of the
  hypotenuses (the Lemma to V.8), and again the sum is four times the area.

At level L the square $(x - rho)^2$ of Lemma I is free, and everything else follows. _Outcome: a rational curve_ for each
(Comp.), with Diophantus' values at $rho = 2$; V.8 gives the numbers with numerator $781543$, as in Tannery's text.

_V.5 and V.6 (Heath, pp. 202--203)._ The threefolds of general type. "We have it in the Porisms" that $y^2$,
$(y + 1)^2$ and $2(y^2 + (y + 1)^2) + 2$ satisfy all the conditions of V.5 except that the third must be a square; V.6
adds 2 to each. Both then need $y^2 + y + 1$ to be a square, $(y - rho)^2$. _Outcome: a rational curve_ for each (Comp.).
On a threefold of general type the rational points are expected to lie on a proper closed subset (the
Bombieri--Lang conjecture), and Diophantus' curve is one rational curve in it.

== Summary for the Kummer and general-type threefolds

#table(columns: (auto, auto), stroke: 0.4pt + luma(170), inset: 4pt,
  [*Problem*], [*Level L*],
  [Lemma II to V.7, V.7, V.8], [a rational curve (one parameter, from Lemma I)],
  [V.5, V.6], [a rational curve (the Porism)],
)

#bibliography("arithmetica-inventory.bib", title: "References", style: "springer-mathphys")
