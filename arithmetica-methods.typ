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

*From a solution to a map.* The preprint @preprint (§1) reads Diophantus' solutions by two rules:
#enum(numbering: "(i)",
  [at each point where Diophantus makes a seemingly arbitrary choice, substitute a general
  parameter;],
  [at each point where he chooses a quantity subject to a condition that the text alludes to,
  substitute the generic solution of that condition, in the generality in which the _Arithmetica_
  itself can solve it.])

Rule (ii) is recursive, with rule (i) as its base case. The result is a rational map
$phi : AA^m arrow.r.dashed X$ over $QQ$, and the points obtained are $phi(QQ^m)$ (where $phi$ is defined).

*Given numbers.* Many problems contain a "given number", and Diophantus always picks a value for
it (12 in V.1, 6 in IV.32). We assume that he means the problem in general, and that he picks a
value only for ease of exposition, since his notation allows only one unknown at a time. So a
given number is a parameter of the variety: $X$ becomes a family $X_a$, and we also record any
condition on $a$ that the construction needs.

*Outcomes.* For $X$ of dimension $d$:

#table(columns: (auto, 1fr, auto), stroke: 0.4pt + luma(170), inset: 4pt,
  [*Outcome*], [*Meaning*], [*In the preprint*],
  [birational], [$phi$ is dominant and birational, so $X$ is rational over $QQ$ and $phi$ reaches all
    rational points of a dense open subset], [II.20, II.31],
  [degree $n$], [$phi$ is dominant of degree $n > 1$: the points obtained are dense but form a thin set], [IV.32 ($n = 2$)],
  [dense via a section], [the image is a section of a fibration, of infinite order on the generic
    fibre, so its multiples are Zariski dense], [III.17],
  [subvariety], [the image is a proper subvariety, such as a rational curve], [IV.18, V.29],
  [failure], [the construction works only for special values; we record where Diophantus' own
    way out leads], [],
)

What Diophantus' construction gives is kept apart from what a modern step adds to it (the group
law, Fermat's iteration).

*Status labels.* As in the inventory: a Lemma is proved by hand, and "Comp." marks an exact
computation in `arithmetica-methods.gp`. For each map it checks that $phi$ lands on $X$, the rank
of its Jacobian matrix over $QQ("parameters")$ (equal to $dim X$ exactly when $phi$ is dominant,
since $X$ is irreducible), an inverse map where $phi$ is birational, and that Diophantus' values of
the parameters give his numbers.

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

_Outcome: birational_ (Comp.). Geometrically, $u - A = lambda$ is a conic bundle on $X$, and
$v = 2 lambda A + mu$ is the pencil of lines through the point at infinity of the fibre.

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
There are three ways to read the solution.
+ The value $lambda = 1$ is chosen for the second step, and only $mu$ is free. Then the map
  $mu |-> (x + 1, 2x + 1, x, mu x)$ with $x = 3\/(mu^2 - 4)$ parametrizes the single conic
  $A - u = 1$. _Outcome: subvariety_ (a conic; Comp.).
+ The value $lambda = 1$ is only for exposition, and the second step is done for general $lambda$
  as in II.20, with the square $(2 lambda x + nu)^2$, which uses the point at infinity of the conic.
  Then $x = (nu^2 - lambda^4 + lambda)\/(4 lambda^3 - 4 lambda nu - 1)$, with inverse
  $lambda = A - u$, $nu = v - 2 lambda u$. _Outcome: birational_ (Comp.).

+ The value $lambda = 1$ is a choice subject to the condition that makes the second step work,
  namely that $lambda^4 - lambda$ be a square, and rule (ii) asks for the generic solution of
  $s^2 = lambda^4 - lambda$. With $lambda = 1\/t$ and $t = -T$ this is the elliptic curve
  $Y^2 = T^3 + 1$, which has rank 0 and six torsion points (Euler; Comp.). So
  $lambda in {0, 1, -1\/2, infinity}$, and the construction gives three conics. For $lambda = -1\/2$
  the numbers are $x - 1\/2$ and $1\/4 - x$, never both positive, and $lambda = 0$ gives $B = 0$.
  With Diophantus' positivity only his $lambda = 1$ remains, as in reading (a).

The rules alone do not decide between the readings. The first is the literal one, and the third
justifies it by rule (ii). The second needs Diophantus' second step to be replaced by the one he
uses in II.20.

#bibliography("arithmetica-inventory.bib", title: "References", style: "springer-mathphys")
