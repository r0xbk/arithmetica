#set document(title: [The varieties of the Arabic books of Diophantus' Arithmetica])
#set page(paper: "a4", margin: (x: 1.8cm, y: 2.0cm), numbering: "1")
#set text(font: "New Computer Modern", size: 10.5pt)
#set par(justify: true)
// `supplement: none` makes a reference to a section print as its bare number, written §@label
#set heading(numbering: "1.", supplement: none)
#set enum(numbering: "(a)")
#show link: set text(fill: blue.darken(20%))

#let thm(title, body) = block(stroke: 0.6pt + black, inset: 9pt, radius: 3pt, width: 100%)[
  *#title* #body
]
#let note(body) = block(fill: luma(240), inset: 8pt, radius: 3pt, width: 100%, body)
#let bk(..rows) = {
  set text(size: 8.6pt)
  set par(justify: false)
  table(
    columns: (3.6em, 1fr, 1.2fr, 1.25fr, 4.6em),
    stroke: 0.4pt + luma(170),
    inset: (x: 3pt, y: 2.5pt),
    align: left + top,
    table.header([*No.*], [*Problem*], [*Equations*], [*Variety*], [*Status*]),
    ..rows,
  )
}
#let sq = $square$

#align(center)[
  #text(size: 16pt, weight: "bold")[The varieties of the Arabic books of Diophantus' _Arithmetica_]
  #v(2mm)
  #text(size: 10pt)[Books 4--7, which survive only in Arabic: the equations of every problem and
  the algebro-geometric type of each system]
  #v(1mm)
  #text(size: 9pt)[December 2026]
  #v(1mm)
  #text(size: 9pt, style: "italic")[The companion programs (PARI/GP and Singular) and their output
  are in the repository #link("https://github.com/r0xbk/arithmetica")[`github.com/r0xbk/arithmetica`]
  (§@sec-repro).]
]

#v(3mm)

#block(inset: (x: 1.2em))[
  #set text(size: 9.5pt)
  *Abstract.* Each of the 103 problems of the four books of Diophantus' _Arithmetica_ that survive
  only in Arabic (Books IV--VII in the numbering of Christianidis and Oaks, here Books 4--7) is written as a system
  of polynomial equations, and the variety it defines is classified. Ninety-three are finite sets
  or varieties that are rational over $QQ$: curves, surfaces and threefolds. A single lemma on
  weighted homogeneous equations accounts for 38 of them. The ten exceptions are four smooth cubic
  surfaces that are not rational over $QQ$ for Diophantus' numbers (*5.13--16*), an elliptic curve of
  rank 0 (*6.11*), a curve of genus 2 (*6.17*), a Fano threefold with four nodes, unirational over
  $QQ$ but not rational, even over $CC$, by its intermediate Jacobian (*6.18--20*), and an elliptic
  surface of Kodaira dimension 1 with Zariski-dense rational points (*6.21*). In the six Greek books,
  46 of 200 items are not rational even over $overline(QQ)$; in the Arabic books six are. So the Arabic books are
  of a much simpler geometric type.
]

#v(2mm)

Four books of Diophantus' _Arithmetica_ survive only in an Arabic translation, attributed to
Qusṭā ibn Lūqā, in a single manuscript in Mashhad. Fuat Sezgin identified it in 1968, and it was
edited by Sesiano @sesiano and by Rashed @rashed (see @co, §1.4). They come between the Greek Books I--III and the Greek books that Heath numbers IV--VI
@heath. This note goes through all their problems, as the companion note @inventory does for the
six Greek books. Each problem is written as a system of equations, and the variety it defines is
classified.

The question behind the note is whether the Arabic books are of a simpler geometric type than the
Greek ones. For all but ten of the problems the type is simple: each defines a finite set or a
variety that is rational over $QQ$ (in three cases a union of such), a curve, a surface or a
threefold. This holds for every problem of Books 4 and 7. One lemma (§@sec-lemma) and a few
conics do almost all of the work. The exceptions are four cubic surfaces at the end of Book 5
(§@sec-cubics) and, in Book 6, two curves, three threefolds and a surface (§@sec-curves,
§@sec-vi18). The cubic surfaces *5.13--16* are rational over
$overline(QQ)$ but, for Diophantus' numbers, not over $QQ$. In them Diophantus uses the
tangent-plane construction behind the unirationality of cubic surfaces. In *6.11* he finds the only
positive solution on an elliptic curve of rank 0. *6.17* is the genus-2 curve
$y^2 = x^6 + x^2 + 1$, whose rational points Wetherell determined @wetherell @flynn-wetherell.
*6.18--20* are one threefold up to twists, a Fano threefold with four nodes. It is unirational over
$QQ$ and has no Brauer obstruction, but it is not rational: as a conic bundle its intermediate
Jacobian is a Prym variety that is not a product of Jacobians. *6.21* is an elliptic
surface of Kodaira dimension 1 whose rational points are Zariski dense. Book 7 is entirely
rational (§@sec-b7). §@sec-summary counts the types and compares them with the Greek books.

= Conventions <sec-conv>

*Source and numbering.* The problems were read in the English translation of Christianidis and
Oaks @co (pp. 328--434, with commentary pp. 581--664 and a conspectus pp. 812--840), whose
numbering is used with one change: their Books IV--VII are written here with Arabic numerals, as
Books 4--7, and Roman numerals are kept for the Greek books. So *4.9* is problem 9 of the Arabic
Book 4 (IV.9 in @co), and *IV.24* is problem 24 of the Greek Book IV, in Heath's numbering as in
@inventory (IV#super[G].24 in @co). References to problems are printed in bold, which sets them
apart from the numbered statements of this note, such as Lemma 1. Book 4 has 44 problems. After
*4.9* two further problems follow with only a sketch of the method (here *4.9.1* and *4.9.2*), and
after *4.33* further variations are listed without solution. *4.26*, *4.42* and *4.44* have
several parts. Book 5 has 16 problems, Book 6 has 23 and Book 7 has 18.

*Equations.* As in @inventory, the unknowns are the sides: "a cube" is $x^3$, "a square" is
$y^2$, and "$X$ is a square" becomes $X = z^2$ with a new unknown $z$, similarly for cubes. When
the cube and the square are themselves squared or cubed, as in "a cube of the cube and a square of
the square", this gives $x^9$ and $y^4$. Given numbers are parameters $a, b$, and given multiples
are $m, n$. The machine checks keep them symbolic, so they hold for all values. Diophantus' values
and his answer are recorded for every problem where the text gives them.

*Classification.* Varieties are classified over $overline(QQ)$ up to birational equivalence, with
rationality over $QQ$ added where it is decided. Labels: _el._ means immediate from the equations;
_L1_ means by Lemma 1 (§@sec-lemma). _A_, _C_, _D_, _E_ and _F_ refer to Parts A, C, D, E and
F of `arithmetica-arabic.gp` (§@sec-repro): Part A checks a parametrization and its inverse, Part
C the points of a determinate problem, Part D the curves of §@sec-curves, Part E the cubic
surfaces of §@sec-cubics, Part F the problems *6.18--21* of §@sec-vi18, and Part G the
parametrizations and answers for the rest of Book 6 and for Book 7. _Sing_ refers to the
Singular script `arithmetica-arabic.sing`, which finds the singular points in §@sec-vi18 and for
*7.17*.
_Evidence_ is support
that is not a proof, such as a search for points of small height. A _diorismos_ is a condition that Diophantus
states on the given numbers for a solution to exist.

= A lemma on weighted homogeneous equations <sec-lemma>

The problems of Book 4 and early Book 5 are about cubes and squares, such as "two cubes whose
sum is a square" ($x^3 + y^3 = z^2$). Their equations are homogeneous for suitable positive
weights of the unknowns: $(2, 2, 3)$ for $x^3 + y^3 = z^2$, or $(4, 9, 18)$ for
$x^9 + y^4 = z^2$.

#thm[Lemma 1.][Let $S subset AA^n$ be an irreducible variety over a field $k$, not contained in
a coordinate hyperplane, defined by polynomials that are homogeneous for positive integer weights
$w_1, dots, w_n$ with $gcd(w_i) = 1$. Let $K_0 subset k(S)$ be the field generated by the
Laurent monomials of weight 0 in the coordinates, and $mu$ a Laurent monomial of weight 1. Then
$mu$ is transcendental over $K_0$ and $k(S) = K_0(mu)$. So $S$ is birational over $k$ to
$C times AA^1$, where $C$ is any variety with function field $K_0$, and $S$ is rational over $k$
if $C$ is.]

_Proof._ A Laurent monomial of weight 1 exists because the weights have gcd 1. Each coordinate
is $x_i = (x_i mu^(-w_i)) dot mu^(w_i)$, and $x_i mu^(-w_i)$ has weight 0, so
$k(S) = K_0(mu)$. For $lambda in k^times$, the substitution $x_i |-> lambda^(w_i) x_i$ maps $S$ to
itself. So it induces an automorphism of $k(S)$ that fixes $K_0$ and sends $mu$ to $lambda mu$. If
$mu$ were algebraic over $K_0$, it would have only finitely many images under such
automorphisms, but the $lambda mu$ are distinct (for $k$ infinite). #h(1fr) $square$

In practice, $K_0$ is generated by two or three explicit weight-0 monomials, and $C$ is a line or
a conic with a rational point. Then the lemma gives a parametrization over $QQ$ with two
parameters: a coordinate $t$ (or $q$, $k$, $r$) on $C$, and $s = mu$. For example, for
$x^3 + y^3 = z^2$ the weight-0 monomials are generated by $t = x\/y$ and $v = z^2\/y^3$, with
$v = t^3 + 1$, so $C$ is the line with coordinate $t$. With $s = z\/y$ (weight 1),
$ x = t s^2 \/ (t^3 + 1), quad y = s^2 \/ (t^3 + 1), quad z = s^3 \/ (t^3 + 1), $
with inverse $t = x\/y$, $s = z\/y$. In the tables, the Variety column gives the coordinates on
$C$ and its equation. Part A of `arithmetica-arabic.gp` checks, for every such problem, that the
parametrization satisfies the equations identically and that the inverse recovers the
parameters.

Equations with a single term on each side, such as $x^2 y^2 = z^3$, are binomial. They define
toric varieties, which are rational over $QQ$, with an obvious monomial parametrization (also
checked in Part A).

*Diophantus' choices.* In *4.1* Diophantus takes the side of the smaller cube to be one Thing, the
side of the greater two Things, and the side of the square six Things. These are the parameter
values $t = 2$ and $s = 6$, and he obtains the point $(x, y, z) = (8, 4, 24)$: the cubes are 512
and 64. Part B of `arithmetica-arabic.gp` lists the parameters of every answer in Books 4 and 5.
Whether, problem by problem, his construction _is_ the parametrization of the lemma is a question
of method, not of classification, and is left aside here.

= Two curves in Book 6 <sec-curves>

#thm[Proposition 2 (*6.11*).][*6.11* asks for a cube $c = x^3$ such that $c + c^2$ is a square:
$x^3 + x^6 = s^2$. The map $(x, s) |-> (u, Y) = (1\/x, s\/x^3)$ is birational onto the elliptic
curve $E: Y^2 = u^3 + 1$, of conductor 36, and $E(QQ) tilde.equiv ZZ\/6$, generated by $(2, 3)$.
So the cubes with $c + c^2$ a square are $c = 0$, $c = -1$ and $c = 1\/8$. Diophantus' answer
$c = 1\/8$ is the only positive solution.]

_Proof._ $x^3 + x^6 = s^2$ becomes $Y^2 = u^3 + 1$ after division by $x^6$. The inverse is
$x = 1\/u$, $s = Y\/u^3$. The torsion subgroup of $E(QQ)$ is cyclic of order 6, generated by
$(2, 3)$, and a 2-descent bounds the rank by 0 (Comp. D; $E$ is the curve 36a1 of Cremona's
tables). The six points are $O$, $(0, plus.minus 1)$, $(-1, 0)$ and $(2, plus.minus 3)$. Here $O$ gives
$c = 0$, $u = 0$ gives the points at infinity of the original model, $u = -1$ gives $c = -1$, and
$u = 2$ gives $x = 1\/2$, $c = 1\/8$. #h(1fr) $square$

Diophantus takes the side of the square to be $k$ Cubes, $k x^3$. Then $k^2 x^6 = x^6 + x^3$ gives
$x^3 = 1\/(k^2 - 1)$, so he needs $k^2 - 1$ to be a cube, and he takes $k = 3$, $k^2 - 1 = 8$. His
auxiliary condition $k^2 = c^3 + 1$ is the Weierstrass equation of $E$, with $(u, Y) = (c, k)$, and
his $x = 1\/c$ is the birational map above. His choice $(c, k) = (2, 3)$ is the generator of
$E(QQ)$, a point of order 6. By the proposition he could not have found another positive
solution.

#thm[Proposition 3 (*6.17*).][*6.17* asks for three squares, each the side of the next, with a square
sum: $x^2 + x^4 + x^8 = s^2$. With $y = s\/x$ this is the curve $C: y^2 = x^6 + x^2 + 1$ of
genus 2. Its rational points are $infinity_+$, $infinity_-$, $(0, plus.minus 1)$ and
$(plus.minus 1\/2, plus.minus 9\/8)$ (Wetherell @wetherell; Flynn and Wetherell @flynn-wetherell;
Tho @tho). So the only nontrivial solution is Diophantus' $x^2 = 1\/4$: the squares $1\/4$,
$1\/16$ and $1\/256$, with sum $81\/256$.]

The discriminant of $x^6 + x^2 + 1$ is $-2^6 dot 31^2 != 0$, so $C$ has genus 2. $C$ is bielliptic:
$(x, y) |-> (x^2, y)$ maps it to $E_a: Y^2 = u^3 + u + 1$ (conductor 496), and
$(x, y) |-> (1\/x^2, y\/x^3)$ to $E_b: Y^2 = v^3 + v^2 + 1$ (conductor 248). Both have rank 1,
generated by $(0, 1)$ (Comp. D). So the Jacobian of $C$, which is isogenous to $E_a times E_b$, has
rank 2, equal to the genus, and Chabauty's method does not apply directly. Wetherell's thesis
first determined $C(QQ)$ by covering it with genus-5 curves. Flynn and Wetherell reproved it with
elliptic curves over a cubic field, and Tho gave another proof. This was the motivating example of
Flynn and Wetherell, who cite the problem as VI.17 of Sesiano's edition (*6.17* here).

Diophantus takes the side of the sum to be $x^4 + 1\/2$. Then
$x^8 + x^4 + 1\/4 = x^8 + x^4 + x^2$ gives $x^2 = 1\/4$. On $E_a$ his point is $(1\/4, 9\/8)$,
$-2$ times the generator, and on $E_b$ it is $(4, 9)$, $-3$ times the generator. A search for
points of small height on $C$ finds nothing else (Comp. D, Evidence), as it must.

= The cubic surfaces *5.13--16* <sec-cubics>

The last four problems of Book 5 ask for a cube $x^3$ and two numbers $y$, $z$ whose sum is a
given multiple of the square of the side, plus or minus a given number, such that each number
added to the cube, or subtracted from it, or the cube subtracted from it, gives a cube
(@co, pp. 387--391). With $u^3$ and $v^3$ for these cubes:

#{
  set text(size: 8.6pt)
  set par(justify: false)
  table(
    columns: (3.6em, 1.45fr, 1fr, 3.6em, 1fr),
    stroke: 0.4pt + luma(170),
    inset: (x: 3pt, y: 2.5pt),
    align: left + top,
    table.header([*No.*], [*Equations*], [*Eliminating $y$, $z$*], [*$(m, a)$*], [*Diophantus' answer*]),
    [*5.13*], [$x^3 + y = u^3$, $x^3 + z = v^3$, $y + z = m x^2 + a$], [$u^3 + v^3 - 2x^3 = m x^2 + a$], [$(9, 30)$], [$x = 7\/5$, $u = 17\/5$, $v = 12\/5$],
    [*5.14*], [$x^3 - y = u^3$, $x^3 - z = v^3$, $y + z = m x^2 - a$], [$2x^3 - u^3 - v^3 = m x^2 - a$], [$(9, 26)$], [$x = 7\/3$, $u = 1\/3$, $v = 4\/3$],
    [*5.15*], [$x^3 + y = u^3$, $x^3 - z = v^3$, $y + z = m x^2 - a$], [$u^3 - v^3 = m x^2 - a$], [$(9, 18)$], [$x = 3$, $u = 4$, $v = 1$],
    [*5.16*], [$x^3 - y = u^3$, $z - x^3 = v^3$, $y + z = m x^2 - a$], [$2x^3 - u^3 + v^3 = m x^2 - a$], [$(9, 16)$], [$x = 5\/3$, $u = 2\/3$, $v = 1\/3$],
  )
}

Eliminating $y$ and $z$ leaves one cubic equation in $x$, $u$, $v$. Let $S subset PP^3$ be the
closure of the surface it defines, with coordinates $(u : v : x : t)$. The sign changes
$(u, v, x) |-> (-u, -v, -x)$ in *5.13* and $v |-> -v$ in *5.15* and *5.16* bring all four to the form
$ S_g: quad u^3 + v^3 = g(x, t), $
where $g$ is the binary cubic $2x^3 - m x^2 t - a t^3$ (*5.13*), $2x^3 - m x^2 t + a t^3$ (*5.14* and
*5.16*), or $m x^2 t - a t^3$ (*5.15*) (Comp. E). So *5.14* and *5.16* belong to one family of surfaces,
and differ only in the signs required of the solutions.

#thm[Lemma 4.][$S_g$ is smooth if and only if $g$ has no repeated linear factor. The
discriminant of $g$ is $-4a(m^3 + 27a)$ for *5.13*, $4a(m^3 - 27a)$ for *5.14* and *5.16*, and
$4a m^3$ for *5.15*. So the four surfaces are smooth for Diophantus' numbers.]

_Proof._ The partial derivatives in $u$ and $v$ are $3u^2$ and $3v^2$, so a singular point has
$u = v = 0$, and then both partial derivatives of $g$ vanish at $(x : t)$. By Euler's formula
$3g = x thin partial_x g + t thin partial_t g$, this says that $(x : t)$ is a repeated root of $g$.
Conversely, a repeated root gives the singular point $(0 : 0 : x : t)$. #h(1fr) $square$

== The 27 lines

Let $omega$ be a primitive cube root of unity, and write $g = c_0 ell_1 ell_2 ell_3$ with linear
forms $ell_j$ in $x$, $t$ over $overline(QQ)$. Since $u^3 + v^3 = product_(i = 0)^2 (u + omega^i v)$,
$S_g$ contains the nine lines
$ u + omega^i v = 0, quad ell_j (x, t) = 0, $
and the eighteen lines
$ u + omega^i v = lambda_i ell_(sigma(i)) (x, t) quad (i = 0, 1, 2), $
one for each bijection $sigma$ from ${0, 1, 2}$ to ${1, 2, 3}$ and each of the three solutions of
$lambda_0 lambda_1 lambda_2 = c_0$, $sum_i omega^i lambda_i ell_(sigma(i)) = 0$. The three
equations of such a line define a line because $sum_i omega^i (u + omega^i v) = 0$, so that the
second condition makes them dependent; the first makes the product of the right-hand sides equal
to $g$. These are the 27 lines of $S_g$, and all of them are defined over the splitting field $K$
of $(x^2 + x + 1) dot g(x, 1) dot (x^3 - "disc" g)$.

Over $QQ$, what matters is how $"Gal"(K\/QQ)$ permutes the lines. The classes of the 27 lines
span the Picard group of $S$ over $overline(QQ)$, which has rank 7. The Picard rank $rho$ of $S$
over $QQ$ is the rank of its Galois-invariant part, which is spanned by the sums of the Galois
orbits of lines. So $rho$ is the rank of the intersection matrix of the orbit sums.

#thm[Proposition 5.][For Diophantus' numbers, the field $K$, the Galois orbits on the 27 lines,
$rho$, and the lines defined over $QQ$ (in the coordinates of the problem) are:
#align(center, table(
  columns: 5,
  stroke: 0.4pt + luma(170),
  inset: (x: 4pt, y: 2.5pt),
  table.header([], [$[K : QQ]$], [*sizes of the orbits*], [$rho$], [*rational lines*]),
  [*5.13*, *5.14*], [36], [3, 6, 18], [1], [none],
  [*5.15*], [12], [1, 2, 2, 4, 6, 12], [2], [$u = v$, $t = 0$],
  [*5.16*], [12], [1, 2, 2, 4, 6, 12], [2], [$x = 4$, $u = v$],
))
(Comp. E: each line lies on $S$, the 27 are distinct, and each meets exactly ten others.)]

In *5.13* and *5.14* the three lines in the plane $u + v = 0$ form one orbit, the six lines in the
planes $u + omega v = 0$ and $u + omega^2 v = 0$ a second, and the remaining eighteen the third.
Each orbit sum is a multiple of the class of a plane section, which is why $rho = 1$.

The rational line of *5.15* lies at infinity, so it gives no solutions. The line of *5.16* comes
from the root $x = 4$ of $2x^3 - 9x^2 + 16 = (x - 4)(2x^2 - x - 4)$. On it every $u$ gives a
solution with the cube 64: $y = 64 - u^3$ and $z = 64 + u^3$, so that
$y + z = 128 = 9 dot 16 - 16$. For $0 < u < 4$ these are positive solutions, simpler than
Diophantus' own.

#thm[Theorem 6.][For Diophantus' numbers, none of the four surfaces is rational over $QQ$. Each
is unirational over $QQ$, and rational over $overline(QQ)$.]

_Proof._ Over $overline(QQ)$ a smooth cubic surface is the plane blown up in six points, hence
rational. Each $S$ has a rational point (Diophantus' solution), so it is unirational over $QQ$
(Segre; for every field, Kollár @kollar-cubic). For the rest we use two facts. First, contracting
a Galois orbit of pairwise disjoint $(-1)$-curves lowers $rho$ by one, so a surface with $rho = 1$
admits no such contraction: it is _$QQ$-minimal_. Second, by Iskovskikh's criterion, a $QQ$-minimal
geometrically rational surface with a rational point is rational over $QQ$ if and only if
$K^2 >= 5$ @iskovskikh-minimal @iskovskikh-factorization. A cubic surface has $K^2 = 3$.

*5.13* and *5.14* have $rho = 1$, so $S$ is $QQ$-minimal with $K^2 = 3$, and it is not rational over
$QQ$. *5.15* and *5.16* have $rho = 2$ and a rational line $E$, which is a $(-1)$-curve defined over
$QQ$. Contracting it gives a del Pezzo surface $X$ of degree 4 with $rho(X) = 1$. So $X$ is
$QQ$-minimal with $K_X^2 = 4$ and a rational point, and it is not rational over $QQ$. Neither is
$S$, which is birational to $X$. #h(1fr) $square$

As a check, the computation finds no Galois-stable set of two or more pairwise skew lines on any
of the four surfaces. Contracting such a set would give a del Pezzo surface of degree at least 5
with a rational point, which is rational.

The result depends on the given numbers. For *5.15* with $m = a = 2$, that is
$u^3 - v^3 = 2x^2 - 2$, the lines are defined over $QQ(omega)$, $rho = 4$, and there is a
Galois-stable set of pairwise skew lines, so that surface is rational over $QQ$ (Comp. E).

== Diophantus' construction

In *5.13* Diophantus takes the sides of the two cubes to be $u = x + alpha$ and $v = x + beta$
with $alpha + beta = m\/3$ (he takes $alpha = 2$, $beta = 1$). Then
$ u^3 + v^3 - 2x^3 = 3(alpha + beta) x^2 + 3(alpha^2 + beta^2) x + alpha^3 + beta^3, $
the terms in $x^2$ agree with $m x^2$, and a linear equation remains:
$ x = (a - alpha^3 - beta^3) / (3(alpha^2 + beta^2)). $
These lines all pass through the point $P_0 = (1 : 1 : 1 : 0)$ at infinity, which lies on $S$, and
they lie in the tangent plane of $S$ at $P_0$, $u + v - 2x = (m\/3) t$ (Comp. E). The tangent
plane meets $S$ in a plane cubic with a double point at $P_0$. Since $P_0$ lies on none of the 27
lines (Comp. E), this cubic is irreducible, and each line through $P_0$ in the plane, other than
the tangents at $P_0$, meets it in exactly one more point: Diophantus' solution. So he
parametrizes the tangent-plane section, a rational curve on $S$. This is the first step of the
classical proof that a cubic surface with a rational point is unirational. He solves *5.14* and *5.16*
in the same way, with $u = x - 2$, $v = x - 1$, and with $u = x - 1$, $v = 2 - x$; there $P_0$ is
$(1 : 1 : 1 : 0)$ and $(1 : -1 : 1 : 0)$.

His _diorismos_ in *5.13* is that the cube of a third of the multiple be less than four times the
given number, $(m\/3)^3 < 4a$ (@co, p. 388). This is exactly the condition for some positive
$alpha$, $beta$ with $alpha + beta = m\/3$ to give $x > 0$. That needs $alpha^3 + beta^3 < a$,
and for a given sum $alpha + beta$ the least value of $alpha^3 + beta^3$ is $(alpha + beta)^3\/4$,
at $alpha = beta$. In *5.14* the same construction gives
$x = (a + alpha^3 + beta^3)\/(3(alpha^2 + beta^2))$, which is always positive, and Diophantus
remarks that no condition is needed there (@co, p. 389).

In *5.15* the point $P_0 = (1 : 1 : 1 : 0)$ lies on the rational line $E$: $u = v$, $t = 0$. The
tangent plane at $P_0$, $u - v = (m\/3) t$, contains $E$, so it cuts $S$ in $E$ and a conic
through $P_0$. Diophantus' lines $u = x + alpha$, $v = x + alpha - m\/3$ (with $alpha = 1$)
parametrize that conic. The planes through $E$ make $S$ a conic bundle, and in *5.15* he works in
one of its fibres.

The Greek books contain the same problem with three numbers. *V.15--17* ask for a cube $s^3$ and
three numbers whose sum is the side $s$, each of which added to the cube, or subtracted from it,
gives a cube. Those are cubic threefolds, unirational but not rational even over $CC$ (@inventory,
Lemma 3.5). With two numbers the variety is a cubic surface, rational over $CC$ but, for
Diophantus' numbers, not over $QQ$.

= Three squares and two squares: *6.18--21* <sec-vi18>

== The threefolds *6.18--20*

*6.18--20* ask for three squares $x^2$, $y^2$, $z^2$ such that their product plus their sum, their
product minus their sum, or their sum minus their product is a square (@co, pp. 408--410):
$ #strong[6.18:] quad w^2 &= x^2 y^2 z^2 + (x^2 + y^2 + z^2), \
  #strong[6.19:] quad w^2 &= x^2 y^2 z^2 - (x^2 + y^2 + z^2), \
  #strong[6.20:] quad w^2 &= (x^2 + y^2 + z^2) - x^2 y^2 z^2. $
Diophantus' answers are $1, 9\/16, 144\/25$ with the square $4225\/400 = (65\/20)^2$ (*6.18*),
$1, 25\/16, 49$ with the remainder $25$ (*6.19*), and $4, 4\/25, 6241\/900$ with the remainder
$149769\/22500 = (387\/150)^2$ (*6.20*). The three are one threefold up to twists. *6.20* is *6.19*
with $w$ replaced by $i w$, and with $zeta = e^(2 pi i\/8)$ the substitution
$(x, y, z, w) |-> (zeta^3 x, zeta^3 y, zeta^3 z, zeta w)$ maps *6.18* to *6.19* (Comp. F).

Let $V$ be any of the three. The right-hand side $f$ has degree 2 in each of $x$, $y$, $z$, so $V$
is the double cover of $PP^1 times PP^1 times PP^1$ branched in a surface of degree $(2, 2, 2)$.
Smooth double covers of this kind form family 3.1 of Mori and Mukai's classification of Fano
threefolds, with $-K^3 = 12$ and $h^(1,2) = 8$. They are unirational, and Hassett and Tschinkel
showed that very general ones are not stably rational (@hassett-tschinkel, §2 and §8). Our branch
surface is not smooth.

#thm[Proposition 7.][(a) The branch surface $f = 0$ of $V$ has exactly four singular points,
all ordinary double points: $(x, y, z) = (0, 0, 0)$, $(0, infinity, infinity)$,
$(infinity, 0, infinity)$ and $(infinity, infinity, 0)$. So $V$ is a Fano threefold with four
nodes.

(b) $V$ is unirational over $QQ$, by a parametrization of degree 2 that contains Diophantus'
solution.

(c) The unramified Brauer group of $V$ is $"Br"(QQ)$, and over $CC$ it is zero. So the
Artin--Mumford obstruction to rationality vanishes.

(d) $V$ is not rational, even over $CC$: its intermediate Jacobian is not a product of Jacobians
of curves.]

_Proof._ (a) is a computation in the eight affine charts of $(PP^1)^3$ (Comp. Sing). In each of
the four charts around the listed points, $f$ is $x^2 y^2 z^2 plus.minus (x^2 + y^2 + z^2)$ up to
signs, with an $A_1$ point at the origin. In the other four, $f$ is
$x^2 y^2 + y^2 z^2 + z^2 x^2 plus.minus 1$ up to signs, which is smooth.

(b) Diophantus first chooses $x$ and $y$ so that the coefficient $A$ of $z^2$ is a square $s^2$.
In *6.18*, $A = x^2 y^2 + 1$ and $1 dot 9\/16 + 1 = (5\/4)^2$. In *6.19*, $A = x^2 y^2 - 1$ and
$25\/16 - 1 = (3\/4)^2$. In *6.20*, $A = 1 - x^2 y^2$ and $1 - 16\/25 = (3\/5)^2$. Then
$w^2 = s^2 z^2 + B$, with $B$ the rest, is a conic in $(z, w)$ with the rational points at
infinity $w = plus.minus s z$, and the lines $w = s z + mu$ through one of them give
$z = (B - mu^2)\/(2 s mu)$. He takes $mu = 1\/4$, $-1\/4$ and $1$, and gets $z = 12\/5$, $7$ and
$79\/30$. For *6.18* the products $r = x y$ with $r^2 + 1$ a square are
$r = (k^2 - 1)\/(2k)$, with $s = (k^2 + 1)\/(2k)$, so
$ (k, x, mu) |-> (x, quad r\/x, quad z = (B - mu^2)\/(2 s mu), quad w = s z + mu) $
is a rational map from $AA^3$ onto a dense subset of $V$. It has degree 2, since $k$ and $-1\/k$
give the same $r$, and Diophantus' solution is $k = 2$, $mu = 1\/4$. *6.19* and *6.20* are the same
with $r = (k^2 + 1)\/(2k)$ and $r = 2k\/(1 + k^2)$ (Comp. F).

(c) Over $(x, y)$, $V$ is the conic bundle $w^2 = A z^2 + B$, with Brauer class
$alpha = (A, B)$ over $QQ(x, y)$. For *6.18* its discriminant consists of four curves of degree
$(1, 1)$, defined over $QQ(i)$: $Gamma_1, Gamma_2: x y = plus.minus i$, where $A = 0$, and
$Gamma_3, Gamma_4: x = plus.minus i y$, where $B = 0$. The residue of $alpha$ is the class of $B$
on $Gamma_1$ and $Gamma_2$ and of $A$ on $Gamma_3$ and $Gamma_4$. On each, this is $x^4 - 1$ or
$y^4 - 1$ up to squares, so the double covers are elliptic curves and the residues are nonzero
over $overline(QQ)$. An unramified class on $V$ comes from a class $beta$ on the base whose residue
on each curve is either zero or that of $alpha$, say that of $alpha$ exactly on a set $J$ of the
$Gamma_j$, and which is unramified elsewhere. At every point of the base, the residues at that
point of the residues of $beta$ must add up to zero. For the residues of $alpha$ these are nonzero
at eight points, $Gamma_1 inter Gamma_3 = {(i, 1), (-i, -1)}$ and so on, each on exactly two of
the curves. Over $FF_2$ the conditions on $J$ leave only $J = emptyset$ and $J = {1, 2, 3, 4}$ (Comp. F). In the first
case $beta$ is unramified on $PP^1 times PP^1$, in the second so is $beta - alpha$, so $beta$ is
constant modulo $alpha$, and $alpha$ vanishes on $V$. The same holds for *6.19* and *6.20*, which
are isomorphic to *6.18* over $overline(QQ)$, with the conic bundles corresponding. This is the
Artin--Mumford method @artin-mumford; see @colliot-skorobogatov for the general form.

(d) This is the method of Clemens and Griffiths @clemens-griffiths, in the form that Beauville
@beauville-prym and Shokurov @shokurov-prym gave it for conic bundles. The statements are cited
from Prokhorov's survey @prokhorov-conic. We work over $CC$ with *6.18*. The twelve points where
two of the $Gamma_j$ meet are the eight points of (c) and four more: $(0, infinity)$ and
$(infinity, 0)$ on $Gamma_1$ and $Gamma_2$, and $(0, 0)$ and $(infinity, infinity)$ on $Gamma_3$
and $Gamma_4$. These four lie under the nodes of $V$. At each of them one of $A$, $B$ has a node
and the other is a unit, so the residues of $alpha$ on the two curves through it are unramified
there. Let $S'$ be the blowup of
$PP^1 times PP^1$ in the four points. The exceptional curves are not in the ramification of
$alpha$, since $A$ and $B$ vanish on them to even order (Comp. F). The ramification divisor of
$alpha$ on $S'$ is therefore $Delta' = Gamma'_1 + Gamma'_2 + Gamma'_3 + Gamma'_4$, the strict
transforms. $Gamma'_1$ and $Gamma'_2$ are disjoint, and so are $Gamma'_3$ and $Gamma'_4$. Each of
$Gamma'_1$, $Gamma'_2$ meets each of $Gamma'_3$, $Gamma'_4$ transversally in two of the eight
points. So $Delta'$ is four smooth rational curves with eight nodes, of arithmetic genus 5, and
$Delta' tilde.op -2 K_(S')$. The residues define a double cover $tilde(Delta)' -> Delta'$. On
$Gamma'_j$ it is branched in the four nodes on that curve, so it is an elliptic curve $E_j$
(with $j$-invariant 1728). This cover satisfies Beauville's conditions. So there is a standard
conic bundle $X' -> S'$ with discriminant $Delta'$ and double cover $tilde(Delta)'$, and it is
birational to $V$, because both have the conic of $alpha$ as generic fibre (@prokhorov-conic,
Prop. 3.10). The intermediate Jacobian of $X'$ is the Prym variety $P$ of
$tilde(Delta)' -> Delta'$, of dimension 4, as a principally polarized abelian variety
(@prokhorov-conic, Thm 7.6).

Every splitting $Delta' = D_1 + D_2$ has $D_1$ and $D_2$ meeting in at least four points
(Comp. F). Shokurov's theorem (@prokhorov-conic, Thm 7.5) then says that $P$ is a Jacobian or a
product of Jacobians only if $Delta'$ is hyperelliptic, trigonal, quasi-trigonal or a plane
quintic. By adjunction the dualizing sheaf of $Delta'$ is the restriction of $-K_(S')$. So the
canonical map of $Delta'$ is the anticanonical map of $S'$, given by the forms of degree
$(2, 2)$ that vanish at the four points, $(x, x y^2, y, x^2 y, x y)$. Since
$A B = x^4 y^2 + x^2 y^4 + x^2 + y^2$, the image is the curve
$ u_0 u_1 = u_4^2, quad u_2 u_3 = u_4^2, quad u_0^2 + u_1^2 + u_2^2 + u_3^2 = 0 $
in $PP^4$. It is a reduced complete intersection of degree 8 and arithmetic genus 5: four conics
with eight nodes (Comp. Sing). So the canonical map is an embedding, and its image is cut out by
quadrics. The canonical image of a trigonal or quasi-trigonal curve has a family of trisecant
lines that fills a surface (@prokhorov-conic, Remark 7.5.1). A trisecant line lies on every quadric
through the curve, so no such family exists here. The canonical map of a hyperelliptic curve has
degree 2, and a plane quintic has genus 6. So $P$ is not a product of Jacobians, and by Clemens
and Griffiths $X'$ is not rational (@prokhorov-conic, Cor. 7.3). Hence neither is $V$, nor *6.19*
and *6.20*, which are isomorphic to it over $overline(QQ)$.
#h(1fr) $square$

The argument does not reach stable rationality. The unramified Brauer group, a stable birational
invariant, vanishes by (c), so _whether $V$ is stably rational is not decided here._ Before the
conic bundle settled the question, the nearest known results were about quartic double solids.
With $X = 1\/x$, $Y = 1\/y$, $Z = 1\/z$ and $W = w X Y Z$, *6.18* becomes
$W^2 = 1 + X^2 Y^2 + Y^2 Z^2 + Z^2 X^2$ (Comp. F). This is a double cover of $PP^3$ branched in
the quartic $T^4 + X^2 Y^2 + Y^2 Z^2 + Z^2 X^2 = 0$, which has three singular points, at the
coordinate points $(1 : 0 : 0 : 0)$, $(0 : 1 : 0 : 0)$ and $(0 : 0 : 1 : 0)$ (Comp. Sing).
Hassett and Tschinkel use this correspondence between quartic double solids with three nodes and
$(2, 2, 2)$ double covers (@hassett-tschinkel, §8). The three singular points here, however, are
of type $A_3$, not nodes, so the results of Cheltsov, Przyjalkowski and Shramov on nodal quartic
double solids @cps do not apply.

== The surface *6.21*

*6.21* asks for two squares $x^2$, $y^2$ such that their sum, added to the square of either of
them, gives a square (@co, pp. 410--411):
$ x^4 + x^2 + y^2 = z^2, quad y^4 + x^2 + y^2 = w^2. $
Diophantus notes that a square plus its side plus $1\/4$ is a square:
$X^2 + X + 1\/4 = (X + 1\/2)^2$. With $X = x^2$, the first condition holds for every $x$ if the
other square is $y^2 = 1\/4$, and only $x^2 + 5\/16 = w^2$ remains, a conic.
With $w = x + 1\/2$ he finds $x = 1\/16$: the squares $1\/256$ and $1\/4$, with $z = 129\/256$ and
$w = 9\/16$.

Let $S$ be the surface these equations define, $c = 1 + lambda^2$, and let $E_lambda$ be the elliptic curve
$Y^2 = X (X + c) (X + c lambda^4)$ over $QQ(lambda)$.

#thm[Proposition 8.][(a) The lines $y = lambda x$ make $S$ birational to the elliptic surface
$E_lambda -> PP^1$. Its singular fibres are of type $I_8$ at $lambda = 0, infinity$, $I_2$ at
$lambda = plus.minus 1$ and $I_2^*$ at $lambda = plus.minus i$, and $chi = 3$. So $S$ has Kodaira
dimension 1, with $p_g = 2$ and $q = 0$: it is not rational, even over $CC$.

(b) Diophantus' conic is a rational curve on $S$ that meets the general fibre in two points, and
it gives points of infinite order on infinitely many fibres. So $S(QQ)$ is Zariski dense.]

_Proof._ (a) Put $y = lambda x$, $z = x z_1$, $w = x w_1$. The equations become
$z_1^2 = x^2 + c$ and $w_1^2 = lambda^4 x^2 + c$, two quadrics in $(x, z_1, w_1)$, whose
intersection is a curve of genus 1. With $m = z_1 - x$ it is the quartic
$Y^2 = lambda^4 (m^2 - c)^2 + 4 c m^2$, $Y = 2 m w_1$, which has the rational point $m = 0$,
$Y = c lambda^2$. The usual change of variables @washington[§2.5] makes it the curve
$E_lambda$ over $QQ(lambda)$ (Comp. F, which also checks the $j$-invariant). The discriminant of
$E_lambda$ is $16 lambda^8 (lambda^2 - 1)^2 (lambda^2 + 1)^8$. Read as a Weierstrass fibration of
degree 3 (coefficients $a_i$ of degree at most $3i$ in $lambda$), the model is minimal at every
place, $lambda = infinity$ included, because the discriminant has valuation less than 12
everywhere. This gives the fibre types (Tate's algorithm: $c_4$ is a unit at $lambda = 0, plus.minus 1,
infinity$, and at $lambda = plus.minus i$ the valuations of $c_4, c_6, Delta$ are $2, 3, 8$). The
Euler numbers add up to $8 + 8 + 2 + 2 + 8 + 8 = 36 = 12 chi$. For a relatively minimal elliptic
surface over $PP^1$ with a section, $K = (chi - 2) F$ with $F$ a fibre @miranda. So $K = F$,
which gives Kodaira dimension 1, $p_g = 2$ and $q = 0$.

(b) On $S$, Diophantus' curve is $y = 1\/2$, $z = x^2 + 1\/2$, $w^2 = x^2 + 5\/16$. Over $lambda$
it gives the points with $x = 1\/(2 lambda)$, which are rational when $4 + 5 lambda^2$ is a
square, that is, for $lambda = 4k\/(5 - k^2)$. So over the $k$-line it is a section $sigma$ of the
pulled-back elliptic surface. His solution is $k = 2$, $lambda = 8$, and his point has infinite
order on that fibre (Comp. F). So $sigma$ has infinite order, and for each $n <= 12$ the section
$n sigma$ meets the zero section in only finitely many points. By Mazur's theorem @mazur, the
torsion points of an elliptic curve over $QQ$ have order at most 12. So for all but finitely many
$k$, the fibre over $lambda(k)$ has a rational point of infinite order, hence infinitely many
rational points, which are dense in it. Since these are infinitely many fibres, $S(QQ)$ is Zariski
dense. #h(1fr) $square$

The closure of $S$ in the weighted projective space $PP(1, 1, 1, 2, 2)$ is a complete intersection
of two quartics, for which adjunction gives $K = cal(O)(1)$, $p_g = 3$ and $K^2 = 4$, as for a
surface of general type. The difference comes from the singular points (Comp. Sing). Four of them
are rational double points of type $A_3$, at $(x : y : t : z : w) = (0 : 1 : 0 : 0 : plus.minus 1)$
and $(1 : 0 : 0 : plus.minus 1 : 0)$, and do not matter. The fifth is the trivial solution
$x = y = z = w = 0$. Its tangent cone $z^2 = x^2 + y^2 = w^2$ is the cone over two conics meeting
in two points, so it is not a rational double point, and resolving it lowers $p_g$ to 2 and $K^2$
to 0.

*6.21* is the first surface found so far in the Arabic books that is not rational over
$overline(QQ)$. It is not of general type, though, and Diophantus solves it as he solves the
rational problems: he finds a rational curve on it.

= Book 4 <sec-b4>

In *4.10--44* the cube is $x^3$ and the square is $y^2$. In the Variety column, "rational" means
rational over $QQ$.

#bk(
  [*4.1*], [two cubes, sum a square], [$x^3 + y^3 = z^2$], [rational surface; $C$ the line, $t = x\/y$], [L1, A],
  [*4.2*], [two cubes, difference a square], [$x^3 - y^3 = z^2$], [rational surface; $t = x\/y$], [L1, A],
  [*4.3*], [two squares, sum a cube], [$x^2 + y^2 = z^3$], [rational surface; $t = x\/y$, $s = y\/z$], [L1, A],
  [*4.4*], [two squares, difference a cube], [$x^2 - y^2 = z^3$], [rational surface; $t = x\/y$], [L1, A],
  [*4.5*], [two squares, product a cube], [$x^2 y^2 = z^3$], [toric surface], [el., A],
  [*4.6*], [a cube and a square, product a square], [$x^3 y^2 = z^2$], [toric surface], [el., A],
  [*4.7*], [a cube and a square, product a cube], [$x^3 y^2 = z^3$], [toric surface], [el., A],
  [*4.8*], [two cubes, product a square (reduced to *4.6*)], [$x^3 y^3 = z^2$], [toric surface], [el., A],
  [*4.9*], [the same, solved directly], [$x^3 y^3 = z^2$], [toric surface], [el., A],
  [*4.9.1*], [a cube divided by a cube is a square], [$x^3 = z^2 y^3$], [toric surface], [el., A],
  [*4.9.2*], [a square divided by a square is a cube], [$x^2 = z^3 y^2$], [toric surface], [el., A],
  [*4.10*], [a cube plus $m$ times the square of its side is a square], [$x^3 + m x^2 = z^2$], [nodal cubic, rational: $x = q^2 - m$, $q = z\/x$], [el., A],
  [*4.11*], [the same, minus], [$x^3 - m x^2 = z^2$], [nodal cubic, rational], [el., A],
  [*4.12*], [a cube plus $m$ times the square of its side is a cube], [$x^3 + m x^2 = z^3$], [rational cubic: $x = m\/(q^3 - 1)$, $q = z\/x$], [el., A],
  [*4.13*], [the same, minus], [$x^3 - m x^2 = z^3$], [rational cubic], [el., A],
  [*4.14*], [a number times $a$ is a cube, times $b$ a square], [$a x = u^3$, $b x = v^2$], [rational curve; $q = v\/u$], [el., A],
  [*4.15*], [times $a$ a cube, times $b$ the square of its side], [$a x = u^3$, $b x = u^2$], [one point: $u = a\/b$, $x = a^2\/b^3$], [el., C],
  [*4.16*], [two numbers times $a$: a cube and its side], [$a x = u^3$, $a y = u$], [rational curve $x = a^2 y^3$], [el., A],
  [*4.17*], [two squares, sides in ratio $m$; times $a$: a cube and its side], [$x = m y$, $a x^2 = u^3$, $a y^2 = u$], [finite: $y^2 = plus.minus m\/a$; rational iff $plus.minus m a$ is a square (_diorismos_: $m a$)], [el., C],
  [*4.18*], [two cubes, sides in ratio $m$; times $a$: a square and its side], [$x = m y$, $a x^3 = v^2$, $a y^3 = v$], [finite: $y^3 = m^3\/a$; rational iff $a$ is a cube (_diorismos_)], [el., C],
  [*4.19*], [a number times $a$, $b$: a cube and its side], [$a x = u^3$, $b x = u$], [finite: $u^2 = a\/b$; _diorismos_ $a b = sq$], [el., C],
  [*4.20*], [a cube times $a$, $b$: a square and its side], [$a x^3 = v^2$, $b x^3 = v$], [finite: $v = a\/b$, $x^3 = a\/b^2$; _diorismos_ $a\/b^2$ a cube], [el., C],
  [*4.21*], [a square times $a$, $b$: a cube and its side], [$a x^2 = u^3$, $b x^2 = u$], [finite: $u^2 = a\/b$, $x^2 = u\/b$; _diorismos_ $a b$ a fourth power], [el., C],
  [*4.22*], [a cube times $a$, $b$: a cube and its side], [$a x^3 = u^3$, $b x^3 = u$], [finite: $u^2 = a\/b$, $x^3 = u\/b$], [el., C],
  [*4.23*], [two squares, the sum of their squares a cube], [$x^4 + y^4 = z^3$], [rational surface; $t = x\/y$, $s = z\/y$], [L1, A],
  [*4.24*], [the same, difference], [$x^4 - y^4 = z^3$], [rational surface; $t = x\/y$], [L1, A],
  [*4.25*], [a cube and a square, the sum of their squares a square], [$x^6 + y^4 = z^2$], [rational surface; $C$: $W^2 = X^2 + 1$, $X = x^3\/y^2$, $W = z\/y^2$], [L1, A],
  [*4.26*], [the same, difference, either way], [(a) $x^6 - y^4 = z^2$; (b) $y^4 - x^6 = z^2$], [rational surfaces; $C$: $W^2 = X^2 - 1$, resp. $W^2 = 1 - X^2$], [L1, A],
  [*4.27*], [the square of the cube plus $m$ times the square is a square], [$x^6 + m y^2 = z^2$], [rational surface; $C$: $W^2 = X^2 + m$, $X = x^3\/y$, $W = z\/y$], [L1, A],
  [*4.28*], [the square of the square plus $m$ times the cube is a square], [$y^4 + m x^3 = z^2$], [rational surface; $C$ the line: $x^3\/y^4 = (r^2 - 1)\/m$, $r = z\/y^2$], [L1, A],
  [*4.29*], [the cube of the cube plus the square of the square is a square], [$x^9 + y^4 = z^2$], [rational surface; $C$ the line: $x^9\/y^4 = r^2 - 1$, $r = z\/y^2$], [L1, A],
  [*4.30*], [the same, cube of the cube minus square of the square], [$x^9 - y^4 = z^2$], [rational surface; $x^9\/y^4 = r^2 + 1$], [L1, A],
  [*4.31*], [the same, the other way], [$y^4 - x^9 = z^2$], [rational surface; $x^9\/y^4 = 1 - r^2$], [L1, A],
  [*4.32*], [the cube of the cube plus $m$ times the product], [$x^9 + m x^3 y^2 = z^2$], [rational surface; $C$ the line, $p = y\/x^3$], [L1, A],
  [*4.33*], [the same, minus; then variations: the square of the square, or the cube of the square, plus $m$ times the product], [$x^9 - m x^3 y^2 = z^2$; $y^4 + m x^3 y^2 = z^2$; $y^6 + m x^3 y^2 = z^2$], [rational surfaces; $C$ a line in each case], [L1, A],
  [*4.34*], [a cube plus and minus a square: squares], [$x^3 + y^2 = z^2$, $x^3 - y^2 = w^2$], [rational surface; $C$: $Z^2 - W^2 = 2$, $Z = z\/y$, $W = w\/y$], [L1, A],
  [*4.35*], [a square plus and minus a cube: squares], [$y^2 + x^3 = z^2$, $y^2 - x^3 = w^2$], [rational surface; $C$: $Z^2 + W^2 = 2$], [L1, A],
  [*4.36*], [a cube plus $m$, minus $n$ times the square of its side: squares], [$x^3 + m x^2 = z^2$, $x^3 - n x^2 = w^2$], [conic $Z^2 - W^2 = m + n$, $Z = z\/x$, $W = w\/x$], [el., A],
  [*4.37*], [the same, plus $m$ and plus $n$], [$x^3 + m x^2 = z^2$, $x^3 + n x^2 = w^2$], [conic $Z^2 - W^2 = m - n$], [el., A],
  [*4.38*], [the same, minus $m$ and minus $n$], [$x^3 - m x^2 = z^2$, $x^3 - n x^2 = w^2$], [conic $Z^2 - W^2 = n - m$], [el., A],
  [*4.39*], [$m$ and $n$ times the square of the side, minus the cube], [$m x^2 - x^3 = z^2$, $n x^2 - x^3 = w^2$], [conic $W^2 - Z^2 = n - m$], [el., A],
  [*4.40*], [the square of the square plus and minus a cube], [$y^4 + x^3 = z^2$, $y^4 - x^3 = w^2$], [rational surface; $C$: $Z^2 + W^2 = 2$, $Z = z\/y^2$, $W = w\/y^2$], [L1, A],
  [*4.41*], [a cube plus and minus the square of the square], [$x^3 + y^4 = z^2$, $x^3 - y^4 = w^2$], [rational surface; $C$: $Z^2 - W^2 = 2$], [L1, A],
  [*4.42*], [the cube of the cube and the square of the square: (a) sum and difference; (b) sum and the reverse difference], [(a) $x^9 + y^4 = z^2$, $x^9 - y^4 = w^2$; (b) $x^9 + y^4 = z^2$, $y^4 - x^9 = w^2$], [rational surfaces; $C$: $Z^2 - W^2 = 2$, resp. $Z^2 + W^2 = 2$], [L1, A],
  [*4.43*], [the cube of the cube plus $m$, minus $n$ times the square of the square], [$x^9 + m y^4 = z^2$, $x^9 - n y^4 = w^2$], [rational surface; $C$: $Z^2 - W^2 = m + n$], [L1, A],
  [*4.44*], [three variants with $m$ and $n$ times the square of the square], [(a) $x^9 + m y^4 = z^2$, $x^9 + n y^4 = w^2$; (b) both minus; (c) $m y^4 - x^9 = z^2$, $n y^4 - x^9 = w^2$], [rational surfaces; $C$: $Z^2 - W^2 = plus.minus (m - n)$], [L1, A],
)

*Remarks.*
- *4.15* and *4.17--22* are determinate. Diophantus' _diorismoi_ are exactly the conditions for
  the nonzero points to be rational (Part C). For *4.17* his condition is that $m a$ is a square,
  which covers the sign $+$.
- In *4.10--13* the curve is a plane cubic with a singular point at the origin, the trivial
  solution. The lines through the origin, $z = q x$, parametrize it. They correspond to
  Diophantus' choice of the side of the square (or cube) as $q$ Things, and Part B prints his
  $q$.
- The conditions of *4.36--39* reduce to $x plus.minus m = sq$, so the curve is a conic in each case.

= Book 5 <sec-b5>

#bk(
  [*5.1*], [the square of the square plus $m$, minus $n$ times a cube: squares], [$y^4 + m x^3 = z^2$, $y^4 - n x^3 = w^2$], [rational surface; $C$: $n Z^2 + m W^2 = m + n$, $Z = z\/y^2$, $W = w\/y^2$], [L1, A],
  [*5.2*], [the same, plus $m$ and plus $n$], [$y^4 + m x^3 = z^2$, $y^4 + n x^3 = w^2$], [rational surface; $C$: $n Z^2 - m W^2 = n - m$], [L1, A],
  [*5.3*], [the same, minus $m$ and minus $n$], [$y^4 - m x^3 = z^2$, $y^4 - n x^3 = w^2$], [rational surface; $C$: $n Z^2 - m W^2 = n - m$], [L1, A],
  [*5.4*], [as *5.1* with the cube of the cube], [$y^4 + m x^9 = z^2$, $y^4 - n x^9 = w^2$], [rational surface; $C$ as *5.1*], [L1, A],
  [*5.5*], [as *5.2* with the cube of the cube], [$y^4 + m x^9 = z^2$, $y^4 + n x^9 = w^2$], [rational surface; $C$ as *5.2*], [L1, A],
  [*5.6*], [as *5.3* with the cube of the cube], [$y^4 - m x^9 = z^2$, $y^4 - n x^9 = w^2$], [rational surface; $C$ as *5.3*], [L1, A],
  [*5.7*], [two numbers with given sum and given sum of cubes], [$x + y = a$, $x^3 + y^3 = b$], [two points: $(x - y)^2 = (4b - a^3)\/(3a)$; rational iff this is a square (_diorismos_)], [el., C],
  [*5.8*], [given difference and difference of cubes], [$x - y = a$, $x^3 - y^3 = b$], [two points: $(x + y)^2 = (4b - a^3)\/(3a)$ (_diorismos_)], [el., C],
  [*5.9*], [divide $a$: sum of cubes $m$ times the square of the difference], [$x + y = a$, $x^3 + y^3 = m (x - y)^2$], [two points: $(x - y)^2 = a^3\/(4m - 3a)$ (_diorismos_)], [el., C],
  [*5.10*], [given difference; difference of cubes $m$ times the square of the sum], [$x - y = a$, $x^3 - y^3 = m (x + y)^2$], [two points: $(x + y)^2 = a^3\/(4m - 3a)$ (_diorismos_)], [el., C],
  [*5.11*], [given difference; sum of cubes $m$ times the sum], [$x - y = a$, $x^3 + y^3 = m (x + y)$], [three points: $x + y = 0$, and $(x + y)^2 = 4m - 3a^2$ (_diorismos_)], [el., C],
  [*5.12*], [divide $a$: difference of cubes $m$ times the difference], [$x + y = a$, $x^3 - y^3 = m (x - y)$], [three points: $x = y$, and $(x - y)^2 = 4m - 3a^2$ (_diorismos_)], [el., C],
  [*5.13*], [a cube plus each of two numbers is a cube; their sum $m$ times the square of the side plus $a$], [$x^3 + y = u^3$, $x^3 + z = v^3$, $y + z = m x^2 + a$], [smooth cubic surface, $rho = 1$: not rational over $QQ$, unirational], [§@sec-cubics, E],
  [*5.14*], [the cube minus each number is a cube; sum $m x^2 - a$], [$x^3 - y = u^3$, $x^3 - z = v^3$, $y + z = m x^2 - a$], [smooth cubic surface, $rho = 1$: as *5.13*], [§@sec-cubics, E],
  [*5.15*], [the cube plus one number and minus the other are cubes; sum $m x^2 - a$], [$x^3 + y = u^3$, $x^3 - z = v^3$, $y + z = m x^2 - a$], [smooth cubic surface with a rational line, $rho = 2$: not rational over $QQ$, unirational], [§@sec-cubics, E],
  [*5.16*], [the cube minus one number, and the other minus the cube, are cubes; sum $m x^2 - a$], [$x^3 - y = u^3$, $z - x^3 = v^3$, $y + z = m x^2 - a$], [as *5.15*; the rational line $x = 4$, $u = v$ gives solutions with the cube 64], [§@sec-cubics, E],
)

*Remarks.* In *5.1--6* the conic $C$ always has the rational point $Z = W = 1$, which is the
trivial solution $x = 0$. In *5.7--12* Diophantus' _diorismoi_ are again exactly the conditions
for the two nontrivial points to be rational. In *5.11* and *5.12* the extra point ($x = -y$, resp.
$x = y$) is a degenerate solution, which the text does not consider.

*5.13--16* define cubic surfaces (§@sec-cubics). Their types are for Diophantus' numbers, and other
given numbers can change them.

= Book 6 <sec-b6>

In *6.1--10* the cube is $x^3$ and the square is $y^2$; in *6.12--16* the two squares are
$x^2 > y^2$. "Rational" means rational over $QQ$. The problems are on @co, pp. 392--413.

#bk(
  [*6.1*], [a cube and a square, sides in ratio $m$; the sum of their squares a square], [$x = m y$, $x^6 + y^4 = z^2$], [rational curve: conic $W^2 = m^6 y^2 + 1$, $W = z\/y^2$], [el., G],
  [*6.2*], [the same, the difference], [$x = m y$, $x^6 - y^4 = z^2$], [rational curve: $W^2 = m^6 y^2 - 1$], [el., G],
  [*6.3*], [the same, the other difference], [$x = m y$, $y^4 - x^6 = z^2$], [rational curve: $W^2 = 1 - m^6 y^2$], [el., G],
  [*6.4*], [sides in ratio $m$; the square of the cube plus their product a square], [$x = m y$, $x^6 + x^3 y^2 = z^2$], [rational curve: $W^2 = m^6 y^2 + m^3 y$], [el., G],
  [*6.5*], [equal sides; their product plus the square of the square], [$x = y$, $x^5 + x^4 = z^2$], [rational curve: $W^2 = x + 1$, $W = z\/x^2$], [el., G],
  [*6.6*], [equal sides; the product minus the square of the cube], [$x = y$, $x^5 - x^6 = z^2$], [rational curve: $W^2 = x - x^2$], [el., G],
  [*6.7*], [equal sides; the product minus the square of the square], [$x = y$, $x^5 - x^4 = z^2$], [rational curve: $W^2 = x - 1$], [el., G],
  [*6.8*], [their product plus its side a square], [$x^3 y^2 = s^2$, $s^2 + s = t^2$], [rational surface: $x = u^2$, $y = s\/u^3$, conic $s^2 + s = t^2$], [el., G],
  [*6.9*], [the product minus its side], [$x^3 y^2 = s^2$, $s^2 - s = t^2$], [as *6.8*], [el., G],
  [*6.10*], [the side minus the product], [$x^3 y^2 = s^2$, $s - s^2 = t^2$], [as *6.8*], [el., G],
  [*6.11*], [a cube plus its square a square], [$x^6 + x^3 = s^2$], [elliptic curve $Y^2 = u^3 + 1$, rank 0 (§@sec-curves)], [§@sec-curves, D],
  [*6.12*], [two squares; the greater divided by the smaller, added to either, a square], [$x^2 + x^2\/y^2 = z^2$, $y^2 + x^2\/y^2 = w^2$], [rational surface: $y^2 + 1 = (y z\/x)^2$, then a conic in $x$], [el., G],
  [*6.13*], [the quotient subtracted from either], [$x^2 - x^2\/y^2 = z^2$, $y^2 - x^2\/y^2 = w^2$], [rational surface: $y^2 - 1 = sq$], [el., G],
  [*6.14*], [either subtracted from the quotient], [$x^2\/y^2 - x^2 = z^2$, $x^2\/y^2 - y^2 = w^2$], [rational surface: $1 - y^2 = sq$], [el., G],
  [*6.15*], [the difference added to either], [$2x^2 - y^2 = z^2$ (the other condition always holds)], [rational surface; $C$: $2 - Y^2 = Z^2$, $Y = y\/x$], [L1, G],
  [*6.16*], [the difference subtracted from either], [$2y^2 - x^2 = z^2$ (the other always holds)], [rational surface; $C$: $2 - X^2 = Z^2$], [L1, G],
  [*6.17*], [three squares, each the side of the next; sum a square], [$x^2 + x^4 + x^8 = s^2$], [curve of genus 2 (§@sec-curves)], [§@sec-curves, D],
  [*6.18*], [three squares; their product plus their sum a square], [$w^2 = x^2 y^2 z^2 + (x^2 + y^2 + z^2)$], [Fano threefold with four nodes; unirational, not rational (§@sec-vi18)], [§@sec-vi18, F],
  [*6.19*], [the product minus the sum], [$w^2 = x^2 y^2 z^2 - (x^2 + y^2 + z^2)$], [the same up to a twist], [§@sec-vi18, F],
  [*6.20*], [the sum minus the product], [$w^2 = (x^2 + y^2 + z^2) - x^2 y^2 z^2$], [the same up to a twist], [§@sec-vi18, F],
  [*6.21*], [two squares; their sum plus the square of either a square], [$x^4 + x^2 + y^2 = z^2$, $y^4 + x^2 + y^2 = w^2$], [elliptic surface of Kodaira dimension 1; rational points dense (§@sec-vi18)], [§@sec-vi18, F],
  [*6.22*], [two squares; sum a square, product a cube], [$x^2 + y^2 = z^2$, $x^2 y^2 = u^3$], [rational surface; $C$: $X^2 + 1 = Z^2$, $X = x\/y$], [L1, G],
  [*6.23*], [two squares; $a^2$ divided by each, the sum a square; the sum of all three a square], [$a^2\/x^2 + a^2\/y^2 = z^2$, $x^2 + y^2 + a^2 = w^2$], [rational surface: $x^2 + y^2 = s^2$, $s^2 + a^2 = w^2$, $s = x y z\/a$], [el., G],
)

*Remarks.*
- In *6.1--7* the ratio of the sides leaves one unknown, so each problem is a curve: a conic in
  $y$ (or $x$) and $W = z\/y^2$ with a rational point. Diophantus' ratios are $m = 2$ in *6.1--3*
  and $m = 5$ in *6.4*.
- In *6.8--10* "its side" requires the product $x^3 y^2$ to be a square, which makes the side of
  the cube a square, $x = u^2$. Then $s = u^3 y$ is free, and the condition is a conic in
  $(s, t)$. Diophantus takes the cube 64 in all three.
- In *6.12--14* the first condition involves only the smaller square, so the surface is a conic
  bundle over a rational curve, with a section. In *6.13* Diophantus first divides the smaller
  square by the greater, notices this, and solves the problem again as stated (@co,
  pp. 403--404). Both solutions are in Part G.
- In *6.15* and *6.16* one of the two conditions holds for all squares, $y^2 + (x^2 - y^2) = x^2$
  and $x^2 - (x^2 - y^2) = y^2$, so a single quadric cone remains.
- *6.22* has two solutions in the text, $(16\/9, 256\/81)$ and $(1\/36, 4\/81)$. In *6.23* the given
  square is $a^2 = 9$.

= Book 7 <sec-b7>

The problems are on @co, pp. 415--434.

#bk(
  [*7.1*], [three cubes, sides in ratio $m$ and $m$; product a square], [$x = m y$, $y = m z$, $x^3 y^3 z^3 = s^2$], [rational curve: $z = q^2\/m$], [el., G],
  [*7.2*], [three cubes that are squares; product a square with a square side], [$x^6 y^6 z^6 = w^4$], [two toric threefolds, $(x y z)^3 = plus.minus w^2$], [el., G],
  [*7.3*], [a square with a square side as a sum of three cubes], [$w^4 = x^3 + y^3 + z^3$], [rational threefold; $C$ a graph (weights 3, 4)], [L1, G],
  [*7.4*], [a cube with a square side as a sum of three squares], [$w^6 = x^2 + y^2 + z^2$], [rational threefold; $C$: $V^2 = X^2 + Y^2 + 1$, $V = w^3\/z$], [L1, G],
  [*7.5*], [a cube with a cubic side, times a cube plus times a square, a square], [$x^9 y^3 + x^9 z^2 = s^2$], [rational threefold: $y^3 + z^2 = x r^2$, $r = s\/x^5$], [el., G],
  [*7.6*], [two squares, sum a square, product $m$ times the sum], [$x^2 + y^2 = z^2$, $x^2 y^2 = m(x^2 + y^2)$], [conic $(c\/x)^2 + (c\/y)^2 = 1$ if $m = c^2$; otherwise no nonzero rational point (_diorismos_ $m = sq$)], [el., G],
  [*7.7*], [a square with a cubic side in three parts, any two adding to a square], [$x + y = p^2$, $y + z = q^2$, $z + x = r^2$, $x + y + z = w^6$], [rational threefold: $p^2 + q^2 + r^2 = 2 w^6$; $C$: $P^2 + Q^2 + 1 = 2 V^2$], [L1, G],
  [*7.8*], [a square with a cubic side plus a number, and plus twice it: squares], [$x^6 + y = z^2$, $x^6 + 2y = w^2$], [rational surface; $C$: $2 Z^2 - 1 = W^2$, $Z = z\/x^3$], [L1, G],
  [*7.9*], [the same, minus], [$x^6 - y = z^2$, $x^6 - 2y = w^2$], [rational surface; $C$: $2 Z^2 - 1 = W^2$], [L1, G],
  [*7.10*], [plus the number and minus it], [$x^6 + y = z^2$, $x^6 - y = w^2$], [rational surface; $C$: $Z^2 + W^2 = 2$], [L1, G],
  [*7.11*], [divide $a^2$ in two: $a^2$ plus one part and minus the other squares], [$x + y = a^2$, $a^2 + x = z^2$, $a^2 - y = w^2$], [conic $z^2 - w^2 = a^2$ ($x = w^2$)], [el., G],
  [*7.12*], [$a^2$ minus either part a square], [$x + y = a^2$, $a^2 - x = z^2$, $a^2 - y = w^2$], [conic $z^2 + w^2 = a^2$], [el., G],
  [*7.13*], [$a^2$ in three parts; $a^2$ plus each a square], [$x + y + z = a^2$, $a^2 + x = p^2$, $a^2 + y = q^2$, $a^2 + z = r^2$], [rational surface: the sphere $p^2 + q^2 + r^2 = 4a^2$], [el., G],
  [*7.14*], [$a^2$ minus each a square], [$x + y + z = a^2$, $a^2 - x = p^2$, ...], [rational surface: $p^2 + q^2 + r^2 = 2a^2$], [el., G],
  [*7.15*], [$a^2$ in four parts; $a^2$ minus two of them and plus the other two squares], [$w + x + y + z = a^2$, $a^2 - w = p^2$, $a^2 - x = q^2$, $a^2 + y = r^2$, $a^2 + z = s^2$], [rational threefold: the quadric $r^2 + s^2 - p^2 - q^2 = a^2$], [el., G],
  [*7.16*], [three squares in proportion; the differences squares], [$x z = y^2$, $y^2 - x^2 = p^2$, $z^2 - y^2 = q^2$], [reducible: the second condition follows from the first, $q = plus.minus y p\/x$; rational components], [el., G],
  [*7.17*], [four squares in proportion; sum a square], [$w z = x y$, $w^2 + x^2 + y^2 + z^2 = s^2$], [rational threefold: the cone over a quartic del Pezzo surface with four nodes], [L1, G, Sing],
  [*7.18*], [four squares in proportion; the three differences squares], [$w z = x y$, $x^2 - w^2 = p^2$, $y^2 - x^2 = q^2$, $z^2 - y^2 = r^2$], [reducible: the third condition follows from the first, $r = plus.minus y p\/w$; rational components], [el., G],
)

*Remarks.*
- *7.1--5* and *7.7* are about powers whose sides are powers, as "a square with a cubic side",
  which makes the exponents grow ($w^6$, $x^9$). The equations stay weighted homogeneous or
  linear in one unknown, and the varieties are rational. In *7.8--10* Diophantus fixes the square
  to be $64 = (2^3)^2$; Part G parametrizes the general problem.
- In *7.4* the three parts in the text are wrong by a factor $49\/9$ (@co, p. 418, n. 4); the
  corrected parts are on the variety. In *7.14* the third part should be two units and
  $166\/169$, not eleven (@co, p. 429, n. 20).
- After *7.11* Diophantus remarks that $a^2$ cannot be divided into two parts such that $a^2$
  plus either part is a square (@co, p. 427). He is right: the two conditions add up to
  $z^2 + w^2 = 3a^2$, and 3 is not a sum of two rational squares (Part G).
- *7.6* is a curve with a _diorismos_. The ratio of the product to the sum is $(x y\/z)^2$, so $m$
  must be a square, as Diophantus says, and for $m = c^2$ the curve is a conic with rational
  points.
- In *7.16* and *7.18* Diophantus observes that, for squares in proportion, one difference being
  a square implies that the other is (@co, pp. 431, 433). In the equations this is the
  reducibility: with $w = c$, $x = d$, $y = b c$, $z = b d$, the differences
  $x^2 - w^2 = d^2 - c^2$ and $z^2 - y^2 = b^2 (d^2 - c^2)$ differ by the square $b^2$.
- *7.17*: on $w z = x y$, a copy of $PP^1 times PP^1$, the sum of the four squares factors as
  $(1 + b^2)(c^2 + d^2)$, so $s^2 = (1 + b^2)(c^2 + d^2)$ is a conic bundle over the $b$-line with
  the section $(c, d) = (1, b)$. The surface has four ordinary double points, over $QQ(i)$ (Comp.
  Sing).
- After *7.15* Diophantus describes the same problem with eight parts, four added and four
  subtracted; that is again a quadric with a rational point, and rational.

= Summary and comparison with the Greek books <sec-summary>

The four books have 103 problems in the numbering used here: 46 in Book 4 (with *4.9.1* and
*4.9.2*), 16 in Book 5, 23 in Book 6 and 18 in Book 7. By type:

#align(center, table(
  columns: (auto, auto, auto, auto, auto, auto),
  stroke: 0.4pt + luma(170),
  inset: (x: 5pt, y: 2.5pt),
  align: (left, center, center, center, center, center),
  table.header([*Type*], [*4*], [*5*], [*6*], [*7*], [*All*]),
  [finite set (determinate problem)], [7], [6], [], [], [13],
  [rational curve], [10], [], [7], [4], [21],
  [rational surface], [29], [6], [10], [6], [51],
  [rational threefold], [], [], [], [8], [8],
  [smooth cubic surface, not rational over $QQ$ (§@sec-cubics)], [], [4], [], [], [4],
  [elliptic curve of rank 0, curve of genus 2 (§@sec-curves)], [], [], [2], [], [2],
  [Fano threefold with four nodes, not rational (§@sec-vi18)], [], [], [3], [], [3],
  [elliptic surface of Kodaira dimension 1 (§@sec-vi18)], [], [], [1], [], [1],
  table.hline(stroke: 0.6pt),
  [total], [46], [16], [23], [18], [103],
))

"Rational" means rational over $QQ$. Three of these varieties are reducible (*7.2*, *7.16*,
*7.18*), and then each component is rational; *7.6* needs its _diorismos_. The toric surfaces of
*4.5--9.2* are counted as rational surfaces. The lemma of §@sec-lemma gives 38 of the 80 rational
varieties, and most of the others are conics, quadrics with a rational point, or conic bundles
with a section.

So 93 of the 103 problems are elementary in the sense of this note, and only six, *6.11*, *6.17*,
*6.18--20* and *6.21*, define varieties that are not rational over $overline(QQ)$. In every exception Diophantus finds his solution on a rational point or a rational
curve that the geometry explains. In *6.11* it is the generator of a group of order 6, the only
positive solution. In *6.17* it is the only nontrivial point. In *5.13--16* it is the
tangent-plane section, in *6.18--20* a unirational parametrization, and in *6.21* a rational curve
that meets the elliptic fibres in points of infinite order.

== The Greek books

The companion inventory @inventory classifies the 200 problems, lemmas and corollaries of the six
Greek books. Of these, 46 define varieties that are not rational over $overline(QQ)$: seven curves
of genus one (*IV.24*, *VI.6--11*), twelve K3 surfaces, four elliptic surfaces of Kodaira
dimension 1, a surface of general type, an elliptic ruled surface, three cubic threefolds, twelve
Calabi--Yau threefolds, the Kummer threefold of *V.7* with its lemma and its quotient *V.8*, two
threefolds of general type, and a Calabi--Yau fourfold. In the Arabic books there are no K3
surfaces, no Calabi--Yau varieties and nothing of general type. The first reading is confirmed:
the Arabic books are of a much simpler geometric type. The one point where they go beyond the
Greek books is *6.17*: the inventory of the Greek books contains no curve of genus 2 or more.

The reason is visible in the equations. Most Arabic problems are about powers of one or two
unknowns, as a cube and a square, or a square with a cubic side, and their equations are weighted
homogeneous; the lemma reduces them to a line or a conic. Many Greek problems impose several
conditions on symmetric expressions in three or four numbers, and each condition of the form
"is a square" doubles the cover. Where the Arabic books have a problem of the Greek kind, the type
rises with the number of conditions:
- *5.13--16* ask for two numbers, each of which added to a cube or subtracted from it gives a cube:
  cubic surfaces. *V.15--17* ask the same for three numbers: cubic threefolds.
- *6.18--20* ask for three squares whose product plus or minus their sum is a square, one
  condition: a double cover of $(PP^1)^3$, a Fano threefold. *V.21--23* ask for three squares such
  that their product plus each of them, minus each, or subtracted from each is a square, three
  conditions: Calabi--Yau threefolds
  birational to $E^3\/(ZZ\/2)^2$ (@inventory, Lemma 3.3).
- *6.21* is a genus-one fibration with $chi = 3$, like *VI.18*, *VI.20*, *VI.21* and *VI.23*.

Over $QQ$ the picture is similar in both. The Greek books have geometrically rational surfaces
that are not rational over $QQ$ (the quartic del Pezzo surfaces *IV.32* and *VI.3--5*, and
*VI.12*, *VI.13*), and the Arabic books have the cubic surfaces *5.13--16*, for Diophantus' numbers.

= Reproducing <sec-repro>

All files named here are in the repository #link("https://github.com/r0xbk/arithmetica")[`github.com/r0xbk/arithmetica`],
and all commands are run from its root. `gp -q -s 1G arithmetica-arabic.gp < /dev/null` (PARI/GP
2.18.1, about ten seconds) runs:
- Part A, the parametrizations of §@sec-lemma for *4.1--14*, *4.16*, *4.23--44* and *5.1--6*. For each,
  the equations hold identically and the inverse recovers the parameters, with the given numbers
  symbolic;
- Part B, Diophantus' answers in Books 4 and 5: each lies on its variety, and the parameters
  that give it are printed;
- Part C, the determinate problems *4.15*, *4.17--22* and *5.7--12*: the eliminants behind the
  _diorismoi_, and Diophantus' answers;
- Part D, the curves of *6.11* and *6.17*: the birational map to $E$, the rank (2-descent) and the
  torsion of $E$; the genus of $C$, the ranks and generators of $E_a$ and $E_b$, Diophantus' point
  on them, and a search for points of small height on $C$;
- Part E, the cubic surfaces *5.13--16*: the elimination and the normal form $u^3 + v^3 = g(x, t)$,
  the discriminants of Lemma 4, Diophantus' answers and his tangent-plane lines, and the 27 lines
  for his numbers. The lines are computed exactly over $K$; each is checked to lie on $S$, and the
  intersection matrix and the permutations of the lines by $"Gal"(K\/QQ)$ give the orbits and $rho$;
- Part F, *6.18--21*: Diophantus' answers and his parametrizations, checked symbolically; the
  isomorphisms between *6.18*, *6.19* and *6.20* and the quartic double solid; the residues of the
  Brauer class of the conic bundle, the eight points where their residues are nonzero, and the
  linear algebra over $FF_2$; the data of the standard model of Proposition 7 (d): the even
  multiplicities at the other four points, the genera of $Delta'$ and $tilde(Delta)'$, the
  $j$-invariants of the $E_j$, the splittings of $Delta'$, and the anticanonical map; for *6.21*, the genus-1 fibration, the Jacobian $E_lambda$, its
  minimal discriminant and $chi = 3$, Diophantus' curve as a bisection, and the infinite order of
  his point on $E_8$;
- Part G, the rest of Book 6 and Book 7: for each of the 35 positive-dimensional problems a
  parametrization that satisfies the equations identically and an inverse, with the given numbers
  symbolic; Diophantus' answers with their parameters; and his remark after *7.11*.

The output is in `results/arithmetica-arabic-gp.txt`, and its last line counts the failures (0).

`Singular -q arithmetica-arabic.sing` (Singular 4.4.1, under a second) computes, with exact
arithmetic, the singular points of the branch surface of *6.18--20* in all eight charts of
$(PP^1)^3$, those of the quartic of the double-solid model, and those of the closure of *6.21* in
$PP(1, 1, 1, 2, 2)$, and those of the quartic del Pezzo surface of *7.17*, with the type of each
(Milnor number and corank, the Hessian, or the tangent cone). It also checks the canonical model of
the discriminant curve $Delta'$ of *6.18--20* (Part 5): dimension, degree, Hilbert polynomial and
radical of the three quadrics, their four components, their eight singular points, and the images
of the four curves $Gamma_j$. The output is in
`results/arithmetica-arabic-sing.txt`.

#bibliography("arithmetica-arabic.bib", title: "References", style: "springer-mathphys")
