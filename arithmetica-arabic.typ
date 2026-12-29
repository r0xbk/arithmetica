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
  #text(size: 10pt)[Books IV--VII, which survive only in Arabic: the equations of every problem and
  the algebro-geometric type of each system]
  #v(1mm)
  #text(size: 9pt)[December 2026 (draft)]
  #v(1mm)
  #text(size: 9pt, style: "italic")[The companion program (PARI/GP) and its output are in the
  repository #link("https://github.com/r0xbk/arithmetica")[`github.com/r0xbk/arithmetica`]
  (§@sec-repro).]
]

#v(3mm)

#note[*Draft.* Done: Books IV and V.1--12, and the curves VI.11 and VI.17. Still to come: V.13--16,
the rest of Books VI and VII, the summary and the comparison with the Greek books (working plan:
`arithmetica-arabic-plan.md`).]

#v(2mm)

Four books of Diophantus' _Arithmetica_ survive only in an Arabic translation, attributed to
Qusṭā ibn Lūqā, in a single manuscript in Mashhad. Fuat Sezgin identified it in 1968, and it was
edited by Sesiano @sesiano and by Rashed @rashed (see @co, §1.4). They come between the Greek Books I--III and the Greek books that Heath numbers IV--VI
@heath. This note goes through all their problems, as the companion note @inventory does for the
six Greek books. Each problem is written as a system of equations, and the variety it defines is
classified.

The question behind the note is whether the Arabic books are of a simpler geometric type than the
Greek ones. For Book IV and V.1--12 the answer is clear. Every problem defines a finite set, a
rational curve or a rational surface, and every positive-dimensional one is rational over $QQ$. One
lemma (§@sec-lemma) does almost all of the work. Book VI contains the first exceptions, two
curves that are not rational (§@sec-curves). In VI.11 Diophantus finds the only positive solution
on an elliptic curve of rank 0. VI.17 is the genus-2 curve $y^2 = x^6 + x^2 + 1$, whose rational
points Wetherell determined @wetherell @flynn-wetherell.

= Conventions <sec-conv>

*Source and numbering.* The problems were read in the English translation of Christianidis and
Oaks @co (pp. 328--434, with commentary pp. 581--664 and a conspectus pp. 812--840), whose
numbering is used. Book IV has 44 problems. After IV.9 two further problems follow with only a
sketch of the method (here IV.9.1 and IV.9.2), and after IV.33 further variations are listed
without solution. IV.26, IV.42 and
IV.44 have several parts. Book V has 16 problems, Book VI 23 and Book VII 18. A problem of the
Greek books is written G IV.$n$ and so on, in Heath's numbering as in @inventory. Christianidis
and Oaks write IV#super[G].$n$.

*Equations.* As in @inventory, the unknowns are the sides: "a cube" is $x^3$, "a square" is
$y^2$, and "$X$ is a square" becomes $X = z^2$ with a new unknown $z$, similarly for cubes. When
the cube and the square are themselves squared or cubed, as in "a cube of the cube and a square of
the square", this gives $x^9$ and $y^4$. Given numbers are parameters $a, b$, and given multiples
are $m, n$. The machine checks keep them symbolic, so they hold for all values. Diophantus' values
and his answer are recorded for every problem where the text gives them.

*Classification.* Varieties are classified over $overline(QQ)$ up to birational equivalence, with
rationality over $QQ$ added where it is decided. Labels: _el._ means immediate from the equations;
_L 2.1_ means by the lemma of §@sec-lemma. _A_, _C_ and _D_ refer to Parts A, C and D of
`arithmetica-arabic.gp` (§@sec-repro): Part A checks a parametrization and its inverse, Part C
the points of a determinate problem, and Part D the curves of §@sec-curves. _Evidence_ is support
that is not a proof, such as a search for points of small height. A _diorismos_ is a condition that Diophantus
states on the given numbers for a solution to exist.

= A lemma on weighted homogeneous equations <sec-lemma>

The problems of Book IV and early Book V are about cubes and squares, such as "two cubes whose
sum is a square" ($x^3 + y^3 = z^2$). Their equations are homogeneous for suitable positive
weights of the unknowns: $(2, 2, 3)$ for $x^3 + y^3 = z^2$, or $(4, 9, 18)$ for
$x^9 + y^4 = z^2$.

#thm[Lemma 2.1.][Let $S subset AA^n$ be an irreducible variety over a field $k$, not contained in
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

*Diophantus' choices.* In IV.1 Diophantus takes the side of the smaller cube to be one Thing, the
side of the greater two Things, and the side of the square six Things. These are the parameter
values $t = 2$ and $s = 6$, and he obtains the point $(x, y, z) = (8, 4, 24)$: the cubes are 512
and 64. Part B of `arithmetica-arabic.gp` lists the parameters of every answer in Books IV and V.
Whether, problem by problem, his construction _is_ the parametrization of the lemma is a question
of method, not of classification, and is left aside here.

= Two curves in Book VI <sec-curves>

#thm[Proposition 3.1 (VI.11).][VI.11 asks for a cube $c = x^3$ such that $c + c^2$ is a square:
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

#thm[Proposition 3.2 (VI.17).][VI.17 asks for three squares, each the side of the next, with a square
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
Flynn and Wetherell, who cite the problem as VI.17 of Sesiano's edition, the numbering used here.

Diophantus takes the side of the sum to be $x^4 + 1\/2$. Then
$x^8 + x^4 + 1\/4 = x^8 + x^4 + x^2$ gives $x^2 = 1\/4$. On $E_a$ his point is $(1\/4, 9\/8)$,
$-2$ times the generator, and on $E_b$ it is $(4, 9)$, $-3$ times the generator. A search for
points of small height on $C$ finds nothing else (Comp. D, Evidence), as it must.

= Book IV <sec-b4>

In IV.10--44 the cube is $x^3$ and the square is $y^2$. In the Variety column, "rational" means
rational over $QQ$.

#bk(
  [IV.1], [two cubes, sum a square], [$x^3 + y^3 = z^2$], [rational surface; $C$ the line, $t = x\/y$], [L 2.1, A],
  [IV.2], [two cubes, difference a square], [$x^3 - y^3 = z^2$], [rational surface; $t = x\/y$], [L 2.1, A],
  [IV.3], [two squares, sum a cube], [$x^2 + y^2 = z^3$], [rational surface; $t = x\/y$, $s = y\/z$], [L 2.1, A],
  [IV.4], [two squares, difference a cube], [$x^2 - y^2 = z^3$], [rational surface; $t = x\/y$], [L 2.1, A],
  [IV.5], [two squares, product a cube], [$x^2 y^2 = z^3$], [toric surface], [el., A],
  [IV.6], [a cube and a square, product a square], [$x^3 y^2 = z^2$], [toric surface], [el., A],
  [IV.7], [a cube and a square, product a cube], [$x^3 y^2 = z^3$], [toric surface], [el., A],
  [IV.8], [two cubes, product a square (reduced to IV.6)], [$x^3 y^3 = z^2$], [toric surface], [el., A],
  [IV.9], [the same, solved directly], [$x^3 y^3 = z^2$], [toric surface], [el., A],
  [IV.9.1], [a cube divided by a cube is a square], [$x^3 = z^2 y^3$], [toric surface], [el., A],
  [IV.9.2], [a square divided by a square is a cube], [$x^2 = z^3 y^2$], [toric surface], [el., A],
  [IV.10], [a cube plus $m$ times the square of its side is a square], [$x^3 + m x^2 = z^2$], [nodal cubic, rational: $x = q^2 - m$, $q = z\/x$], [el., A],
  [IV.11], [the same, minus], [$x^3 - m x^2 = z^2$], [nodal cubic, rational], [el., A],
  [IV.12], [a cube plus $m$ times the square of its side is a cube], [$x^3 + m x^2 = z^3$], [rational cubic: $x = m\/(q^3 - 1)$, $q = z\/x$], [el., A],
  [IV.13], [the same, minus], [$x^3 - m x^2 = z^3$], [rational cubic], [el., A],
  [IV.14], [a number times $a$ is a cube, times $b$ a square], [$a x = u^3$, $b x = v^2$], [rational curve; $q = v\/u$], [el., A],
  [IV.15], [times $a$ a cube, times $b$ the square of its side], [$a x = u^3$, $b x = u^2$], [one point: $u = a\/b$, $x = a^2\/b^3$], [el., C],
  [IV.16], [two numbers times $a$: a cube and its side], [$a x = u^3$, $a y = u$], [rational curve $x = a^2 y^3$], [el., A],
  [IV.17], [two squares, sides in ratio $m$; times $a$: a cube and its side], [$x = m y$, $a x^2 = u^3$, $a y^2 = u$], [finite: $y^2 = plus.minus m\/a$; rational iff $plus.minus m a$ is a square (_diorismos_: $m a$)], [el., C],
  [IV.18], [two cubes, sides in ratio $m$; times $a$: a square and its side], [$x = m y$, $a x^3 = v^2$, $a y^3 = v$], [finite: $y^3 = m^3\/a$; rational iff $a$ is a cube (_diorismos_)], [el., C],
  [IV.19], [a number times $a$, $b$: a cube and its side], [$a x = u^3$, $b x = u$], [finite: $u^2 = a\/b$; _diorismos_ $a b = sq$], [el., C],
  [IV.20], [a cube times $a$, $b$: a square and its side], [$a x^3 = v^2$, $b x^3 = v$], [finite: $v = a\/b$, $x^3 = a\/b^2$; _diorismos_ $a\/b^2$ a cube], [el., C],
  [IV.21], [a square times $a$, $b$: a cube and its side], [$a x^2 = u^3$, $b x^2 = u$], [finite: $u^2 = a\/b$, $x^2 = u\/b$; _diorismos_ $a b$ a fourth power], [el., C],
  [IV.22], [a cube times $a$, $b$: a cube and its side], [$a x^3 = u^3$, $b x^3 = u$], [finite: $u^2 = a\/b$, $x^3 = u\/b$], [el., C],
  [IV.23], [two squares, the sum of their squares a cube], [$x^4 + y^4 = z^3$], [rational surface; $t = x\/y$, $s = z\/y$], [L 2.1, A],
  [IV.24], [the same, difference], [$x^4 - y^4 = z^3$], [rational surface; $t = x\/y$], [L 2.1, A],
  [IV.25], [a cube and a square, the sum of their squares a square], [$x^6 + y^4 = z^2$], [rational surface; $C$: $W^2 = X^2 + 1$, $X = x^3\/y^2$, $W = z\/y^2$], [L 2.1, A],
  [IV.26], [the same, difference, either way], [(a) $x^6 - y^4 = z^2$; (b) $y^4 - x^6 = z^2$], [rational surfaces; $C$: $W^2 = X^2 - 1$, resp. $W^2 = 1 - X^2$], [L 2.1, A],
  [IV.27], [the square of the cube plus $m$ times the square is a square], [$x^6 + m y^2 = z^2$], [rational surface; $C$: $W^2 = X^2 + m$, $X = x^3\/y$, $W = z\/y$], [L 2.1, A],
  [IV.28], [the square of the square plus $m$ times the cube is a square], [$y^4 + m x^3 = z^2$], [rational surface; $C$ the line: $x^3\/y^4 = (r^2 - 1)\/m$, $r = z\/y^2$], [L 2.1, A],
  [IV.29], [the cube of the cube plus the square of the square is a square], [$x^9 + y^4 = z^2$], [rational surface; $C$ the line: $x^9\/y^4 = r^2 - 1$, $r = z\/y^2$], [L 2.1, A],
  [IV.30], [the same, cube of the cube minus square of the square], [$x^9 - y^4 = z^2$], [rational surface; $x^9\/y^4 = r^2 + 1$], [L 2.1, A],
  [IV.31], [the same, the other way], [$y^4 - x^9 = z^2$], [rational surface; $x^9\/y^4 = 1 - r^2$], [L 2.1, A],
  [IV.32], [the cube of the cube plus $m$ times the product], [$x^9 + m x^3 y^2 = z^2$], [rational surface; $C$ the line, $p = y\/x^3$], [L 2.1, A],
  [IV.33], [the same, minus; then variations: the square of the square, or the cube of the square, plus $m$ times the product], [$x^9 - m x^3 y^2 = z^2$; $y^4 + m x^3 y^2 = z^2$; $y^6 + m x^3 y^2 = z^2$], [rational surfaces; $C$ a line in each case], [L 2.1, A],
  [IV.34], [a cube plus and minus a square: squares], [$x^3 + y^2 = z^2$, $x^3 - y^2 = w^2$], [rational surface; $C$: $Z^2 - W^2 = 2$, $Z = z\/y$, $W = w\/y$], [L 2.1, A],
  [IV.35], [a square plus and minus a cube: squares], [$y^2 + x^3 = z^2$, $y^2 - x^3 = w^2$], [rational surface; $C$: $Z^2 + W^2 = 2$], [L 2.1, A],
  [IV.36], [a cube plus $m$, minus $n$ times the square of its side: squares], [$x^3 + m x^2 = z^2$, $x^3 - n x^2 = w^2$], [conic $Z^2 - W^2 = m + n$, $Z = z\/x$, $W = w\/x$], [el., A],
  [IV.37], [the same, plus $m$ and plus $n$], [$x^3 + m x^2 = z^2$, $x^3 + n x^2 = w^2$], [conic $Z^2 - W^2 = m - n$], [el., A],
  [IV.38], [the same, minus $m$ and minus $n$], [$x^3 - m x^2 = z^2$, $x^3 - n x^2 = w^2$], [conic $Z^2 - W^2 = n - m$], [el., A],
  [IV.39], [$m$ and $n$ times the square of the side, minus the cube], [$m x^2 - x^3 = z^2$, $n x^2 - x^3 = w^2$], [conic $W^2 - Z^2 = n - m$], [el., A],
  [IV.40], [the square of the square plus and minus a cube], [$y^4 + x^3 = z^2$, $y^4 - x^3 = w^2$], [rational surface; $C$: $Z^2 + W^2 = 2$, $Z = z\/y^2$, $W = w\/y^2$], [L 2.1, A],
  [IV.41], [a cube plus and minus the square of the square], [$x^3 + y^4 = z^2$, $x^3 - y^4 = w^2$], [rational surface; $C$: $Z^2 - W^2 = 2$], [L 2.1, A],
  [IV.42], [the cube of the cube and the square of the square: (a) sum and difference; (b) sum and the reverse difference], [(a) $x^9 + y^4 = z^2$, $x^9 - y^4 = w^2$; (b) $x^9 + y^4 = z^2$, $y^4 - x^9 = w^2$], [rational surfaces; $C$: $Z^2 - W^2 = 2$, resp. $Z^2 + W^2 = 2$], [L 2.1, A],
  [IV.43], [the cube of the cube plus $m$, minus $n$ times the square of the square], [$x^9 + m y^4 = z^2$, $x^9 - n y^4 = w^2$], [rational surface; $C$: $Z^2 - W^2 = m + n$], [L 2.1, A],
  [IV.44], [three variants with $m$ and $n$ times the square of the square], [(a) $x^9 + m y^4 = z^2$, $x^9 + n y^4 = w^2$; (b) both minus; (c) $m y^4 - x^9 = z^2$, $n y^4 - x^9 = w^2$], [rational surfaces; $C$: $Z^2 - W^2 = plus.minus (m - n)$], [L 2.1, A],
)

*Remarks.*
- IV.15 and IV.17--22 are determinate. Diophantus' _diorismoi_ are exactly the conditions for
  the nonzero points to be rational (Part C). For IV.17 his condition is that $m a$ is a square,
  which covers the sign $+$.
- In IV.10--13 the curve is a plane cubic with a singular point at the origin, the trivial
  solution. The lines through the origin, $z = q x$, parametrize it. They correspond to
  Diophantus' choice of the side of the square (or cube) as $q$ Things, and Part B prints his
  $q$.
- The conditions of IV.36--39 reduce to $x plus.minus m = sq$, so the curve is a conic in each case.

= Book V, problems 1--12 <sec-b5>

#bk(
  [V.1], [the square of the square plus $m$, minus $n$ times a cube: squares], [$y^4 + m x^3 = z^2$, $y^4 - n x^3 = w^2$], [rational surface; $C$: $n Z^2 + m W^2 = m + n$, $Z = z\/y^2$, $W = w\/y^2$], [L 2.1, A],
  [V.2], [the same, plus $m$ and plus $n$], [$y^4 + m x^3 = z^2$, $y^4 + n x^3 = w^2$], [rational surface; $C$: $n Z^2 - m W^2 = n - m$], [L 2.1, A],
  [V.3], [the same, minus $m$ and minus $n$], [$y^4 - m x^3 = z^2$, $y^4 - n x^3 = w^2$], [rational surface; $C$: $n Z^2 - m W^2 = n - m$], [L 2.1, A],
  [V.4], [as V.1 with the cube of the cube], [$y^4 + m x^9 = z^2$, $y^4 - n x^9 = w^2$], [rational surface; $C$ as V.1], [L 2.1, A],
  [V.5], [as V.2 with the cube of the cube], [$y^4 + m x^9 = z^2$, $y^4 + n x^9 = w^2$], [rational surface; $C$ as V.2], [L 2.1, A],
  [V.6], [as V.3 with the cube of the cube], [$y^4 - m x^9 = z^2$, $y^4 - n x^9 = w^2$], [rational surface; $C$ as V.3], [L 2.1, A],
  [V.7], [two numbers with given sum and given sum of cubes], [$x + y = a$, $x^3 + y^3 = b$], [two points: $(x - y)^2 = (4b - a^3)\/(3a)$; rational iff this is a square (_diorismos_)], [el., C],
  [V.8], [given difference and difference of cubes], [$x - y = a$, $x^3 - y^3 = b$], [two points: $(x + y)^2 = (4b - a^3)\/(3a)$ (_diorismos_)], [el., C],
  [V.9], [divide $a$: sum of cubes $m$ times the square of the difference], [$x + y = a$, $x^3 + y^3 = m (x - y)^2$], [two points: $(x - y)^2 = a^3\/(4m - 3a)$ (_diorismos_)], [el., C],
  [V.10], [given difference; difference of cubes $m$ times the square of the sum], [$x - y = a$, $x^3 - y^3 = m (x + y)^2$], [two points: $(x + y)^2 = a^3\/(4m - 3a)$ (_diorismos_)], [el., C],
  [V.11], [given difference; sum of cubes $m$ times the sum], [$x - y = a$, $x^3 + y^3 = m (x + y)$], [three points: $x + y = 0$, and $(x + y)^2 = 4m - 3a^2$ (_diorismos_)], [el., C],
  [V.12], [divide $a$: difference of cubes $m$ times the difference], [$x + y = a$, $x^3 - y^3 = m (x - y)$], [three points: $x = y$, and $(x - y)^2 = 4m - 3a^2$ (_diorismos_)], [el., C],
)

*Remarks.* In V.1--6 the conic $C$ always has the rational point $Z = W = 1$, which is the
trivial solution $x = 0$. In V.7--12 Diophantus' _diorismoi_ are again exactly the conditions
for the two nontrivial points to be rational. In V.11 and V.12 the extra point ($x = -y$, resp.
$x = y$) is a degenerate solution, which the text does not consider.

V.13--16 define cubic surfaces. They are treated in a section of their own (in preparation).

= Reproducing <sec-repro>

All files named here are in the repository #link("https://github.com/r0xbk/arithmetica")[`github.com/r0xbk/arithmetica`],
and all commands are run from its root. `gp -q -s 1G arithmetica-arabic.gp < /dev/null` (PARI/GP
2.18.1, a second) runs:
- Part A, the parametrizations of §@sec-lemma for IV.1--14, IV.16, IV.23--44 and V.1--6. For each,
  the equations hold identically and the inverse recovers the parameters, with the given numbers
  symbolic;
- Part B, Diophantus' answers in Books IV and V: each lies on its variety, and the parameters
  that give it are printed;
- Part C, the determinate problems IV.15, IV.17--22 and V.7--12: the eliminants behind the
  _diorismoi_, and Diophantus' answers;
- Part D, the curves of VI.11 and VI.17: the birational map to $E$, the rank (2-descent) and the
  torsion of $E$; the genus of $C$, the ranks and generators of $E_a$ and $E_b$, Diophantus' point
  on them, and a search for points of small height on $C$.

The output is in `results/arithmetica-arabic-gp.txt`, and its last line counts the failures (0).

#bibliography("arithmetica-arabic.bib", title: "References", style: "springer-mathphys")
