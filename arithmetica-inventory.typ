#set document(title: [An inventory of the varieties in Diophantus' Arithmetica])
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
    columns: (4.0em, 1fr, 1.25fr, 1.05fr, 5.6em),
    stroke: 0.4pt + luma(170),
    inset: (x: 3pt, y: 2.5pt),
    align: left + top,
    table.header([*No.*], [*Problem*], [*Equations*], [*Variety*], [*Status*]),
    ..rows,
  )
}
#let sq = $square$

#align(center)[
  #text(size: 16pt, weight: "bold")[An inventory of the varieties in Diophantus' _Arithmetica_]
  #v(2mm)
  #text(size: 10pt)[All problems of the six Greek books (Heath/Tannery numbering), their equations,
  and the algebro-geometric type of each system]
  #v(1mm)
  #text(size: 9pt)[December 2026]
  #v(1mm)
  #text(size: 9pt, style: "italic")[The companion programs (Singular and PARI/GP), the certificates
  and all output are in the repository
  #link("https://github.com/r0xbk/arithmetica")[`github.com/r0xbk/arithmetica`] (§@sec-repro).]
]

#v(3mm)

#block(inset: (x: 1.2em))[
  #set text(size: 9.5pt)
  *Abstract.* Each of the 200 problems, lemmas and corollaries of the six Greek books of
  Diophantus' _Arithmetica_ is written as a system of polynomial equations, and the variety it
  defines is classified. Most problems are elementary: points, lines, conics, quadrics. The
  others include twelve quartic del Pezzo surfaces, twelve K3 surfaces, elliptic surfaces of
  Kodaira dimension 1, a surface of general type, smooth cubic threefolds, Calabi--Yau threefolds
  of four kinds, a Kummer threefold and a quotient of it, two threefolds of general type, many
  rational Fano threefolds of degree 8, and a Calabi--Yau fourfold (the Diophantine quadruples of
  IV.20). V.1 and III.17, whose models have the same singularities, turn out to be different
  singular K3 surfaces. Rationality over $QQ$ is decided for the geometrically rational surfaces
  fibred in conics and for several threefolds. Every claim is labelled by how it is established:
  by hand, by an exact computation, or by a computation whose certificate is checked by an
  independent program.
]

#v(2mm)

This note goes through every problem of Books I--VI of the _Arithmetica_ (the six books that
survive in Greek), including the lemmas and corollaries, in the numbering of Heath @heath, which
follows Tannery @tannery. For each problem it writes the problem as a system of equations and says what
the variety is: a point, a line, a conic, a curve of genus one, a del Pezzo, K3 or elliptic
surface, a Fano or Calabi--Yau threefold, and so on. It continues the preprint _Diophantus
revisited_ @preprint, which treated II.20, II.31, III.17, IV.18, IV.32 and V.29. That preprint's
claims that III.17 and IV.18 are K3 surfaces, with singularities $2A_3 + 9A_1$ and $2D_4$, are
confirmed here (Cert. A and Lemma 3.16).

*Summary.* Book I is linear apart from the following. I.27, I.28 and I.30 are genuine
quadratic equations in one unknown. Diophantus writes the two numbers as $a\/2 plus.minus d$
(in I.30 as $d plus.minus a\/2$), where $d^2$ is an expression in the given numbers, and his
_diorismos_ is the condition that this expression be a square. I.26, I.31--38 and the corollaries
to I.34 and I.38 are quadratic too, but one of their roots is the trivial root $0$. I.14 is the
only positive-dimensional nonlinear problem in Book I (a conic). From Book II on, the following
appear (§@sec-high):

- *Del Pezzo surfaces*: twelve problems of degree 4, namely II.20--25, II.30, IV.13, IV.32 and
  VI.3--5, and one of degree 2 (V.29).
- *K3 surfaces*: twelve problems, namely III.14 (a _smooth_ complete intersection of three
  quadrics), III.17, III.18, IV.18, IV.26, IV.27, IV.28, V.1, V.2, VI.17, VI.19 and VI.22.
  III.17 and V.1 have models with the same singularities $2A_3 + 9A_1$, but they are different
  singular K3 surfaces ($rho = 20$), with transcendental lattices
  $chevron.l 2 chevron.r plus.o chevron.l 8 chevron.r$ and $chevron.l 2 chevron.r plus.o chevron.l 4 chevron.r$
  respectively (Computation 3.12).
- *Other surfaces*: four elliptic surfaces of Kodaira dimension 1 (VI.18, VI.20, VI.21, VI.23),
  a surface of general type (VI.24, a sextic with $9A_5$), an elliptic ruled surface (Lemma I to
  VI.12), and rational surfaces whose models have trivial canonical class but a singularity
  that is not a rational double point (II.31; VI.12--15, with a simple elliptic singularity).
- *Threefolds*:
  - smooth cubic threefolds, unirational but not rational (V.15--17);
  - threefolds of general type (V.5, V.6; Computation 3.14);
  - complete intersections of three quadrics in $PP^6$ (II.32--35, III.1--4, III.10--13,
    III.15--16, IV.19, V.27--28), all rational (Lemma 3.2, Computation 3.15); those with isolated
    singularities are Fano threefolds of degree 8 with canonical singularities;
  - IV.7, rational over $QQ(i)$ but not even stably rational over $QQ$ (Lemma 3.8,
    Proposition 3.18);
  - Calabi--Yau threefolds: $E^3 \/ (ZZ\/2)^2$ with $j(E) = 1728$ (V.21--26), a nodal
    $(ZZ\/2)^3$-cover of $(PP^1)^3$ (V.3, V.4), a $(ZZ\/2)^4$-cover of $PP^3$ (IV.16, IV.17), and
    a sextic in $PP(1,1,1,1,2)$ fibred in K3 surfaces (IV.22, IV.23);
  - threefolds of Kodaira dimension 0 that are not Calabi--Yau: the Kummer threefold
    $E^3\/{plus.minus 1}$ (V.7 and Lemma II to V.7), and a quotient of it by $(ZZ\/2)^2$ (V.8).

  Diophantus reduces V.8 to Lemma II of V.7, and geometrically that reduction is this quotient
  map (Lemma 3.4).
- *A fourfold*: IV.20, the Diophantine quadruples, is a Calabi--Yau fourfold, although its
  naive model has $K = cal(O)(1)$. It is fibred in the Calabi--Yau threefolds of V.3 over the first
  number, and in abelian threefolds over the product of the four numbers (Computation 3.13).
- *Rationality over $QQ$* (§@sec-ratq): IV.32 (for Diophantus' value), VI.3--5, VI.12 and VI.13
  are not rational over $QQ$, not even stably rational, while VI.14, VI.15, II.32, II.33 and the
  threefolds and the fourfold of Lemma 3.2 are rational over $QQ$.

There are also two pitfalls. First, the naive projective closure can give a badly wrong
canonical class (III.19, V.7, V.8; §@sec-pitfall). Second, problems that differ only by "added"
versus "subtracted" usually define isomorphic varieties, over $QQ$ or at least over
$overline(QQ)$ (§@sec-twist).

#outline(depth: 2, indent: 1.5em)

= Conventions <sec-conv>

*Numbering.* Heath's numbering is used throughout. Book I has 39 problems, plus corollaries to
I.34 and I.38. Book II has 35 problems; Tannery and Heath consider II.1--7 possibly interpolated.
Book III has 21 problems, of which III.20 repeats II.15 and III.21 repeats II.14. Book IV has 40
problems, with lemmas to IV.34, IV.35 and IV.36. Book V has 30 problems, with Lemmas I and II to
V.7 and a lemma to V.8. Book VI has 24 problems, with Lemmas I and II to VI.12 and a lemma to VI.15. These are the
problem numbers of the preprint as well. The problems were read in Heath's translation @heath, and
in Tannery's Greek and Latin @tannery where Heath's text is in doubt (V.8, §@sec-cy). The OCR
texts of both editions, as distributed by the Internet Archive, are in the folder `sources/` of
the repository.

*Equations.* "$X$ is a square" becomes $X = u^2$ with a new unknown, and similarly for cubes.
Given numbers are kept as parameters $a, b, c$ and given ratios as $m, n, k$; where the geometry
depends on them, Diophantus' own values are used in the machine checks. What is said about
other values is Evidence (see the labels), unless the parameter scales away over
$overline(QQ)$ (Lemma 3.1) or is kept symbolic (IV.32, VI.6--11). Throughout:
- $s = x + y + z$ is the sum of the unknowns;
- a rational right triangle has legs $p, b$ (Heath's "perpendicular" and "base") and hypotenuse
  $h$, area $A = p b\/2$ and perimeter $P = p + b + h$. It is parametrized birationally by
  $p = k(t^2 - 1)$, $b = 2 k t$, $h = k(t^2 + 1)$. Then $A = k^2 t (t^2 - 1)$ and
  $P = 2 k t (t + 1)$. Swapping the legs is $(k, t) |-> (k (t - 1)^2\/2, (t + 1)\/(t - 1))$, so a
  problem about "one of the perpendiculars" gives isomorphic varieties for both choices;
- $sq$ stands for an unspecified square in the problem column.

*Transcription check.* Every row of the Book tables is checked against Diophantus' own numbers.
The data file `arithmetica-inventory-solutions.toml` records, for each problem, the given numbers
and Diophantus' answer as Heath's translation states them, and `arithmetica-inventory-solutions.py`
checks exactly over $QQ$ that they satisfy the system of the problem's row, with rational square
and cube roots (§@sec-repro). They do wherever Heath gives numbers. II.1--5 and the corollaries
to I.34 and I.38 have none, the text of V.19 has a lacuna, and the text of II.18 repeats the
numbers of II.17. Where Diophantus only outlines the computation (V.12--14, V.16, V.20), the
numbers of Heath's notes are used. V.24--26 are checked with the squares of V.21--23, to which
Diophantus reduces them.

_Formalization._ `lean/Arithmetica/Solutions.lean`, written by the same program from the data
file: one theorem per answer (`I_1`, ..., `VI_24`), proved by `norm_num` over $QQ$.

*Classification.* Varieties are classified geometrically, over $overline(QQ)$, up to birational
equivalence unless singularities are listed. Remarks about $QQ$ are added where they matter (a
_diorismos_, a twist, rationality over $QQ$). An equation system that is homogeneous, like III.14, is classified as a
projective variety. Otherwise the projective closure is used, homogenized with $z$ or $t$, or a
better model where the closure is bad (§@sec-pitfall).

*Status labels.*
#table(columns: (auto, 1fr), stroke: none, inset: 2pt,
  [el.], [elementary: immediate from the equations shown (linear, conic, quadric, product, ...).],
  [Comp. X], [computer-assisted proof: exact computation over $QQ$ and number fields (no
    sampling, no reduction mod $p$), in Part X of `arithmetica-inventory.sing` (Singular @singular) or
    Part $n$ of `arithmetica-inventory.gp` (PARI/GP @pari, written G$n$). What is trusted is the
    implementation of Gröbner bases, primary decomposition, `classify.lib` and `bfct`
    (Singular) and of polynomial arithmetic (PARI).],
  [Cert.], [a computation that outputs a certificate, checked by an independent program:
    Bernstein--Sato operators $P(s) F^(s+1) = b(s) F^s$ and elimination certificates
    $g^k m = sum c_j f_j$ from Singular, verified in PARI/gp (`arithmetica-inventory-cert.sing`,
    `arithmetica-inventory-cert.gp`). "Cert. X" marks the singular locus and the singularity
    types of the models of Part X of `arithmetica-inventory.sing`: Singular writes certificates for
    the singular locus, and PARI/gp checks them and classifies every singular point by exact power
    series (`arithmetica-inventory-types.sing`, `arithmetica-inventory-types.gp`; §@sec-repro).],
  [Evidence], [support that is not a proof: a check for sample values of a parameter, or a point
    count. It is never used as a step in a proof.],
  [L 3.n], [proved by hand in §@sec-hand (Lemma 3.n); "C 3.n" is a Computation in §@sec-hand,
    with its argument.],
  [P 3.17, P 3.18], [rationality over $QQ$, summarized in Propositions 3.17 (surfaces) and 3.18
    (IV.7) and proved in three companion notes in the repository: `arithmetica-rationality.typ`,
    `arithmetica-stable-rationality.typ` and `arithmetica-rationality-threefolds.typ`. The proofs
    are by hand, from Iskovskikh's criterion and the Brauer group, with the residues computed
    exactly in the companion `.gp` files.],
  [Pre], [treated in the preprint @preprint (classification as stated there).],
)

Where the explicit algebra of a proof is checked in Lean 4 with Mathlib (folder `lean/` of the
repository), a _Formalization_ paragraph after the proof names the file and the theorems
(§@sec-repro). The formal statements hold over every field, under hypotheses such as
$2 != 0$ or the existence of $i$. The exceptions are the finite computations behind
Computation 3.12: point counts over $FF_5$ and $FF_(11)$, and binary lattices over $ZZ$.
Classifications (K3, Calabi--Yau, $kappa$, singularity types) are not formalized. The
singularity certificates (Cert. A--G and J) are formalized, checked by the Lean kernel
(§@sec-repro).

= Highlights <sec-high>

== Del Pezzo surfaces

Every one of the following is a complete intersection of two quadrics in $PP^4$ whose
singularities are rational double points (Cert. A), hence a del Pezzo surface of degree 4.

#table(columns: (auto, auto, 1fr), stroke: 0.4pt + luma(170), inset: 3pt,
  [*Problem*], [*Singularities*], [*Remark*],
  [II.20, II.21], [smooth], [II.20 in the preprint; II.21 $tilde.equiv$ II.20 over $QQ$],
  [II.22, II.23], [$A_2$], [II.23 $tilde.equiv$ II.22 over $QQ$],
  [II.24, II.25], [$A_1$], [II.25 $tilde.equiv$ II.24 over $QQ$],
  [II.30], [$A_1$], [],
  [IV.13], [$2 A_1$], [],
  [IV.32], [smooth], [preprint; smooth for every $a in.not {0, -1}$ (G3); for $a in.not {0, plus.minus 1}$, rational over $QQ$ iff $a - 1$, $-(a + 1)$ or $a^2 - 1$ is a square, so not for Diophantus' $a = 6$, and otherwise not even stably rational (P 3.17)],
  [VI.3, VI.4, VI.5], [$2A_1$], [one surface over $overline(QQ)$ (scale $z$); rational over $QQ$ iff $a$ (VI.3, VI.5) or $-a$ (VI.4) is a square, so not for Diophantus' values, and otherwise not even stably rational (P 3.17)],
)
V.29, $w^2 = x^4 + y^4 + z^4$, is a smooth del Pezzo surface of degree 2 (preprint; Cert. B).

== K3 surfaces

The models of III.14--V.2 below are complete intersections with $omega = cal(O)$ or double sextic
planes, and their singularities are rational double points, so their minimal resolutions are K3
surfaces (Lemma 3.16). In IV.26--28 one of the two numbers is a root of a quadratic equation
whose coefficients are polynomials in the sides $u, v$ of the two cubes, and the other number is
then determined. The discriminant of that quadratic, a sextic in $u, v$, is the branch curve of the
double plane (Part B). VI.17, VI.19 and VI.22 are elliptic surfaces with a section and
$chi(cal(O)) = 2$.

#table(columns: (auto, 1fr, auto, auto), stroke: 0.4pt + luma(170), inset: 3pt,
  [*Problem*], [*Model*], [*Singularities*], [*Status*],
  [III.14], [$(2,2,2) subset PP^5$], [smooth], [Cert. A, L 3.16],
  [III.17, III.18], [$(2,2,2) subset PP^5$; III.18 $tilde.equiv$ III.17 over $QQ$; $rho = 20$, $T = chevron.l 2 chevron.r plus.o chevron.l 8 chevron.r$], [$2A_3 + 9A_1$], [Cert. A, L 3.16, C 3.12],
  [IV.18], [$(3,2) subset PP^4$], [$2D_4$], [Cert. A, L 3.16],
  [IV.26, IV.27], [double sextic plane; IV.27 $tilde.equiv$ IV.26 over $QQ$], [$9A_2$], [Cert. B, L 3.16],
  [IV.28], [double sextic plane], [$3A_2 + D_4$], [Cert. B, L 3.16],
  [V.1, V.2], [quartic in $PP^3$; one surface over $overline(QQ)$; $rho = 20$, $T = chevron.l 2 chevron.r plus.o chevron.l 4 chevron.r$], [$2A_3 + 9A_1$], [Cert. A, L 3.16, C 3.12],
  [VI.17, VI.19, VI.22], [elliptic, $j = 0$, $chi = 2$], [], [Comp. G1],
)
V.1 and V.2 have the same configuration of singularities as III.17, but they are not
isomorphic to it, not even over $CC$ (Computation 3.12).

== Other surfaces

- *Kodaira dimension 1*: VI.18, VI.20, VI.21, VI.23 are genus-one fibrations over $PP^1$ with a
  section and $chi(cal(O)) = 3$ (Comp. G1).
- *General type*: VI.24 is the sextic $u^6 + (v^3 - v)^2 = (w^3 + w)^2$ with exactly nine $A_5$
  points (Cert. A). Its minimal resolution is minimal of general type, with $K^2 = 24$ and
  $p_g = 10$. Diophantus takes the same side for $b$ and $h$ ($v = w$), which forces
  $u^3 = 2v^2$: his solutions lie on the rational curve $v = w = 2r^3$, $u = 2r^2$ of the surface.
- *Elliptic ruled*: Lemma I to VI.12 is a conic bundle over the genus-one curve
  $sigma^2 = 2t(1 + 2t - t^2)$ (Lemma 3.6).
- *Rational, with $K$-trivial models*: II.31 is a complete intersection of three quadrics in
  $PP^5$, like the K3 surfaces above, but besides six $A_1$ points it has a point of embedding
  dimension 4, which is not a rational double point, and it is rational (preprint; Cert. A).
  VI.12--15 are complete intersections of three quadrics in $PP^5$ with a simple elliptic
  singularity $tilde(E)_7$, and they are rational (C 3.9). Over $QQ$, VI.14 and VI.15 are rational
  and VI.12 and VI.13 are not, not even stably rational (P 3.17).

== Threefolds and fourfolds

#table(columns: (10em, 1fr, auto), stroke: 0.4pt + luma(170), inset: 3pt,
  [*Problems*], [*Type*], [*Status*],
  [V.15, V.16, V.17], [smooth cubic threefolds: unirational over $QQ$, not rational (Clemens--Griffiths @clemens-griffiths)], [L 3.5],
  [V.21--V.26], [Calabi--Yau, birational to $E^3\/(ZZ\/2)^2$ with $j(E) = 1728$ (over $QQ$, $E: y^2 = 2(x^3 plus.minus x)$)], [L 3.3],
  [V.3, V.4], [Calabi--Yau with 24 nodes, $(ZZ\/2)^3$-cover of $(PP^1)^3$], [C 3.7],
  [V.7, Lemma II to V.7], [Kummer threefold $E^3\/{plus.minus 1}$, $E: y^2 = x^3 - x$; $kappa = 0$, $2K = 0$ (for Lemma II, triangles up to a common scaling)], [L 3.4],
  [V.8], [$E^3\/H$, $|H| = 8$, a $(ZZ\/2)^2$-quotient of $E^3\/{plus.minus 1}$; $kappa = 0$], [L 3.4],
  [II.32, II.33], [Fano, $(2,2,2) subset PP^6$, $6$ isolated points of type $c A_2$ (terminal); rational over $QQ$ (it contains planes)], [Cert. C, C 3.15],
  [III.12, III.13, V.27, V.28], [one Fano $(2,2,2)$ over $overline(QQ)$, diagonal, with 24 nodes; rational over $QQ(i)$, resp. $QQ(i, sqrt(a))$ (projection from a line in a fibration in quartic del Pezzo surfaces)], [Cert. C, C 3.15],
  [II.34, II.35, III.1], [rational over $QQ$; their $(2,2,2)$ models have 18 nodes and a point whose tangent cone is the cone over a quartic del Pezzo surface], [L 3.2, Cert. C, D],
  [III.2--4, III.10, III.11, III.15, III.16, IV.6, IV.19, IV.38], [rational over $QQ$], [L 3.2],
  [IV.7], [rational over $QQ(i)$ (isotrivial), but not stably rational over $QQ$], [L 3.8, P 3.18],
  [IV.16, IV.17], [Calabi--Yau, $(2,2,2,2) subset PP^7$, a $(ZZ\/2)^4$-cover of $PP^3$; canonical, singular along a curve], [C 3.11],
  [IV.22, IV.23], [Calabi--Yau, sextic in $PP(1,1,1,1,2)$; canonical, singular along curves; K3-fibred], [C 3.10],
  [V.5, V.6], [general type: $(ZZ\/2)^8$- and $(ZZ\/2)^9$-covers of $(PP^1)^3$; V.5 fibred over $"Km"(E times E)$ in curves of genus 25], [C 3.14],
  [III.19], [fourfold, rational], [L 3.2],
  [IV.20], [Calabi--Yau fourfold (Diophantine quadruples): a $(ZZ\/2)^6$-cover of $(PP^1)^4$, canonical], [C 3.13],
)

= Hand arguments and computations <sec-hand>

== Twists <sec-twist>

#thm[Lemma 3.1.][The following pairs are isomorphic over $QQ$, by changing the sign of the
homogenizing variable, i.e. of all the original unknowns ($x, y, z$, or $p, b, h$): II.20/II.21,
II.22/II.23, II.24/II.25, II.32/II.33, II.34/II.35, III.2/III.3, III.12/III.13, III.17/III.18,
IV.26/IV.27 (with $u, v |-> -u, -v$), VI.12/VI.13 and VI.14/VI.15. Also V.16/V.17, by
$(u, v, w) |-> -(u, v, w)$. Over $overline(QQ)$, moreover:
- III.1 $tilde.equiv$ II.35 ($u |-> i u$);
- III.10 $tilde.equiv$ III.11 $tilde.equiv$ IV.19 $tilde.equiv$ III.15 $tilde.equiv$ III.16
  (scale $t$; for III.15 and III.16 first put $X = x + 1$, resp. $X = x - 1$, and similarly for
  $y, z$, which turns the conditions into $X Y - 1 = sq$ etc.);
- V.1 $tilde.equiv$ V.2, V.27 $tilde.equiv$ V.28, VI.3 $tilde.equiv$ VI.4 $tilde.equiv$ VI.5
  (scale $t$ or $z$ by $sqrt(plus.minus a)$);
- IV.16 $tilde.equiv$ IV.17 ($t |-> -t$, $r |-> i r$ in the model of Computation 3.11);
- III.12 $tilde.equiv$ V.27 (a linear change of coordinates and rescaling, Computation 3.15);
- IV.22 $tilde.equiv$ IV.23 ($t |-> zeta_8 t$ in the model of Computation 3.10);
- V.15 $tilde.equiv$ V.16 ($t |-> i t$).]

_Proof._ Direct substitution. For instance, III.18 reads $x y - x z = u^2$, $x y - y z = v^2$,
$x y - x z - y z = w^2$, and $z |-> -z$ turns it into III.17 with $u, v, w$ permuted. #h(1fr) $square$

_Formalization._ `lean/Arithmetica/Twists.lean` checks each substitution as an equivalence of the
two systems. The pairs over $QQ$ (`II20_iff_II21`, ..., `V16_iff_V17`) and the translations
$X = x plus.minus 1$ (`III15_iff_III10`, `III16_iff_III10`) hold over every commutative ring. The
others hold over every ring containing $i$ (`III1_iff_II35`, `VI5_iff_VI3`, `IV16_iff_IV17`),
over every field containing $i$, resp. $i$ and $zeta_8$ (`V15_iff_V16`, `IV22_iff_IV23`), or over
every field for a nonzero scaling factor (`III10_scale`, `V1_scale`, `V27_scale`, `VI3_scale`).
III.12 $tilde.equiv$ V.27 is `III12_iso_V27` in `X24.lean` (Computation 3.15).

So problems that differ only by "added to" and "subtracted from" usually define the same
variety, up to isomorphism over $QQ$ or over $overline(QQ)$, and there are considerably fewer
distinct varieties than problems. One exception is V.3/V.4: V.4 is V.3 with $a$ replaced by
$-a$, but the parameter does not scale away, and Diophantus' values ($a = 5$ and $a = 6$) give
two members of one family (Computation 3.7).

== Rational threefolds and fourfolds <sec-rational>

#thm[Lemma 3.2.][The following are rational over the field indicated.
+ II.34, II.35 and III.1 over $QQ$.
+ III.2, III.3, III.4 over $QQ$.
+ III.10, III.11, III.15, III.16 and IV.19 over $QQ$, for every nonzero value of the given number.
+ IV.6 and IV.38 over $QQ$.
+ III.19, a fourfold, over $QQ$.]

_Proof._ (a) II.34: $x^2 + s = u^2$ says $s = (u - x)(u + x)$. Put $u - x = alpha$, so
$x = (s\/alpha - alpha)\/2$, and similarly $y, z$ with $beta, gamma$. Then $s = x + y + z$ becomes
$s (2 - 1\/alpha - 1\/beta - 1\/gamma) = -(alpha + beta + gamma)$, so $s$, and with it
everything, is a rational function of $(alpha, beta, gamma)$. II.35 is the same. III.1 says that
the points $(x, u)$, $(y, v)$, $(z, w)$ lie on the circle $X^2 + U^2 = s$. Put $u = lambda x$, so
$s = (1 + lambda^2) x^2$, and let $(y, v)$, $(z, w)$ be the second intersections of the circle with
the lines through $(x, u)$ of slopes $mu$, $nu$: $y = x f(mu)$, $z = x f(nu)$ with
$f(m) = (m^2 - 2 lambda m - 1)\/(1 + m^2)$. Then $s = x + y + z$ gives
$x = (1 + f(mu) + f(nu))\/(1 + lambda^2)$, and the inverse is $lambda = u\/x$,
$mu = (v - u)\/(y - x)$, $nu = (w - u)\/(z - x)$. (This is Diophantus' construction, except that he
gets the second number from the first by exchanging the two squares, and uses II.9 only for the
third. Using II.9 for the second number as well gives the parametrization above.)

(b) III.2: $x = u^2 - s^2$, $y = v^2 - s^2$, $z = w^2 - s^2$, and $s = x + y + z$ is the quadric
$u^2 + v^2 + w^2 = 3 s^2 + s$, which is rational, being a quadric with the smooth rational point
$0$. III.3 and III.4 are the same with signs changed.

(c) For III.10, given $(x, y, u)$ on the rational surface $x y + a = u^2$, the conditions on $z$
are $y z + a = v^2$, $x z + a = w^2$. Eliminating $z$ gives the conic $x (v^2 - a) = y(w^2 - a)$
over the function field of the surface, and then $z = (v^2 - a)\/y$. The conic has the point
$(v, w) = (u + y, u + x)$, which comes from Euler's third number $z = x + y + 2u$ (Heath, p. 160,
note; it is also Diophantus' regular third number in IV.19 and V.3). A conic bundle with a section
over a rational surface is rational. III.11 is the case $-a$, and IV.19 the case $a = 1$. III.15 and
III.16 are the case $a = -1$ in the coordinates $X = x + 1$, resp. $X = x - 1$, etc. (Lemma 3.1).
Geometrically, the regular triples
$x^2 + y^2 + z^2 - 2x y - 2y z - 2z x = 4a$ form a quadric surface in the threefold that is a section of
the conic bundle, and the threefold is birational to the quadric of pairs times $PP^1$. This, the
parametrization, and the reason a section exists (the conic over a pair has class $(a, x y)$, which the
first condition kills) are in `arithmetica-rationality-threefolds.typ`, Theorem 1 and Lemma 1.

(d) IV.6 asks for $x^3 + m^2 = c^3$ and $y^2 + m^2 = d^2$. The first is the surface
$m^2 = c^3 - x^3$, parametrized by $c = lambda x$, $x = (lambda^3 - 1) nu^2$,
$m = (lambda^3 - 1)^2 nu^3$. The second is $(d - y)(d + y) = m^2$, so $d - y = rho$ and
$d + y = m^2 \/ rho$. IV.38 asks for $s x = n(n+1)\/2$, $s y = m^2$, $s z = k^3$, so $x, y, z$ are
determined by $(s, n, m, k)$ subject to $s^2 - m^2 = n(n+1)\/2 + k^3$; put $s - m = lambda$.

(e) III.19 asks for four numbers with $s^2 plus.minus x_i = sq$ for $i = 1, dots, 4$, where
$s = sum x_i$. Write $s^2 + x_i = u_i^2$ and $s^2 - x_i = v_i^2$, so $u_i^2 + v_i^2 = 2 s^2$ and
$x_i = (u_i^2 - v_i^2)\/2$. Parametrize the conic $U^2 + V^2 = 2$ by
$U = (theta^2 + 2 theta - 1)\/(theta^2 + 1)$, $V = (theta^2 - 2 theta - 1)\/(theta^2 + 1)$, so
$U^2 - V^2 = phi(theta) = 8 theta (theta^2 - 1)\/(theta^2 + 1)^2$, and set $u_i = s U(theta_i)$,
$v_i = s V(theta_i)$. Then $x_i = s^2 phi(theta_i)\/2$, and the remaining condition
$s = sum x_i$ gives $s = 2 \/ sum phi(theta_i)$. So $(theta_1, dots, theta_4)$ are rational
coordinates. #h(1fr) $square$

_Formalization._ The parametrizations and their inverses are checked in Lean: they are mutually
inverse bijections between the parameters and the solutions off explicit polynomial loci, over
every field of characteristic not 2 (III.1--4 over every field). Parts (a), (b), (d) and (e) are in
`lean/Arithmetica/RationalThreefolds.lean` (`II34_ratParam`, `II35_ratParam`, `III1_ratParam`,
`III2_ratParam`, `III3_ratParam`, `III4_ratParam`, `IV6_ratParam`, `IV38_ratParam`,
`III19_ratParam`). Part (c) is in `lean/Arithmetica/ConicBundle.lean`: Euler's third number
(`euler_third`) and the conic bundle for every value of the given number (`III10_ratParam`; for
$a = 0$ the variety is reducible and the map covers one component), and III.15, III.16
(`III15_ratParam`, `III16_ratParam`).

The complete-intersection model of III.19 (eight quadrics in $PP^(12)$, a complete intersection
by Cert. G) has $K = cal(O)(3)$, which shows how misleading that model is (§@sec-pitfall).

== Calabi--Yau and Kummer threefolds from elliptic curves <sec-cy>

Let $g(theta) = theta (theta^2 - 1)$, so that $E: y^2 = g(theta)$ has $j = 1728$, and
$g^+(theta) = theta (theta^2 + 1)$. For an elliptic curve $E$, let
$G = {(epsilon_1, epsilon_2, epsilon_3) in {plus.minus 1}^3 : epsilon_1 epsilon_2 epsilon_3 = 1}$
act on $E^3$ by $[epsilon_i]$ on the factors.

#thm[Lemma 3.3 (V.21--V.26).][Over $QQ$, V.21 and V.24 are birational to $E^3\/G$ with
$E: y^2 = 2 g(x)$, and V.22, V.23, V.25 and V.26 are birational to $E^3\/G$ with
$E: y^2 = 2 g^+(x)$. Over $overline(QQ)$ both curves are isomorphic to $y^2 = x^3 - x$. These are
Calabi--Yau threefolds: $G$ preserves the holomorphic 3-form, and $E^3\/G$ has a crepant
resolution with $h^(1,1) = 51$, $h^(2,1) = 3$.]

_Proof._ V.21 asks for three squares $x^2, y^2, z^2$ with $x^2 y^2 z^2 + x^2 = sq$, i.e.
$y^2 z^2 + 1 = sq$, and cyclically. With $X = y z$, $Y = z x$, $Z = x y$ the conditions are
$X^2 + 1 = sq$, $Y^2 + 1 = sq$, $Z^2 + 1 = sq$ and $X Y Z = (x y z)^2 = sq$, and conversely
$x^2 = Y Z\/X$ etc. Each conic $X^2 + 1 = sq$ is parametrized by $X = (m^2 - 1)\/(2m)$, which is
$2 g(m)$ times a square. So the variety is birational to $W^2 = 8 g(m_1) g(m_2) g(m_3)$. Its
function field is generated over $QQ(m_1, m_2, m_3)$ by $y_1 y_2 y_3$, where $y_i^2 = 2 g(m_i)$,
so it is the fixed field of $G$ in $QQ(E^3)$ for $E: y^2 = 2 g(x)$. V.24 ($x^2 y^2 + 1 = sq$)
gives the same equations directly. V.22, V.23, V.25 and V.26 have $X^2 - 1$ or $1 - X^2$,
parametrized by $(m^2 + 1)\/(2m)$ or $2m\/(m^2 + 1)$, which are $2 g^+(m)$ times a square. Over
$overline(QQ)$ the factor $2$ is a square, and $x |-> i x$ takes $y^2 = g^+(x)$ to
$y^2 = -i g(x)$, a twist of $y^2 = g(x)$. The Hodge numbers are those of the classical
$(ZZ\/2)^2$-orbifold of $E^3$ (Vafa--Witten @vafa-witten). #h(1fr) $square$

_Formalization._ `lean/Arithmetica/EllipticModels.lean`: over every field of characteristic not
2, V.21 and V.24 are birational to $W^2 = 8 g(m_1) g(m_2) g(m_3)$, and V.22, V.23, V.25, V.26 to
the same with $g^+$ (`V21_birat`, ..., `V26_birat`). The map $(m_i, y_i) |-> (m_i, y_1 y_2 y_3)$
from $E^3$ lands on this double cover, and its fibres are the orbits of $G$ (`quot3_mem`,
`quot3_fibre`). The substitutions between the curves are `ell_gm_two`, `ell_gp_two`,
`ell_gm_sqrt2` and `ell_gp_i`. That the double cover is $E^3\/G$ as a variety, and the Hodge
numbers, are not formalized.

Over $QQ$ the factor 2 matters: $y^2 = 2(x^3 - x)$ is the curve $y^2 = x^3 - 4x$ of conductor
64, which is not even isogenous to $y^2 = x^3 - x$ (conductor 32).

#thm[Lemma 3.4 (V.7, V.8).][
+ V.7 is birational to the Kummer threefold $E^3\/{plus.minus 1}$ with $E: y^2 = x^3 - x$, and so
  is Lemma II to V.7 once the three triangles are taken up to a common scaling. The Kummer
  threefold has terminal singularities, $2K = 0$, $K != 0$ and $kappa = 0$.
+ V.8 (product of any two $plus.minus$ the sum of the three is a square) is birational to
  $E^3\/H$, where $E$ is the curve $alpha^2 = rho^2 - 1$, $beta^2 = rho^2 + 1$ (again $j = 1728$)
  and $H$ has order 8 and contains $-1$. Here too $kappa = 0$ and $2K = 0$, so V.8 is a
  $(ZZ\/2)^2$-quotient of the threefold of (a).]

_Proof._ (a) V.7 asks for $x_i^2 plus.minus s = sq$ for $i = 1, 2, 3$. As in Lemma 3.2(e),
$(u_i : v_i : x_i)$ lies on $u^2 + v^2 = 2 w^2$, and $u_i^2 - v_i^2 = 2 s$ gives
$2 s = x_i^2 phi(theta_i)$, with $phi(theta) equiv 2 g(theta)$ modulo squares. Putting
$x_i = s xi_i$, this reads $s xi_i^2 phi(theta_i) = 2$, so all $xi_i^2 phi(theta_i)$ are equal,
with $sum xi_i = 1$. Hence $g(theta_1) g(theta_2)$ and $g(theta_1) g(theta_3)$ are squares, and
conversely these two conditions determine $xi_i$ (up to the common sign fixed by $sum xi_i = 1$)
and $s$. The function field $QQ(theta_i, sqrt(g_1 g_2), sqrt(g_1 g_3))$ is the fixed field of
the diagonal $plus.minus 1$ on $E^3$. Lemma II asks for three triangles of equal area. The areas
are $k_i^2 g(t_i)$, so equal areas mean that $g(t_1) g(t_2)$ and $g(t_1) g(t_3)$ are squares,
and then the $k_i$ are determined up to a common factor. So the triples of triangles up to a
common scaling form the same variety (with the scaling, it is that threefold times a line). The
quotient singularities $frac(1,2)(1,1,1)$ are terminal, and $-1$ acts on
$d z_1 and d z_2 and d z_3$ by $-1$.

(b) Write $P_1 = x y$, $P_2 = y z$, $P_3 = z x$, $P_i + s = u_i^2$, $P_i - s = v_i^2$, and
$rho_i = u_i \/ v_i$. Then $P_i \/ s = (rho_i^2 + 1)\/(rho_i^2 - 1) =: 1\/q_i$ and
$v_i^2 = 2s\/(rho_i^2 - 1)$. Given the $q_i$, the system $x y = s\/q_1$, $y z = s\/q_2$,
$z x = s\/q_3$, $x + y + z = s$ has the unique solution $s = (sum q_i)^2 \/ product q_i$,
$x y z = s^2 \/ sum q_i$. The remaining conditions are $2 s (rho_i^2 - 1) = sq$ for each $i$. With
$f = rho^2 - 1$, $g' = rho^2 + 1$ and $s equiv product f_j g'_j$ modulo squares, they become
$f_1 f_2 = sq$, $f_1 f_3 = sq$ and $2 g'_1 g'_2 g'_3 = sq$. Let $D = {alpha^2 = f, beta^2 = g'}$,
a smooth curve of genus 1 with automorphisms $sigma: alpha |-> -alpha$ and
$tau: beta |-> -beta$. The function field above is the fixed field in $overline(QQ)(D^3)$ of
$H = {(sigma^(e) tau^(b_1), sigma^(e) tau^(b_2), sigma^(e) tau^(b_3)) : b_1 + b_2 + b_3 = 0}$,
which has order 8. Each of $sigma, tau$ has four fixed points, and $sigma tau$ has none, so
$sigma tau$ is translation by a 2-torsion point. With the origin at a fixed point of $sigma$ we
get $sigma = [-1]$ and $tau = [-1] + T$, so $(sigma, sigma, sigma) = -1 in H$. The elements of
$H$ with fixed points are $(sigma, sigma, sigma)$, of age $3\/2$, and the three
$(tau, tau, 1)$-type elements, of age $1$. By Reid--Tai @reid @tai the quotient has canonical
singularities, and the $H$-invariant pluricanonical forms are the even powers of
$d z_1 and d z_2 and d z_3$. #h(1fr) $square$

_Formalization._ `lean/Arithmetica/Kummer.lean`: over every field of characteristic not 2, V.7 is
birational to $w_2^2 = g(theta_1) g(theta_2)$, $w_3^2 = g(theta_1) g(theta_3)$ (`V7_birat`), and
Lemma II to V.7 to that variety times a line (`LemII_birat`). For (b), the reduction to the $q_i$
and the unique solution of the linear system are `V8_q` and `V8_unique`. The map from $E^3$ and
its fibres (the orbits of $plus.minus 1$) are `quotK_mem` and `quotK_fibre` in
`EllipticModels.lean`. The singularities, $K$ and $kappa$ are not formalized.

Diophantus solves V.8 by taking three triangles of equal area (Lemma II to V.7) and setting
$P_i = lambda h_i^2$, $s = 4 lambda A$. Geometrically, that construction is the quotient map
$E^3\/{plus.minus 1} --> E^3\/H$ of degree 4. The solutions it produces are exactly those for
which the ratios $P_i \/ P_j$ are squares.

*The sign in V.8.* The OCR of both Heath scans prints only "+" in the statement of V.8. The
Greek text settles it: Tannery's edition @tannery (p. 330) has "ἐάν τε προσλάβῃ τὸν συγκείμενον ἐκ τῶν τριῶν, ἐάν τε λείψῃ" ("whether it takes
in addition the sum of the three, or loses it"), and his Latin (p. 331) reads "Invenire tres
numeros ita ut binorum quorumvis productus, sive plus sive minus summa trium, faciat
quadratum". So V.8 asks for both signs, as V.7 does, and as the solution with
$h_i^2 plus.minus 4 A$ requires. For the record: the "+"-only variant has a $(2,2,2)$-model in
$PP^6$ that is a Fano threefold with 12 nodes and one canonical singular point, whose tangent
cone is the cone over a quartic del Pezzo surface (Cert. C, D; §@sec-fano).

== Cubic threefolds <sec-cubic>

#thm[Lemma 3.5 (V.15--V.17).][V.15 is the cubic threefold
$u^3 + v^3 + w^3 = 3 s^3 + s t^2$ in $PP^4$, V.16 is $u^3 + v^3 + w^3 = 3s^3 - s t^2$ and V.17
is $u^3 + v^3 + w^3 = s t^2 - 3 s^3$ (coordinates $(u : v : w : s : t)$). All three are smooth
and contain the rational point $(1 : -1 : 0 : 0 : 1)$, so they are unirational over $QQ$ (Kollár
@kollar-cubic). They are not rational over $CC$ (Clemens--Griffiths @clemens-griffiths).]

_Proof._ V.15 asks for $s^3 + x = u^3$ etc., so $x = u^3 - s^3$ and $s = x + y + z$ is the
displayed cubic. The partial derivatives in $u, v, w$ force $u = v = w = 0$. Then
$partial_s = -9 s^2 - t^2$ and $partial_t = -2 s t$ force $s = t = 0$. V.16 and V.17 are the
same with signs changed. #h(1fr) $square$

_Formalization._ `lean/Arithmetica/Smoothness.lean`: the three systems are isomorphic to the affine
cubics (`V15_iso`, `V16_iso`, `V17_iso`); in characteristic not 2 or 3 the partial derivatives
vanish only at $0$ (`V15_smooth`, `V16_smooth`, `V17_smooth`), so by Euler's formula
(`euler_V15`) the projective cubics are smooth; and
$(1 : -1 : 0 : 0 : 1)$ lies on all three. The same file checks that V.29, $w^2 = x^4 + y^4 + z^4$,
is smooth in characteristic not 2 (`V29_smooth`). Unirationality and non-rationality are not
formalized.

Over $CC$ they are the only varieties in the inventory that are unirational but not rational.

== An elliptic ruled surface <sec-ruled>

#thm[Lemma 3.6 (Lemma I to VI.12).][The surface of Lemma I to VI.12 is birational over
$QQ(sqrt(-2))$ to $C times PP^1$, where $C: sigma^2 = 2t(1 + 2t - t^2)$ is a curve of genus 1.
So it is an elliptic ruled surface ($kappa = -infinity$, $q = 1$).]

_Proof._ With the triangle parametrization, $b - p = k(1 + 2t - t^2)$, $b = 2 k t$ and
$A + p = (t^2 - 1) k (k t + 1)$. If $b - p$ and $b$ are squares, so is their product
$2 k^2 t (1 + 2t - t^2)$, which gives a point $(t, sigma)$ of $C$. Then $b = 2 k t = sq$ means
$k = 2 t mu^2$, and the third condition becomes the conic
$nu^2 = 2 t (t^2 - 1)(2 t^2 mu^2 + 1)$ over the function field of $C$. Conversely $(t, sigma)$
and a point of the conic give back $k$ and the three squares. The conic has the point
$mu = 1\/(t sqrt(-2))$, $nu = 0$, which is a smooth point, so it is isomorphic to $PP^1$ over
$QQ(sqrt(-2))(t)$ (over $overline(QQ)(C)$ this also follows from Tsen's theorem @tsen). Hence the
surface is birational to $C times PP^1$. The curve $C$ is a smooth plane cubic:
$2t(1 + 2t - t^2)$ has three distinct roots. #h(1fr) $square$

_Formalization._ `lean/Arithmetica/EllipticRuled.lean`: over every field of characteristic not 2
with an element $r$, $r^2 = -2$, the surface is birational to $C times AA^1$ (`LemI_VI12_birat`).
The explicit map uses the lines $nu = lambda(mu - mu_0)$ through the point $(mu_0, 0)$, $mu_0 = 1\/(t r)$,
which give $mu = mu_0 (lambda^2 + c)\/(lambda^2 - c)$ with $c = 4 t^3 (t^2 - 1)$. The map
$(t, sigma) |-> (-2t, 2 sigma)$ takes $C$ to $Y^2 = X^3 + 4X^2 - 4X$, of discriminant $2^(13)$, so
$C$ is an elliptic curve in characteristic not 2 (`C_iso`, `C_disc`, `C_isElliptic`).

== Fano threefolds of degree 8 (Cert. C, D) <sec-fano>

The $(2,2,2)$ complete intersections in $PP^6$ of II.32--35, III.1--4, III.10--13, III.15--16,
IV.19, V.27 and V.28, and of the "+"-only variant of V.8, have the following singularities
(coordinates $(x : y : z : t : u : v : w)$).
- II.32, II.33: six isolated singular points with local equation $v^2 + w^2 + y^2 z + z^3$
  (Cert. C: the quadratic part has corank 2, and the residual cubic has three distinct
  factors; the checker reports this as the function-germ type $D_4$). As $v^2 + w^2$ factors,
  this is a compound Du Val point of type $c A_2$, and an isolated cDV point is terminal.
- III.12, III.13, V.27, V.28: 24 nodes.
- II.34, II.35, III.1: 18 nodes and the point $(0 : 0 : 0 : 1 : 0 : 0 : 0)$ (the trivial
  solution $x = y = z = u = v = w = 0$), of embedding dimension 5. There the initial forms of
  suitable combinations of the equations are a linear form and two quadrics, and their zero set
  $S$ in $PP^5$ is a smooth quartic del Pezzo surface (Cert. D). Since $S$ has codimension 3,
  these forms are a regular sequence, so they cut out the tangent cone, and
  the blow-up $tilde(X)$ of the point has exceptional divisor $E tilde.equiv S$. As $E$ is a smooth
  Cartier divisor, $tilde(X)$ is smooth along $E$. With $K_(tilde(X)) = pi^* K_X + a E$,
  adjunction gives $cal(O)_S (-1) = K_S = (a + 1) E|_E = cal(O)_S (-a - 1)$, so $a = 0$: the
  point is canonical, Gorenstein and not terminal.
- the "+"-only variant of V.8: 12 nodes and the same kind of point.
- III.2--4, III.10, III.11, III.15, III.16, IV.19: singular along curves at infinity. The
  singular locus is exactly the line $t = u = v = w = x + y + z = 0$ for III.2--4, and exactly the
  three conics $t = z = v = w = x y - u^2 = 0$, $t = x = u = w = y z - v^2 = 0$,
  $t = y = u = v = x z - w^2 = 0$ for III.10, III.11, III.15, III.16 and IV.19 (Cert. D). These are
  rational anyway (Lemma 3.2).

In the first four cases the singularities are canonical, so these are Fano threefolds with
canonical Gorenstein singularities ($K = cal(O)(-1)$). All the varieties of this section are
rational: II.34, II.35, III.1 and the last group by Lemma 3.2, and II.32, II.33, III.12, III.13,
V.27, V.28 by Computation 3.15.

== The pitfall of the naive model <sec-pitfall>

For several problems the projective closure is far from a good model. In III.19 (eight
quadrics in $PP^(12)$), V.7 and V.8 (six quadrics in $PP^9$), the closures are complete
intersections (Cert. G), and adjunction gives $K = cal(O)(3)$, $cal(O)(2)$ and $cal(O)(2)$
respectively. In fact the first variety is rational, the second is a Kummer threefold, and the
third has Kodaira dimension 0. In V.3 and V.4 the closure in $PP^9$ (coordinates
$x, y, z, r, q, o, u, v, w, t$ as in Computation 3.7) is a complete intersection, singular along
the Veronese surface $t = r = q = o = 0$,
$(x, y, z, u, v, w) = (alpha^2, beta^2, gamma^2, alpha beta, beta gamma, -gamma alpha)$ at
infinity. So it is not normal, by Serre's criterion (Cert. G).
In IV.20 (six quadrics in $PP^(10)$) adjunction gives $K = cal(O)(1)$, but the variety is a
Calabi--Yau fourfold (Computation 3.13).
For this reason V.3--V.8, IV.20 and IV.22--23 are classified on cover models.

_Formalization._ `misses` in `lean/Arithmetica/Cert/Models/V3_naive.lean`, and in the files of
the other naive models, gives the linear space that the closure misses. The dimension, and so the
complete intersection, follow from it on paper. In the files of V.3, V.4 and IV.20,
`sing_surface` shows that the singular locus contains the Veronese surface, and `pt_inj` that
the surface is a copy of $PP^2$ (§@sec-repro). Adjunction and Serre's criterion are not
formalized.

== Computations with arguments <sec-comps>

*Computation 3.7 (V.3, V.4).* V.3 asks that $x + a$, $y + a$, $z + a$ and $x y + a$, $y z + a$,
$z x + a$ be squares ($a = 5$). Put $x = r^2 - a$ etc. Then the variety is
$u^2 = F(r, q)$, $v^2 = F(q, o)$, $w^2 = F(o, r)$ with $F(r, q) = (r^2 - a)(q^2 - a) + a$: a
$(ZZ\/2)^3$-cover $Y$ of $(PP^1)^3$ (coordinates $r, q, o$) branched along three divisors $B_i$
of tridegree $(2,2,0)$, $(0,2,2)$ and $(2,0,2)$. Each is the pull-back of a smooth $(2,2)$-curve
(of genus 1) on a product of two of the factors. With $L_i = B_i\/2$ this gives
$K_Y = pi^*(K + sum L_i) = pi^*(cal(O)(-2,-2,-2) + cal(O)(2,2,2)) = 0$, and
$pi_* cal(O)_Y = xor.big_S cal(O)(-L_S)$, with $L_S = sum_(i in S) L_i$ for
$S subset {1, 2, 3}$, gives $h^1(cal(O)_Y) = h^2(cal(O)_Y) = 0$ by Künneth. In all
eight charts the singular locus is finite and every singular point is a node, and there are $24$
nodes in all (Cert. E, for $a = 5$, and for V.4 with $a = 6$). The certificate works stratum by
stratum: each coordinate of $(PP^1)^3$ finite or at infinity. By the shape of the Jacobian matrix,
at least two of $u, v, w$ vanish at a singular point, and the three cases are certified
separately. The nodes lie over the points where two branch divisors are tangent, e.g.
$(r, q, o) = (0, plus.minus sqrt(a+1), 0)$. There, with $q = plus.minus sqrt(a + 1) + epsilon$
and a constant $c != 0$, the cover is locally $u^2 = r^2 - c epsilon$, $v^2 = o^2 - c epsilon$,
and eliminating $epsilon$ gives the node $u^2 - r^2 = v^2 - o^2$. So V.3 and V.4 are nodal Calabi--Yau
threefolds. _Evidence:_ the same holds for $a = 2$ (Cert. E), so presumably for all but finitely
many $a$. Scaling does not remove the parameter. Whether the family in $c = 1\/a$ is isotrivial
is not decided.

_Formalization._ `lean/Arithmetica/Identities.lean`: the substitution (`V3_subst`), the symmetry
$F(r, q) = F(q, r)$ (`F3_symm`) and $F(r, q) - F(o, q) = (r^2 - o^2)(q^2 - a)$ (`F3_sub`). So
$u^2 - v^2 = (r^2 - o^2)(q^2 - a)$ holds exactly, and $q^2 - a = 1$ at the point
$(0, plus.minus sqrt(a + 1), 0)$, where $u = v = 0$ (`V3_node_point`). This gives the node
without the expansion in $epsilon$. The elimination of $epsilon$ itself is `V3_node_local`. The
singular points of the eight charts (Cert. E) are formalized as well, for $a = 5$ and $a = 2$, and
for V.4 with $a = 6$. `sing_iff` in `lean/Arithmetica/Cert/Models/V3_a5_chart_000.lean` and in the
other chart files gives them as grids, 24 points in all (§@sec-repro).

#thm[Lemma 3.8 (IV.7).][IV.7, $x^3 + m^2 = d^2$ and $y^2 + m^2 = c^3$, is rational over
$overline(QQ)$.]

_Proof._ Over the $m$-line this is the fibre product of the isotrivial rational elliptic surfaces
$d^2 = x^3 + m^2$ and $y^2 = c^3 - m^2$. After the base change $m = nu^3$, put $X = x\/nu^2$,
$D = d\/nu^3$, $C = c\/nu^2$, $Y = y\/nu^3$. Then $D^2 = X^3 + 1$ and $Y^2 = C^3 - 1$ are constant curves
$E_0, E'_0$ with $j = 0$, and IV.7 is $(E_0 times E'_0 times PP^1_nu)\/(ZZ\/3)$. Here
$nu |-> omega nu$ ($omega^3 = 1$) acts by $X |-> omega X$, $C |-> omega C$, fixing $D$ and $Y$ (as
$omega^(-2) = omega$). The action on $E_0 times E'_0$ is faithful, so by Hilbert 90 there is a function
$f$ on it with $f |-> omega f$. Then $nu\/f$ is invariant, and the function field of IV.7 is $L_0(nu\/f)$,
with $L_0$ the function field of $S = (E_0 times E'_0)\/(ZZ\/3)$. It remains to show that $S$ is rational.
The invariant differentials $d X\/D$ and $d C\/Y$ are both multiplied by $omega$, so $S$ has no
holomorphic 1-forms ($q = 0$). The 2-form $d X\/D and d C\/Y$ is multiplied by $omega^2$, but its cube
is invariant and nowhere zero, so $3 K_S tilde 0$. The group has $3 dot 3 = 9$ fixed points, each of
type $frac(1,3)(1,1)$. On the minimal resolution $tilde(S)$ each is replaced by a $(-3)$-curve $C_i$ with
discrepancy $-1\/3$. So $3 K_(tilde(S)) tilde -sum C_i$, which is anti-effective and nonzero, and no
multiple of $K_(tilde(S))$ is effective: $kappa(tilde(S)) = -infinity$. With $q = 0$, Castelnuovo's
criterion (@beauville, Thm. V.1) makes $tilde(S)$ rational. (With the action $(rho, rho^(-1))$ instead, $S$ would be a K3
surface; the signs above matter.) #h(1fr) $square$

Over $QQ$, IV.7 is not even stably rational (Proposition 3.18). Over $QQ(i)$ it is rational, by
an elementary map. With $r = x\/c$, $D = d\/m$, $Y = y\/m$ and $w = m\/c$, IV.7 is birational over
$QQ$ to $S times AA^1$, where $S$ is the surface $D^2 - 1 = r^3 (Y^2 + 1)$; the inverse is
$c = (Y^2 + 1) w^2$, $m = (Y^2 + 1) w^3$, $x = r c$, $y = Y m$, $d = D m$. Over the line with coordinate $r$, $S$
is a conic bundle with the section $(D, Y) = (1, i)$, so the lines through that section make $S$
rational over $QQ(i)$.

_Formalization._ The map to $S times AA^1$, its inverse and the parametrization of $S$ by the
lines through the section are checked over every field of characteristic not 2 containing $i$
(`IV7_ratParam` in `lean/Arithmetica/Parametrizations.lean`). This proves the lemma without
Castelnuovo's criterion.

*Computation 3.9 (VI.12--15).* In the coordinates $(p : b : h : z : u : v)$ the singular points
are $8 A_1$ and the point $(0 : 0 : 0 : 1 : 0 : 0)$ (the degenerate triangle $p = b = h = 0$) for
VI.12 and VI.13, and $A_2 + 4 A_1$ and the same point for VI.14 and VI.15 (Cert. A). At that
point the quadratic part has corank 2 and the residual function has zero 3-jet and a 4-jet with
four distinct linear factors. So the point is a simple elliptic singularity $tilde(E)_7$ (the
4-jet determines it). Let $X$ be the complete intersection, which has $omega_X = cal(O)_X$, and
$pi : Y -> X$ its minimal resolution. Then $K_Y = -E$, with $E$ the elliptic exceptional curve, so
$kappa(Y) = -infinity$. Also $q(Y) = 0$: in the Leray sequence
$0 -> H^1(cal(O)_X) -> H^1(cal(O)_Y) -> H^0(R^1 pi_* cal(O)_Y) -> H^2(cal(O)_X) -> H^2(cal(O)_Y)$,
the first and the last group vanish ($X$ is a complete intersection, and
$h^2(cal(O)_Y) = h^0(K_Y) = h^0(cal(O)_Y (-E)) = 0$), and the two middle terms
$H^0(R^1 pi_* cal(O)_Y)$ and $H^2(cal(O)_X)$ are both one-dimensional. So the map between them is
onto, hence an isomorphism, and $H^1(cal(O)_Y) = 0$. By Castelnuovo's criterion
(@beauville, Thm. V.1) $Y$ is rational.

_Formalization._ Explicit maps replace Castelnuovo's criterion here as well: VI.14 and VI.15 are
rational over every field of characteristic not 2, and VI.12 and VI.13 over every such field
containing $sqrt(-2)$ (Proposition 3.17 and its _Formalization_). The singularities and the
resolution are not formalized.

*Computation 3.10 (IV.22, IV.23).* IV.22 asks for $x y z + x = sq$ etc. Put $p = x y z$ and
$x = a^2 - p$, $y = b^2 - p$, $z = c^2 - p$. Then the variety is
$(a^2 - p)(b^2 - p)(c^2 - p) = p t^4$, a sextic in $PP(1,1,1,1,2)$ with coordinates
$(a : b : c : t : p)$, $p$ of weight 2. It avoids the singular point $(0 : 0 : 0 : 0 : 1)$ of the
weighted space, and $K = cal(O)(0)$. Its singular locus consists exactly of the following
curves and their images under permuting $a, b, c$ (Cert. F):
- at infinity, the rational curves $t = 0$, $a = plus.minus b$, $b^2 = p$, of transversal type
  $A_3$;
- in the finite part, the curves $p = b = 0$, $a^2 c^2 + t^4 = 0$ (two conics over $QQ(i)$), of
  transversal type $A_1$.

The transversal types are computed exactly at the generic point of each curve, over its function
field $QQ(s)$ or $QQ(i)(s)$, so they hold at all but finitely many points. For IV.23 the same
holds with $a^2 c^2 - t^4$.

The curves meet in special points, e.g. $(1 : plus.minus 1 : plus.minus 1 : 0 : 1)$, where the
germ is $x y z = t^4$, and $(0 : 0 : 1 : 0 : 0)$, where six branches meet.

All singularities are canonical. The tool is the minimal exponent $tilde(alpha)_p$ of a
hypersurface germ: the smallest root of $b_p (-s)\/(s + 1)$, where $b_p$ is the local
Bernstein--Sato polynomial. By Saito's theorem @saito $tilde(alpha)_p > 1$ if and only if the singularity
is rational, and rational Gorenstein singularities are canonical. $b_p$ is unchanged by analytic
coordinate changes and by multiplying by units. If an operator $P(s)$ satisfies
$P(s) F^(s + 1) = b(s) F^s$, then $b_p$ divides $b(s)$ at every point $p$ of $F = 0$. Such
certificates are produced by Singular and checked independently in PARI/gp (Cert.;
`arithmetica-inventory-cert.sing`, `.gp`). The variety $X$ misses $(0:0:0:0:1)$, so it is covered
by the charts $a = 1$, $b = 1$, $c = 1$, $t = 1$, each an $AA^4$:
- points with $t != 0$: the chart equation $(a^2 - p)(b^2 - p)(c^2 - p) - p$ has the certificate
  $b = (s + 1)(s + 3\/2)$;
- points with $t = 0$, $c != 0$ (the cases $a != 0$, $b != 0$ are symmetric), in the chart $c = 1$
  with $f = (a^2 - p)(b^2 - p)(1 - p) - p w^4$:
  - if $p != 1$: after $w |-> w (1 - p)^(1\/4)$, $f = (1 - p) g_0$ with
    $g_0 = (a^2 - p)(b^2 - p) - p w^4$, whose certificate has $b(s)\/(s + 1)$ with roots
    $-9\/8, dots, -2$;
  - if $p = 1$: $X$ is smooth unless $a^2 = 1$ or $b^2 = 1$. If both hold (the four points
    $(plus.minus 1 : plus.minus 1 : 1 : 0 : 1)$), then $x = a^2 - p$, $y = b^2 - p$, $z = 1 - p$ are local
    coordinates and the germ is $h_0 = x y z - w^4$ (up to units). If only $a^2 = 1$, then
    $x = a^2 - p$ and $z = 1 - p$ are local coordinates, $b^2 - p$ is a unit, and the germ is
    $k_0 = x z - w^4$ in the coordinates $x, z, w$, times a line in the fourth coordinate $b$.
    Their certificates have $b(s)\/(s + 1)$ with roots $-5\/4, -3\/2, -7\/4$.

So $tilde(alpha)_p >= 9\/8 > 1$ at every point of $X$, and the singularities are canonical. IV.23
is isomorphic to IV.22 over $overline(QQ)$ (Lemma 3.1). (Comp. H1 also lists the global
$b$-functions of the charts $c = 1$ of IV.22 and IV.23.) With
$omega_X = cal(O)_X$ (adjunction, $6 = 1 + 1 + 1 + 1 + 2$) and $h^1(cal(O)_X) = h^2(cal(O)_X) = 0$
(from $0 -> cal(O)(-6) -> cal(O) -> cal(O)_X -> 0$, as $cal(O)(6)$ is invertible), IV.22 and
IV.23 are Calabi--Yau threefolds with canonical singularities. The fibres of $p\/t^2$, i.e. the
surfaces $p = lambda t^2$, are K3 surfaces: double covers of $PP^1 times PP^1$ (coordinates
$a, b$) branched along four lines and a $(2,2)$-curve tangent to them, with $4 A_3 + 4 A_1$.

*Computation 3.11 (IV.16, IV.17).* IV.16 asks for $x + y + z = r^2$, $x^2 + y = u^2$,
$y^2 + z = v^2$, $z^2 + x = w^2$. Homogenized with $t$, this is the complete intersection
$ X: (x + y + z) t = r^2, quad x^2 + y t = u^2, quad y^2 + z t = v^2, quad z^2 + x t = w^2 quad subset PP^7. $
The projection to $PP^3_(x y z t)$ is a $(ZZ\/2)^4$-cover branched along the octic
$D = t (x + y + z)(x^2 + y t)(y^2 + z t)(z^2 + x t)$: two planes and three quadric cones, with
vertices at $(0:0:1:0)$, $(1:0:0:0)$, $(0:1:0:0)$. Each component is a simple factor of one of
the four branch quadrics, so $K_X = pi^*(K_(PP^3) + D\/2) = pi^* cal(O)(-4 + 4) = 0$, as
adjunction also says. $X$ is singular along a curve ($dim "Sing" X = 1$, Cert. D), so it is normal, and it is
Gorenstein with $h^1(cal(O)_X) = h^2(cal(O)_X) = 0$ (a complete intersection). By Kollár--Mori @kollar-mori (Prop. 5.20), $X$ is klt if and only if $(PP^3, D\/2)$ is klt, i.e. $"lct"_P (D) > 1\/2$ at every point
$P$; and a klt Gorenstein variety is canonical.

Where $D$ has multiplicity $2$ this always holds. By the splitting lemma $D$ is locally
$x_1^2 + g(x_2, x_3)$ with $g != 0$ ($D$ is reduced), and the local double cover
$r^2 = x_1^2 + g$ is $c A$, hence canonical. The components of $D$ are the planes $t = 0$ and
$x + y + z = 0$, which are smooth, and the three cones, which are smooth except at their vertices. So
$"mult"_P (D) >= 3$ exactly when $P$ lies on three components, or is a vertex lying on another
component. These cases are solved by hand (Comp. H2 confirms the list):
- *the three cones*: $t != 0$ (for $t = 0$ they force $x = y = z = 0$). With $t = 1$:
  $y = -x^2$, $z = -y^2 = -x^4$, $x = -z^2 = -x^8$. This gives $(0:0:0:1)$ and the seven points
  $(xi : -xi^2 : -xi^4 : 1)$ with $xi^7 = -1$;
- *$x + y + z = 0$ and two cones*: again $t = 1$; for the first two cones
  $x - x^2 - x^4 = 0$, giving $(0:0:0:1)$ and three points with $x^3 + x - 1 = 0$, and nine points
  in all;
- *$t = 0$, $x + y + z = 0$ and one cone*: $(0:1:-1:0)$, $(1:0:-1:0)$, $(1:-1:0:0)$;
- *$t = 0$ and two cones*: only the vertices. Each vertex, e.g. $(1:0:0:0)$ of $y^2 + z t$, lies on
  $t = 0$ and on one further cone ($z^2 + x t$), so it has multiplicity 4.

That makes 23 points:

#table(columns: (auto, 1fr, auto), stroke: 0.4pt + luma(170), inset: 3pt,
  [*Points*], [*Components through the point*], [$"lct"$],
  [$(0:0:0:1)$], [the plane $x + y + z$ and the three cones, tangent planes $x + y + z$, $x$, $y$, $z$ in general position (one blow-up resolves; $>= "lct"$ of the tangent cone, H4, Cert.)], [$3\/4$],
  [$(1:0:0:0)$, 3 points], [$t$, the cone $y^2 + z t$ at its vertex, and $z^2 + x t$ tangent to $t = 0$ (H4, Cert.)], [$9\/14$],
  [$(1:-1:0:0)$, 3 points], [$t$, $x + y + z$, and $z^2 + x t$ tangent to $t = 0$: locally $u t (t + z^2)$ (H4, Cert.)], [$3\/4$],
  [$(xi : -xi^2 : -xi^4 : 1)$, $xi^7 = -1$], [the three cones, normal crossings (the $3 times 3$ minor of the gradients is $8 x y z + t^3 = -7$)], [$1$],
  [on $x + y + z = 0$, 9 points], [the plane and two cones, normal crossings (for the first two cones the minor is $1 - 2x - 4x^3 = 2x - 3 != 0$, using $x^3 = 1 - x$)], [$1$],
)

So $"lct"(D) = 9\/14 > 1\/2$, and IV.16 is a Calabi--Yau threefold with canonical
singularities. So is IV.17, which is isomorphic to it over $overline(QQ)$ (Lemma 3.1).

*Computation 3.12 (V.1 and III.17).* V.1 and III.17 are K3 surfaces with Picard number 20. Their
transcendental lattices are $T("V.1") tilde.equiv chevron.l 2 chevron.r plus.o chevron.l 4 chevron.r$
and $T("III.17") tilde.equiv chevron.l 2 chevron.r plus.o chevron.l 8 chevron.r$. In particular they are
not isomorphic, not even over $CC$, although the models above have the same singularities.

_Models and fibrations._ In III.17, $y z = u^2 - v^2$, $x z = u^2 - w^2$ and
$x y = v^2 + w^2 - u^2$. So III.17 is birational to the double plane
$s^2 = (v^2 + w^2 - u^2)(u^2 - v^2)(u^2 - w^2)$, with $s = x y z$. The lines $v = m u$ through
the node $(0 : 0 : 1)$ of the branch sextic give the genus-one fibration
$s^2 = (1 - m^2)(w^2 + m^2 - 1)(1 - w^2)$, which has the section $w = 1$, $s = 0$. For V.1,
$t |-> t \/ sqrt(-a)$ gives $(u^2 - t^2)(w^2 - t^2) = (v^2 - t^2)^2$ over $overline(QQ)$. This
quartic contains the disjoint lines $u = v = w$ and ${u = t, v = -t}$. The planes through the
first cut out an elliptic fibration, and the second line is a section of it. Comp. G4
computes the Weierstrass models and their fibres:
- III.17: $I_1^*$ at $m = plus.minus 1$, $I_8$ at $m = 0$, $I_2$ at $m = infinity$, i.e.
  $D_5^2 + A_7 + A_1$;
- V.1: $I_8$ at $l = -1$ and $l = infinity$, $I_4$ at $l = 0$, $I_2$ at $l = -2$ and two $I_1$, i.e.
  $A_7^2 + A_3 + A_1$.

Both root lattices have rank 18, so both fibrations are extremal: $rho = 2 + 18 = 20$, and the
Mordell--Weil group $M W$ is finite. By Shioda--Tate @shioda,
$|"disc" "NS"| = product_v "disc"(R_v) \/ |M W|^2$, which is $2^8 \/ |M W|^2$ for III.17 and
$2^9 \/ |M W|^2$ for V.1. So $|M W|$ is a power of 2, and $|"disc" "NS"|$ is an even power of 2
for III.17 and an odd power of 2 for V.1. An isomorphism would induce an isometry of the
Néron--Severi lattices, so the two surfaces are not isomorphic.

_The lattices._ V.1 has a section $R$ of order 8, with $x(R) = 12 l^4 + 144 l^3 + 336 l^2 + 240 l + 48$.
Comp. G4 checks that $y(R) in overline(QQ)[l]$, and that $4 R$ is a 2-torsion section other than
the zero section (its $x$-coordinate is a polynomial in $l$), so $R$ has order 8. A group of order 16
would give $|"disc" "NS"| = 2$, which no even positive definite binary lattice has. So
$M W = ZZ\/8$, $|"disc" T| = 8$, and $T tilde.equiv chevron.l 2 chevron.r plus.o chevron.l 4 chevron.r$,
the only even binary lattice of determinant 8. For III.17, Comp. G4 gives a section $P$ of order 4,
with $x(P) = -15 m^4 + 27 m^2 - 12$, and shows that the 2-division polynomial has only one root
in $overline(QQ)(m)$. $P$ meets the non-identity components exactly at $m = 0, plus.minus 1$, and
its height $0 = 4 - sum_v "contr"_v (P)$ leaves two cases:
- far components of both $I_1^*$ and component $plus.minus 2$ of $I_8$ ($5\/4 + 5\/4 + 3\/2 = 4$);
- near components and component 4 ($1 + 1 + 2$).

In the second case $2P$ would meet only identity components and have height $4 != 0$, so the
first case holds. A section of order 8 would have $4R = 2P$, which meets the near components of
the $I_1^*$ fibres. That is impossible, since $4 dot (ZZ\/4) = 0$. Also $|M W| <= 8$, because
$2^8 \/ |M W|^2 >= 3$, and $ZZ\/2 times ZZ\/4$ would need a second 2-torsion section. So
$M W = ZZ\/4$ and $|"disc" "NS"| = 16$. In the discriminant group $ZZ\/4 times ZZ\/4 times ZZ\/8 times ZZ\/2$ of
$D_5^2 + A_7 + A_1$, $P$ gives $h = (1, plus.minus 1, plus.minus 2, 0)$. The element
$(plus.minus 1, 0, 1, 0)$ is orthogonal to $h$, and its image in $h^perp \/ chevron.l h chevron.r$
has order 8. So $A_("NS") tilde.equiv ZZ\/2 times ZZ\/8$. Of the two even binary lattices of
determinant 16, $chevron.l 2 chevron.r plus.o chevron.l 8 chevron.r$ and
$chevron.l 4 chevron.r plus.o chevron.l 4 chevron.r$, only the first has this discriminant group.
Hence $T("III.17") tilde.equiv chevron.l 2 chevron.r plus.o chevron.l 8 chevron.r$.

_Formalization._ `lean/Arithmetica/Torsion.lean` checks the torsion sections in Mathlib's group
law on Weierstrass curves, over every field of characteristic not 2 or 3. On the model of V.1, $R$
has order 8, with $y(R) = 864 l (l + 1)^3 (l + 2)$ and $2R$, $4R$ explicit (`V1_R_order`). On the
model of III.17, $P$ has order 4, with $y(P) = 54 i m^2 (m^2 - 1)^2$ (`III17_P_order`). Over
$K(m)$ the 2-division polynomial of III.17 has the single root $x(2P)$, because the other factor
has discriminant $-1296 (m^2 - 1)^3$, which is not a square (`III17_two_division`).
`lean/Arithmetica/Lattices.lean` checks the lattice theory:
- no even binary lattice has determinant 1 or 2 (`det_ne_one`, `det_ne_two`);
- Gauss reduction and the classification in determinants 8 and 16 (`exists_reduced`, `det_eight`,
  `det_sixteen`), with the two lattices of determinant 16 distinguished (`not_isom_sixteen`,
  `disc_groups_ne`);
- for $h = (1, 1, 2, 0)$: $h^perp \/ chevron.l h chevron.r tilde.equiv ZZ\/2 times ZZ\/8$, and the
  image of $(1, 0, 1, 0)$ has order 8 (`hPerp_quot`, `order_eight`);
- the two cases of the height formula (`height_cases`) and the component-group arguments that
  follow (`height_second_case`, `no_order_eight`);
- the arithmetic of $|M W|$ (`mw_V1`, `mw_III17_le`).
Shioda--Tate, the height pairing and Nikulin's theory are not formalized.

*A shorter proof by reduction modulo 11.* The non-isomorphism in Computation 3.12 can also be
seen by counting points. Two caveats shape the argument. First, the surfaces are compared over
$overline(QQ)$, so the point counts over one finite field may differ even for isomorphic
surfaces (twists). Second, the models are singular, and blowing up a rational point adds $q$
points. Both are handled by looking at $\#X(FF_q)$ modulo $q$: by Ekedahl's theorem @ekedahl it is a
birational invariant of smooth projective varieties over $FF_q$. For a K3 surface it equals
$1 + "HW"$, where $"HW"$ is the Hasse--Witt invariant, so the reduction is ordinary if and only if
$\#X(FF_p) equiv.not 1 mod p$, and this does not change under twists. On a model with rational
double points the exceptional curves change the count by a multiple of $q$, so the singular
models can be used directly.

Cert. J shows that both models have the same singularities $2A_3 + 9A_1$ modulo 11 as in
characteristic 0 (Cert. A). So their minimal resolutions are K3 surfaces with good reduction at 11
(after a finite extension). Comp. G7 counts $\#"V.1"(FF_(11)) = 141 equiv 9$ and
$\#"III.17"(FF_(11)) = 155 equiv 1 mod 11$: V.1 is ordinary at 11, and III.17 is not (it is in
fact supersingular there, see below).
If the surfaces were birational over $overline(QQ)$, the birational map would be defined over a
number field. By Matsusaka--Mumford @matsusaka-mumford, the reductions at a prime above 11 would then be birational,
and their minimal resolutions isomorphic. This is impossible.

This fits Computation 3.12: $T("III.17")$ has CM by $QQ(i)$ and $T("V.1")$ by $QQ(sqrt(-2))$, so
III.17 is supersingular at $p equiv 3 mod 4$ and V.1 at $p equiv 5, 7 mod 8$. The prime 11 is of
the first kind and not the second. At $p = 5$ the roles are reversed, and the argument works there
too. Both models again have $2A_3 + 9A_1$ modulo 5 (Cert. J), and Comp. G7 counts
$\#"V.1"(FF_5) = 41 equiv 1$ and $\#"III.17"(FF_5) = 45 equiv 0 mod 5$. So III.17 is ordinary at 5
and V.1 is not. Counting modulo $p^k$ instead gives nothing
new: for a smooth model Hensel's lemma gives $\#X(ZZ\/p^k) = p^(2(k - 1)) \#X(FF_p)$. For singular
models the counts depend on the model (Igusa @igusa), so they are not invariants.

_Formalization._ `lean/Arithmetica/PointCounts.lean` checks the four counts by computation in the
Lean kernel (`V1_card_11`, `III17_card_11`, `V1_card_5`, `III17_card_5`). They are stated as
numbers of points in Mathlib's projective space, and the models are the closures of the systems
(`V1_iff`, `III17_iff`). The singular points modulo 11 and 5 (Cert. J) are formalized too, over
every field of characteristic 11, resp. 5 (`sing_iff` in
`lean/Arithmetica/Cert/Models/V1_a12_mod_11.lean` and the three other files; §@sec-repro).
Ekedahl's theorem and Matsusaka--Mumford are not formalized.

*Computation 3.13 (IV.20).* IV.20 asks for four numbers with $x_i x_j + 1 = sq$ for all six
pairs (Diophantine quadruples). It is birational to a Calabi--Yau fourfold $W'$: $W'$ has
canonical singularities, $K_(W') tilde 0$, and $h^q (cal(O)_(W')) = 0$ for $q = 1, 2, 3$. In particular
$kappa = 0$. Its closure, defined by the six quadrics $x_i x_j + t^2 = u_(i j)^2$ in $PP^(10)$, is a
complete intersection with $K = cal(O)(1)$. It is singular along the Veronese surface
$x_4 = t = u_(1 4) = u_(2 4) = u_(3 4) = 0$,
$(x_1, x_2, x_3, u_(1 2), u_(1 3), u_(2 3)) = (alpha^2, beta^2, gamma^2, alpha beta, alpha gamma, -beta gamma)$
(Cert. G), so this model is misleading here.

_The model._ Let $W'$ be the normalization of $Y = (PP^1)^4$ in
$QQ(x_1, dots, x_4)(sqrt(f_(i j)))$, with $f_(i j) = x_i x_j + 1$. This is a $(ZZ\/2)^6$-cover,
since the six $f_(i j)$ are independent modulo squares. It is branched along $D_(i j) = {x_i x_j = -1}$,
of bidegree $(1,1)$, and along $H_i = {x_i = infinity}$, where $f_(i j)$ has a simple pole for
each of the three $j != i$. So $K_(W') = pi^*(K_Y + B\/2) = pi^* cal(O)(-2 + 2, dots) = 0$. In
fact the form $d x_1 d x_2 d x_3 d x_4 \/ product t_(i j)$, with $t_(i j)^2 = f_(i j)$, is regular and
nowhere zero. By Kollár--Mori @kollar-mori (Prop. 5.20), a divisor $F$ over $W'$ that lies over a divisor $E$ over $Y$
has discrepancy $r(a(E, Y, B\/2) + 1) - 1$. Here $r in {1, 2}$ is its ramification index, and
$r = 2$ if and only if some $f_(i j)$ has odd order along $E$.

_Linearization._ In the coordinates $z = (x - i)\/(x + i)$ on each factor,
$x_i x_j + 1 = -2 (z_i + z_j)\/((1 - z_i)(1 - z_j))$. So $D_(i j) = {z_i + z_j = 0}$ and
$H_i = {z_i = 1}$. At every point $p$ the branch divisor is therefore a central hyperplane
arrangement in suitable local coordinates. Its hyperplanes have normals $e_i + e_j$ where
$p_i = -p_j$ (with $-0 = 0$ and $-infinity = infinity$) and $e_i$ where $p_i = 1$. For such an
arrangement it suffices to check the divisors $E_F$ obtained by blowing up the flats $F$,
for which $a = "codim" F - 1 - \#{H supset F}\/2$. After blowing up all flats the pair is snc
with coefficients at most $1\/2$, so every further divisor has $a >= 0$. Comp. G5 runs through all
$8^4$ point types, $z_i in {1, -1, 0, infinity, alpha, -alpha, beta, -beta}$, and all their flats.
Every exceptional divisor on $W'$ has discrepancy $>= 0$, and some have discrepancy exactly 0:
for example over $z = (1, 1, 1, -1)$, where six branch hyperplanes meet and no $f_(i j)$ has odd
order. So $W'$ is canonical, not terminal. Finally, $pi_* cal(O)_(W') = xor.big_S cal(O)(-d(S))$,
where $S$ runs over the sets of pairs, the eigensheaf of $sqrt(product_S f_(i j))$ has
$d_i = ceil("deg"_S (i)\/2)$, and Künneth gives $h^q (cal(O)_(W')) = (1, 0, 0, 0, 1)$. Only
$S = {"all six pairs"}$, with $d = (2,2,2,2)$, contributes to $h^4$ (Comp. G5).

_Two fibrations._ Fixing $x_1 = a$ and writing $x_j = (s_j^2 - 1)\/a$, the remaining conditions
become $(s_j^2 - 1)(s_k^2 - 1) + a^2 = sq$. After $s |-> s \/ sqrt(A)$, this is V.3 with parameter
$A = 1\/a^2$. So IV.20 is fibred over the $a$-line in the Calabi--Yau threefolds of
Computation 3.7. Fixing instead the product $m = x_1 x_2 x_3 x_4$, the pairings
$(x_1 x_2, x_3 x_4)$, $(x_1 x_3, x_2 x_4)$, $(x_1 x_4, x_2 x_3)$ give three points
$(t_(1 2), t_(3 4)), dots$ on $D_m: (x^2 - 1)(y^2 - 1) = m$, and $x_1^2 = (x_1 x_2)(x_1 x_3)(x_1 x_4)\/m$.
On $D_m$ the function $x^2 - 1$ has even divisor, so the general fibre is an étale double cover of
$D_m^3$, an abelian threefold isogenous to $E_m^3$. Here $E_m$ is the Jacobian of $D_m$; as $m$
varies, the curves $E_m$ form a rational elliptic surface with fibres $I_4$, $I_1$, $I_1^*$ at
$m = 0, 1, infinity$ (Comp. G5). As a check on the model: either fibration alone gives
$kappa <= 1$ by easy addition, and together they give $kappa <= 0$, since the Iitaka map would be
constant on the general fibres of both, and these meet.

_Formalization._ The identities of the linearization and of the two fibrations are checked in
`lean/Arithmetica/Identities.lean` (`IV20_lin`, `IV20_lin_inv`, `IV20_fibre`, `IV20_V3`,
`IV20_Dm`, `IV20_x1sq`).

*Computation 3.14 (V.5, V.6).* V.5 and V.6 are threefolds of general type.

V.5 asks for $X = x^2$, $Y = y^2$, $Z = z^2$ with $X Y + X + Y$ and $X Y + Z$ squares (cyclically).
V.6 asks for $X - 2$, $Y - 2$, $Z - 2$ squares with $X Y - X - Y$ and $X Y - Z$ squares. After
$X |-> -X$ etc. (over $overline(QQ)$), both share the "core" conditions $g = X Y + X + Y$,
$h = X Y + Z$ (cyclic): V.5 adds $sqrt(X)$ etc., V.6 adds $sqrt(X + 2)$ etc.

_V.5._ Put $P = x y\/z$, $Q = y z\/x$, $R = z x\/y$. Then $QQ(x, y, z) = QQ(P, Q, R)(sqrt(P Q), sqrt(Q R))$,
$x^2 y^2 + z^2 = z^2 (P^2 + 1)$ and $x^2 y^2 + x^2 + y^2 = x^2 y^2 (P Q R + Q + R)\/(P Q R)$. So V.5 is the
$(ZZ\/2)^8$-cover of $(PP^1)^3$ given by the square roots of $P Q$, $Q R$, $P^2 + 1$, $Q^2 + 1$,
$R^2 + 1$, $P(P Q R + Q + R)$, $Q(P Q R + P + R)$ and $R(P Q R + P + Q)$. Project to $(P, Q)$. The
base is $QQ(P, Q)(sqrt(P Q), sqrt(P^2 + 1), sqrt(Q^2 + 1))$, the function field of
$(E times E)\/{plus.minus 1}$ with $E: t^2 = s^4 + 1$ ($s^2 = P$, $j = 1728$). Indeed
$s |-> -s$ has four fixed points on $E$, so it is $[-1]$. The base is therefore a Kummer K3
surface. Over a general point $(P, Q)$ the fibre is the $(ZZ\/2)^5$-cover of $PP^1_R$ given by the
square roots of $R$, $R^2 + 1$, $(P Q + 1) R + Q$, $(P Q + 1) R + P$ and $R(P Q R + P + Q)$ (up
to constant factors, which are squares over $overline(QQ)$). These are
independent, and branched at the seven points $0, infinity, plus.minus i$,
$r_1 = -Q\/(P Q + 1)$, $r_2 = -P\/(P Q + 1)$, $r_3 = -(P + Q)\/(P Q)$. So the fibre is connected
of genus 25 (Comp. G6). The map $(P, Q) |-> (r_1, r_2)$ is generically finite (Jacobian
$P Q - 1$). A curve of genus 25 determines its $(ZZ\/2)^5$-quotients, hence the branch
configuration, up to finitely many choices, so the family has maximal variation, $"Var" = 2$.
By Kollár's theorem $C^+_(n,m)$ for fibres of general type over a base with $kappa >= 0$
@kollar87, $kappa("V.5") >= kappa(F) + max(kappa("K3"), "Var") = 1 + 2 = 3$.

_V.6._ The analogous quotients of V.6 are rational or ruled, so here the singularities are
analysed directly. On $Y = (PP^1)^3$ the branch divisor $B$ consists of the coordinate surfaces
${X = -2}$ and ${X = infinity}$ (called planes below), the surfaces $G = {X Y + X + Y = 0}$ and
$H = {X Y + Z = 0}$, and their images under cyclic permutation, all smooth. Then
$K_Y + B\/2 = cal(O)(3\/2, 3\/2, 3\/2)$. For $n$ even, a section $s$ of
$cal(O)(3n\/2, 3n\/2, 3n\/2)$ pulls back to an $n$-canonical form on the cover, regular on a
resolution if and only if $"ord"_E (s) >= n gamma_E$ for every divisor $E$ over $Y$. Here
$gamma_E = max(0, -a_E - (1 - 1\/r_E))$, with $a_E = a(E, Y, B\/2)$ and $r_E$ the ramification
index as in Computation 3.13. The special loci are certified (Cert.): for every pair, triple and
quadruple of components, the ideal of tangency points, of triple points with dependent normals, and
of quadruple points has explicit univariate eliminants with cofactors (or, if it contains lines,
eliminants away from the lines). PARI/gp checks the 5964 identities and then the finitely many
candidate points; Comp. I recomputes the same list with Singular. The result:
- *Curves on $>= 3$ components.* The six lines ${X = Y = -2}$ and the coordinate axes (three
  components, transversal slices of three distinct lines, $r = 2$, so $gamma = 0$). Also the three
  lines ${X = Y = infinity}$ etc. at infinity, each lying on four components (two planes at
  infinity and two $H$'s) with four distinct transversal directions. There
  $a = -1$ and $r = 2$, so $gamma = 1\/2$: the cover is log canonical, not klt, along these lines.
  No two components are tangent along a curve.
- *36 special points* in 14 types up to $S_3$ (Comp. G6). At each the lct of the tangent cone
  (a product of linear forms) is a lower bound for $"lct"_p (B)$ (lower semicontinuity).
  - A, A$'$ (6 points; two or three of the surfaces through an axis become tangent) are
    canonical by hand: one blow-up of the axis, then of a point, makes the pair snc with all
    discrepancies $>= 0$.
  - B, D, E, F, G (15 points): the tangent cone has lct $>= 3\/5$. Let $A_E = a(E, Y) + 1$ be
    the log discrepancy of $E$ over the smooth threefold $Y$. Then for every divisor $E$ over $p$,
    $-a_E = "ord"_E (B)\/2 + 1 - A_E <= 1 - A_E\/6 <= 1 - "ord"_E (m_p)\/2 <= "ord"_E (m_p)\/2$,
    using $A_E >= (3\/5) "ord"_E (B)$ (the lct bound), $A_E >= 3 "ord"_E (m_p)$ and
    $"ord"_E (m_p) >= 1$. So $gamma_E <= "ord"_E (m_p)\/2$, and $"mult"_p (s) >= n\/2$ suffices.
  - O and $(-2, -2, -2)$ carry the six-plane arrangement $x, y, z, x + y, y + z, z + x$. Blowing up
    the point and then the three axes through it (whose three transversal directions stay
    distinct near the point) gives an snc pair. Its only coefficient $> 1\/2$ is 1, on the first
    exceptional divisor. So $"mult"_p (s) >= n\/2$ suffices.
  - The remaining 13 points lie on the lines at infinity. The tangent cone has lct $1\/2$, so
    $(Y, B\/2)$ is log canonical there and $"mult"_p (s) >= n$ suffices.

Vanishing to order $n\/2$ along a line costs at most $(3\/16) n^3 + O(n^2)$ conditions, and order
$m$ at a point at most $m^3\/6 + O(m^2)$. Against $h^0 = (27\/8) n^3 + O(n^2)$ this leaves
$P_n >= (162 - 27 - 2 - 15 - 104)\/48 dot n^3 + O(n^2) = (7\/24) n^3 + O(n^2)$ (Comp. G6). The terms
are $h^0$, the three lines at infinity, the points O and $(-2, -2, -2)$, the 15 points B--G, and
the 13 points at infinity. So V.6 is of general type.

_Formalization._ The identities for $P, Q, R$ in the part on V.5 are `V5_PQR` in
`lean/Arithmetica/Identities.lean`. For V.6, `lean/Arithmetica/V6.lean` checks the arithmetic,
with the discrepancies and log canonical thresholds as hypotheses. It covers the inequality chain at
B--G and the bound $gamma_E <= "ord"_E (m_p)\/2$ (`chain`, `gamma_le_of_lct`), $gamma = 1\/2$ along
the lines at infinity (`gamma_lines`), and the counts of monomials behind the bounds: $(d + 1)^3$
sections of $cal(O)(d, d, d)$, $(d + 1) k (k + 1)\/2$ conditions for order $k$ along a coordinate
line and $m (m + 1)(m + 2)\/6$ for order $m$ at a point (`card_sections`, `card_line`,
`card_point`). With $n = 2 j$ the terms above give exactly
$P_n >= (7\/3) j^3 - (27\/2) j^2 - (41\/6) j + 1$ (`count_exact`), which is positive for $n >= 14$
(`count_pos`). Its leading coefficient is $(162 - 27 - 2 - 15 - 104)\/48 = 7\/24$ in terms of
$n^3$ (`count_lead`).

*Computation 3.15 (the Fano threefolds of degree 8).* The complete intersections of three quadrics
of II.32, II.33, III.12, III.13, V.27 and V.28 are rational: II.32 and II.33 over $QQ$, III.12
and III.13 over $QQ(i)$, and V.27 and V.28 over $QQ(i, sqrt(a))$.

_II.32, II.33._ $X: x^2 + y t = u^2$, $y^2 + z t = v^2$, $z^2 + x t = w^2$ contains the eight
planes $Pi_epsilon = {t = 0, u = epsilon_1 x, v = epsilon_2 y, w = epsilon_3 z}$, each through three
of the six $c A_2$ points. A complete intersection of three quadrics in $PP^6$ containing a plane
$Pi$ is rational: a $PP^3 supset Pi$ meets each quadric in $Pi$ and a residual plane, and the three
residual planes meet in one point. For $Pi_(+++)$ this is explicit. Put
$(t : a : b : c) = (t : u - x : v - y : w - z)$. Then $X$ becomes $y t - 2 a x = a^2$,
$z t - 2 b y = b^2$, $x t - 2 c z = c^2$, linear in $(x, y, z)$ with determinant $t^3 - 8 a b c$
(Comp. G8). So II.32 is birational to $PP^3$ over $QQ$: its solutions off the plane
$Pi_(+++)$ and off the surface $t^3 = 8 a b c$ correspond one-to-one to the rational points of
$PP^3$ off that surface. II.33 differs only in signs.

_III.12, III.13, V.27, V.28 are one variety $X_(24)$ over $overline(QQ)$._ In the coordinates
$A = x + y + z + t$, $B = x + y - z - t$, $C = x - y + z - t$, $D = x - y - z + t$ the quadrics of
III.12 become diagonal: $8(x y + z t) = A^2 + B^2 - C^2 - D^2$, and similarly (Comp. G8). V.27 is
diagonal from the start. Over $overline(QQ)$, an intersection of diagonal quadrics
$sum_j a_(i j) x_j^2 = 0$ ($i = 1, 2, 3$) is determined by its seven associated points
$(a_(1 j) : a_(2 j) : a_(3 j)) in PP^2$ up to projective equivalence. A change of basis of the net
acts by $"PGL"_3$, and rescaling a point rescales a coordinate. For III.12 and for V.27 (every $a$),
these seven points have exactly six collinear triples. Four of the points lie on three triples and
three lie on two (Comp. G8): they are the vertices and the diagonal points of a complete
quadrangle, a configuration that is unique up to projective equivalence. So III.12
$tilde.equiv$ V.27 over $overline(QQ)$. Explicitly, matching the vertices $A, B, C, D$ with
$t, u, v, w$ and the diagonal points $u, v, w$ with $z, y, x$ gives the linear map
$(x', y', z', t', u', v', w') = (-2 i w, -2 i v, -2 i u, A\/sqrt(a), B, C, D)$, which takes the
quadrics of V.27 to $4(Q_2 + Q_3)$, $4(Q_1 + Q_2)$, $4(Q_1 + Q_3)$, where
$Q_1 = x y + z t - u^2$, $Q_2 = y z + x t - v^2$, $Q_3 = z x + y t - w^2$ are those of III.12. Dually, $X_(24)$ is a $(ZZ\/2)^6$-cover of $PP^3$ branched
along seven planes with six quadruple points; the 24 nodes lie over these, four over each.

_$X_(24)$ is rational._ Take V.27 with $a = 1$: $Q_1 = x^2 + y^2 + t^2 - u^2$,
$Q_2 = y^2 + z^2 + t^2 - v^2$, $Q_3 = z^2 + x^2 + t^2 - w^2$. The quadric
$Q_1 - Q_2 = (x - z)(x + z) - (u - v)(u + v)$ contains the $PP^4$'s
$Lambda_lambda = {x - z = lambda(u - v), lambda(x + z) = u + v}$. So
$X_(24) arrow.dashed PP^1_lambda$, with fibres the quartic del Pezzo surfaces
$S_lambda = Lambda_lambda inter Q_1 inter Q_3$. In coordinates $(p, q, y, t, w)$ on $Lambda_lambda$
($x = (p + lambda q)\/2$, $z = (p - lambda q)\/2$, $u = (lambda p + q)\/2$, $v = (lambda p - q)\/2$):
$ Q_1 = c (p^2 - q^2) + y^2 + t^2, quad Q_3 = (p^2 + lambda^2 q^2)\/2 + t^2 - w^2, quad c = (1 - lambda^2)\/4. $
On $Lambda_lambda$, $Q_1$ does not involve $w$, so it is a cone over a smooth quadric surface. It
has two families of planes, both defined over $K = CC(lambda)$, for instance
$y + i t = mu(p - q)$, $mu(y - i t) = -c(p + q)$. They cut $S_lambda$ in the conics $w^2 = A_mu (p, q)$,
which gives a conic bundle $S_lambda -> PP^1_K$. Its four singular fibres lie over
$mu = plus.minus (1 plus.minus lambda)\/2$. Over $mu = (1 + lambda)\/2$ one finds
$A = (p + lambda q)^2\/4$, so that fibre is a pair of lines defined over $K$ (Comp. G8).
Contracting one of them turns the quartic del Pezzo surface into a quintic one, and del Pezzo
surfaces of degree 5 are rational over every field (Enriques @enriques, Swinnerton-Dyer @swinnerton-dyer). So $S_lambda$
is $K$-rational, and $X_(24)$ is rational. The construction uses $i$ and, for V.27, $sqrt(a)$.

The quintic del Pezzo surface can be avoided. The two lines of the split fibre are
$w = plus.minus (p + lambda q)\/2 = plus.minus x$, and the one with $w = x$ is
$ell_lambda = Lambda_lambda inter Gamma$, with $Gamma = {z = i t, w = x, v = y}$. Projection
from a line of a quartic del Pezzo surface is birational onto $PP^2$, because the residual
system $-K - ell$ has self-intersection $4 - 2 - 1 = 1$. So $X_(24)$ is birational to
$PP^1 times PP^2$ by
$ (x : y : z : t : u : v : w) |-> ((x - z : u - v), (z - i t : w - x : v - y)). $
The inverse sends $(lambda, (alpha : beta : gamma))$ to the third point of $X_(24)$ on the plane
spanned by $ell_lambda$ and the direction $(alpha : beta : gamma)$. Its coordinates are
polynomials of degree 2 in $lambda$ and 3 in $(alpha, beta, gamma)$
(`arithmetica-parametrizations.sage`). So III.12 and III.13 are rational over $QQ(i)$, and V.27
and V.28 over $QQ(i, sqrt(a))$.

_Formalization._ II.32 and II.33 are rational over every field, by the map above and Cramer's rule
(`II32_ratParam`, `II33_ratParam` in `lean/Arithmetica/Fano.lean`), and the planes $Pi_epsilon$ lie
on $X$ (`II32_planes`). The diagonal form of III.12, the coordinates on $Lambda_lambda$, the planes
of the cone and the degenerate fibre $A = (p + lambda q)^2\/4$ are in
`lean/Arithmetica/Identities.lean` (`III12_diag`, `X24_Q12`, `X24_Lambda`, `X24_planes`,
`X24_degenerate`). The explicit map from III.12 to V.27 is a linear bijection that maps the
projective closure of III.12 onto that of V.27, over every field of characteristic not 2
containing $i$ and $sqrt(a)$ (`III12_iso_V27` in `lean/Arithmetica/X24.lean`). The six collinear
triples of each set of seven points are `collinear_III12` and `collinear_V27`. The birational map
to $PP^1 times PP^2$ is checked over every field of characteristic not 2 that contains $i$, and
$sqrt(a)$ for V.27 (`V27_ratParam`, `III12_ratParam`, `III13_ratParam` in
`lean/Arithmetica/X24Rat.lean`). On the plane through $ell_lambda$ with coordinates
$v = (p, q, s)$, where $s = z - i t$, the quadrics are $Q_1 = Q_2 = s (c_1 dot v)$ and
$Q_3 = s(c_3 dot v)$ for two vectors $c_1, c_3$. So the third point is $v = c_1 times c_3$, and
any point of $X_(24)$ with $s != 0$ on the plane is a multiple of it, by the Binet--Cauchy
identity. The rationality of quintic del Pezzo surfaces is not needed and not formalized.

_Evidence._ Point counts of III.12 over $FF_p$ for $p = 73, 97, 193, 241$ (all $equiv 1 mod 24$)
give exactly $p^3 + 11 p^2 - 13 p + 1 = 1 + p^3 + 11(p^2 + p) - 24 p$
(`arithmetica-inventory-count.c`). This fits a small resolution with Picard number 11 and
$H^3 = 0$: by the Euler characteristic, $b_3 = 28 - 2 dot 24 + 2 dot 10 = 0$, where 28 is $b_3$ of
a smooth complete intersection of three quadrics in $PP^6$. So the intermediate Jacobian is
trivial, as it must be for a rational threefold. None of these threefolds appears among
Prokhorov's non-rational ones @prokhorov1 @prokhorov2, which have class groups of rank at most 3.

== The K3 criterion <sec-k3crit>

#thm[Lemma 3.16 (K3 criterion).][Let $X$ be a surface over a field $k$ of characteristic 0, either a
complete intersection of hypersurfaces of degrees $d_1, dots, d_(n-2)$ in $PP^n$ with
$sum d_i = n + 1$, or a double plane $s^2 = B(u, v, z)$ with $B$ a sextic, viewed as a sextic in
$PP(1, 1, 1, 3)$. If the singular points of $X_(overline(k))$ are rational double points, then the
minimal resolution $Y$ of $X$ is a K3 surface.]

_Proof._ The double plane misses the singular point $(0 : 0 : 0 : 1)$ of $PP(1, 1, 1, 3)$, since
$s^2 = B(0, 0, 0) = 0$ forces $s = 0$. So in both cases $X$ is a complete intersection in the
smooth part of a (weighted) projective space. It is Cohen--Macaulay with isolated singularities,
so it satisfies $S_2$ and $R_1$ and is normal by Serre's criterion. The Koszul resolution of
$cal(O)_X$, together with $H^i (cal(O)(m)) = 0$ for $0 < i < $ the dimension of the ambient space
(which also holds in weighted projective space @dolgachev), gives $H^0 (X, cal(O)_X) = k$ and
$H^1 (X, cal(O)_X) = 0$. Adjunction gives $omega_X tilde.equiv cal(O)_X (sum d_i - n - 1) = cal(O)_X$,
resp. $cal(O)_X (6 - 1 - 1 - 1 - 3) = cal(O)_X$. So $X_(overline(k))$ is connected and normal, hence
integral. Rational double points are rational Gorenstein singularities, and the minimal
resolution $f : Y -> X$ is crepant, so $omega_Y = f^* omega_X tilde.equiv cal(O)_Y$. As
$f_* cal(O)_Y = cal(O)_X$ ($X$ is normal) and $R^1 f_* cal(O)_Y = 0$ (the singularities are
rational), the Leray spectral sequence gives $H^1 (Y, cal(O)_Y) tilde.equiv H^1 (X, cal(O)_X) = 0$.
So $Y$ is a K3 surface. Over $k$ the minimal resolution exists and commutes with the base change to
$overline(k)$: it is unique, hence Galois-stable, and $k$ is perfect. #h(1fr) $square$

The lemma applies to III.14 (smooth), III.17, III.18 and IV.18 (complete intersections of three
quadrics in $PP^5$ and of a cubic and a quadric in $PP^4$), V.1 and V.2 (quartics in $PP^3$) and
IV.26--28 (double sextic planes), with the singularities of Cert. A and B.

== Rationality over $QQ$ of the geometrically rational surfaces and of IV.7 <sec-ratq>

#thm[Proposition 3.17.][
+ IV.32 with given number $a in.not {0, plus.minus 1}$ is rational over $QQ$ iff $a - 1$, $-(a + 1)$ or $a^2 - 1$ is a
  square; so not for Diophantus' $a = 6$.
+ VI.3 and VI.5 are rational over $QQ$ iff $a$ is a square, VI.4 iff $-a$ is; so none of them for Diophantus' values.
+ VI.12 and VI.13 are not rational over $QQ$ (they are over $QQ(sqrt(-2))$).
+ VI.14 and VI.15 are rational over $QQ$.
+ Where (a)--(c) say "not rational over $QQ$", the surface is not even stably rational over $QQ$, nor retract
  rational.]

_Proof._ `arithmetica-rationality.typ`, Theorems 1--4. Each surface is fibred in conics: over the second of the
three parts in IV.32, and over the shape of the triangle in Book VI. The residues of the generic conic over $QQ(t)$ give the number
$delta$ of degenerate fibres that cannot be simplified over $QQ$: $delta = 4$ in the non-rational cases and
$delta = 3$ for VI.14 and VI.15 (computed in `arithmetica-rationality.gp`). Iskovskikh's criterion
@iskovskikh-minimal then gives non-rationality for $delta = 4$ and rationality for $delta <= 3$. For VI.14 and VI.15
there is also a direct proof: the generic conic is isomorphic over $QQ(t)$ to the pencil of plane conics through
$(plus.minus sqrt(2) : plus.minus i : 1)$.

(e) is `arithmetica-stable-rationality.typ`, Theorem 1. Over a finite extension $k'$ of $QQ$, a non-trivial
$"Br"(X_(k'))\/"Br"(k')$ rules out stable and retract rationality over $QQ$ @colliot-garda. For a conic bundle over a
line it is computed from the residues and the reciprocity law. For VI.3--5, VI.12 and VI.13 the residue of the generic
conic is the same class $c$ at all four ramified places, and $(t(t - 1), c)$ is unramified and not constant, already over
$QQ$. For IV.32, $"Br"(X)\/"Br"(QQ)$ can vanish (it does for $a = 6$). But over $QQ(sqrt(a + 1))$ the residues at
$t = 0$ and $t = -1$ coincide, and $(-1, t(t + 1))$ is unramified and not constant (computed in
`arithmetica-stable-rationality.gp`). #h(1fr) $square$

_Formalization._ `lean/Arithmetica/Parametrizations.lean` proves the rationality statements by
explicit birational maps from the plane, over every field (of characteristic not 2 where
needed), instead of Iskovskikh's criterion:
- (a), "if": IV.32 with $a = c^2 + 1$, with $a = -c^2 - 1$, and with $a^2 - 1 = c^2$
  (`IV32_ratParam₁`, `IV32_ratParam₂`, `IV32_ratParam₃`);
- (b), "if": VI.3 and VI.4 when $a$, resp. $-a$, is a square $c^2 != 0$, by the lines through the
  point $(u, k) = (c, 0)$ of the conic over each shape (`VI3_ratParam_sq`), and VI.5
  (`VI5_ratParam_sq`);
- (c), the parenthesis: VI.12 and VI.13 over every field containing $s = sqrt(-2)$, by the lines
  through the section $(U, V) = (s t, s(t^2 - 1)\/2)$ of the conic bundle
  $2 t V^2 - (t^2 - 1) U^2 = -t(t^2 - 1)(t^2 - 2 t - 1)$ (`VI12_ratParam`, `VI13_ratParam`);
- (d): VI.14 and VI.15 (`VI14_ratParam`, `VI15_ratParam`).
In (a) and (d) the map identifies the conic bundle, over the second part resp. the shape, with
the pencil of conics through four conjugate points: $(plus.minus sqrt(2) : plus.minus i : 1)$
for VI.14, $(plus.minus i : plus.minus sqrt(a + 1) : 1)$, $(plus.minus i : plus.minus sqrt(1 - a) : 1)$
and $(plus.minus i : plus.minus sqrt(2 r) : 1)$ with $r = a + c$ for the three cases of IV.32. The
identification is a projectivity $M(t)$ of degree at most 3 in $t$ that sends four conjugate
sections of the conic bundle to the four points; it was found by computer algebra and is checked
in Lean. The statements "not rational" and (e) are not formalized.

#thm[Proposition 3.18.][IV.7 is not stably rational over $QQ$; in particular it is not rational over $QQ$.]

_Proof._ `arithmetica-rationality-threefolds.typ`, Theorem 2. Put $m = (t^2 + 1) s^3$, $c = (t^2 + 1) s^2$, $y = t m$,
$x = s^2 X$, $d = s^3 D$: then IV.7 is birational to $Sigma times AA^1$ with $Sigma : D^2 = X^3 + (t^2 + 1)^2$, a rational
elliptic surface. The lines through its 3-torsion section $(0, t^2 + 1)$ make $Sigma$ a conic bundle over a line, whose
generic conic is ramified, with residue $-1$, at three places of total degree 4. The class $(-1, mu(mu + 2))$ of the
base is unramified on $Sigma$ and not constant (computed in `arithmetica-rationality-threefolds.gp`), so
$"Br"(Sigma) != "Br"(QQ)$. The Brauer group is a stable birational invariant @colliot-skorobogatov. #h(1fr) $square$

_Formalization._ `lean/Arithmetica/IV7.lean`: the substitution is a birational map from
$Sigma times AA^1$ to IV.7 over every field, with inverse $t = y\/m$, $s = m\/c$,
$X = x c^2\/m^2$, $D = d c^3\/m^3$ (`IV7_birat`). On $D^2 = X^3 + b^2$ with $b != 0$, in
characteristic not 2, the point $(0, b)$ is a 3-torsion point in Mathlib's group law
(`three_torsion`); over $QQ(t)$, $b = t^2 + 1$. The Brauer group is not formalized.

#pagebreak()
= Book I <sec-b1>

#bk(
  [I.1], [divide $a$ into two with given difference], [$x + y = a$, $x - y = b$], [point], [el.],
  [I.2], [given ratio], [$x + y = a$, $x = m y$], [point], [el.],
  [I.3], [ratio plus difference], [$x + y = a$, $x = m y + b$], [point], [el.],
  [I.4], [given ratio and difference], [$x = m y$, $x - y = b$], [point], [el.],
  [I.5], [given fractions add to $b$], [$x + y = a$, $x\/m + y\/n = b$], [point], [el.],
  [I.6], [fraction exceeds fraction by $b$], [$x + y = a$, $x\/m - y\/n = b$], [point], [el.],
  [I.7], [subtract $a, b$ from $x$ in given ratio], [$x - a = m(x - b)$], [point], [el.],
  [I.8], [add $x$ to $a, b$ in given ratio], [$x + a = m(x + b)$], [point], [el.],
  [I.9], [subtract $x$ from $a, b$], [$a - x = m(b - x)$], [point], [el.],
  [I.10], [add to lesser, subtract from greater], [$b + x = m(a - x)$], [point], [el.],
  [I.11], [add $a$ to and subtract $b$ from $x$], [$x + a = m(x - b)$], [point], [el.],
  [I.12], [divide $a$ twice], [$x_1 + y_1 = x_2 + y_2 = a$, $x_1 = m x_2$, $y_2 = n y_1$], [point], [el.],
  [I.13], [divide $a$ thrice], [$x_i + y_i = a$, $x_1 = m x_2$, $y_2 = n x_3$, $y_3 = k y_1$], [point], [el.],
  [I.14], [product to sum in given ratio], [$x y = m(x + y)$], [conic (rational; "one is assumed")], [el.],
  [I.15], [each receiving from the other], [$x + a = m(y - a)$, $y + b = n(x - b)$], [point], [el.],
  [I.16], [sums of pairs given], [$x + y = a$, $y + z = b$, $z + x = c$], [point], [el.],
  [I.17], [four numbers, sums of three given], [$s - x_i = a_i$ ($s = sum x_i$)], [point], [el.],
  [I.18], [pair sum exceeds third], [$x + y - z = a$, $y + z - x = b$, $z + x - y = c$], [point], [el.],
  [I.19], [four numbers, three exceed the fourth], [$s - 2 x_i = a_i$], [point], [el.],
  [I.20], [divide $a$ into three, ratios], [$s = a$, $x + y = m z$, $y + z = n x$], [point], [el.],
  [I.21], [greatest/middle/least by fractions], [$x - y = z\/m$, $y - z = x\/n$, $z - y\/k = c$], [point], [el.],
  [I.22], [three numbers giving fractions in turn, equal results], [2 homogeneous linear equations in $x, y, z$], [line through $0$ (scale free)], [el.],
  [I.23], [the same, four numbers], [3 homogeneous linear in $x_1..x_4$], [line through $0$], [el.],
  [I.24], [each receives a fraction of the rest], [$x + (y+z)\/m = y + (z+x)\/n = z + (x+y)\/k$], [line through $0$], [el.],
  [I.25], [the same, four numbers], [3 homogeneous linear], [line through $0$], [el.],
  [I.26], [$a x$ a square with side $b x$], [$a x = (b x)^2$], [point ($x = a\/b^2$; root $0$ discarded)], [el.],
  [I.27], [given sum and product], [$x + y = a$, $x y = b$; $x, y = a\/2 plus.minus d$, $d^2 = a^2\/4 - b$], [quadratic in one variable; _diorismos_ $a^2\/4 - b = sq$], [el.],
  [I.28], [given sum and sum of squares], [$x + y = a$, $x^2 + y^2 = b$; $d^2 = (2b - a^2)\/4$], [quadratic; _diorismos_], [el.],
  [I.29], [given sum and difference of squares], [$x + y = a$, $x^2 - y^2 = b$], [point (linear)], [el.],
  [I.30], [given difference and product], [$x - y = a$, $x y = b$; $d^2 = b + a^2\/4$], [quadratic; _diorismos_], [el.],
  [I.31], [ratio; sum of squares to sum], [$x = m y$, $x^2 + y^2 = n(x + y)$], [point (after $y != 0$)], [el.],
  [I.32], [ratio; sum of squares to difference], [$x = m y$, $x^2 + y^2 = n(x - y)$], [point], [el.],
  [I.33], [ratio; difference of squares to sum], [$x = m y$, $x^2 - y^2 = n(x + y)$], [point], [el.],
  [I.34], [ratio; difference of squares to difference], [$x = m y$, $x^2 - y^2 = n(x - y)$], [point], [el.],
  [Cor. I.34], [ratio; product to sum or difference], [$x = m y$, $x y = n(x plus.minus y)$ (two cases)], [point in each case], [el.],
  [I.35], [ratio; square of lesser to greater], [$x = m y$, $y^2 = n x$], [point], [el.],
  [I.36], [ratio; square of lesser to lesser], [$x = m y$, $y^2 = n y$], [point], [el.],
  [I.37], [ratio; square of lesser to sum], [$x = m y$, $y^2 = n(x + y)$], [point], [el.],
  [I.38], [ratio; square of lesser to difference], [$x = m y$, $y^2 = n(x - y)$], [point], [el.],
  [Cor. I.38], [the same with the square of the greater], [$x = m y$, $x^2 = n y$, $n x$, $n(x plus.minus y)$], [point in each case], [el.],
  [I.39], [$(a+b)x$, $(b+x)a$, $(a+x)b$ in A.P.], [three cases (which term is the middle), e.g. $2a(b + x) = (a+b)x + b(a+x)$], [point in each case], [el.],
)

= Book II <sec-b2>

#bk(
  [II.1], [sum to sum of squares in given ratio], [$x^2 + y^2 = m(x + y)$], [conic (circle through 0)], [el.],
  [II.2], [difference to difference of squares], [$x^2 - y^2 = m(x - y)$], [line $x + y = m$], [el.],
  [II.3], [product to sum, or to difference], [$x y = m(x + y)$; $x y = m(x - y)$ (two cases)], [conic in each case], [el.],
  [II.4], [sum of squares to difference], [$x^2 + y^2 = m(x - y)$], [conic], [el.],
  [II.5], [difference of squares to sum], [$x^2 - y^2 = m(x + y)$], [line $x - y = m$], [el.],
  [II.6], [given difference; $x^2 - y^2$ exceeds $x - y$ by $b$], [$x - y = a$, $x^2 - y^2 = a + b$], [point], [el.],
  [II.7], [$x^2 - y^2$ exceeds $m(x - y)$ by $b$], [$x^2 - y^2 = m(x - y) + b$], [conic], [el.],
  [II.8], [divide a square into two squares], [$x^2 + y^2 = a^2$], [conic (Fermat's margin)], [el.],
  [II.9], [divide $a^2 + b^2$ into two other squares], [$x^2 + y^2 = a^2 + b^2$], [conic], [el.],
  [II.10], [two squares with given difference], [$x^2 - y^2 = a$], [conic], [el.],
  [II.11], [add $x$ to $a, b$ making squares], [$x + a = u^2$, $x + b = v^2$], [conic $u^2 - v^2 = a - b$], [el.],
  [II.12], [subtract $x$ from $a, b$], [$a - x = u^2$, $b - x = v^2$], [conic], [el.],
  [II.13], [subtract $a, b$ from $x$], [$x - a = u^2$, $x - b = v^2$], [conic], [el.],
  [II.14], [divide $a$; square plus each part a square], [$x + y = a$, $z^2 + x = u^2$, $z^2 + y = v^2$], [quadric surface $u^2 + v^2 - 2z^2 = a$], [el.],
  [II.15], [square minus each part], [$x + y = a$, $z^2 - x = u^2$, $z^2 - y = v^2$], [quadric surface $2 z^2 - u^2 - v^2 = a$], [el.],
  [II.16], [given ratio; each plus $a^2$ a square], [$x = m y$, $x + a^2 = u^2$, $y + a^2 = v^2$], [conic], [el.],
  [II.17], [give fraction plus a number in turn, equal results], [2 linear equations in $x, y, z$], [affine line], [el.],
  [II.18], [the same with $s = 80$], [3 linear equations], [point], [el.],
  [II.19], [three squares, differences in ratio], [$x^2 - y^2 = m(y^2 - z^2)$], [projective conic (point $(1:1:1)$)], [el.],
  [II.20], [$x^2 + y$, $y^2 + x$ squares], [$x^2 + y = u^2$, $y^2 + x = v^2$], [dP4, smooth], [Pre, Cert. A],
  [II.21], [$x^2 - y$, $y^2 - x$], [$x^2 - y = u^2$, $y^2 - x = v^2$], [dP4, smooth ($tilde.equiv$ II.20)], [Cert. A, L 3.1],
  [II.22], [$x^2 + s$, $y^2 + s$ ($s = x + y$)], [$x^2 + x + y = u^2$, $y^2 + x + y = v^2$], [dP4, $A_2$], [Cert. A],
  [II.23], [$x^2 - s$, $y^2 - s$], [$x^2 - x - y = u^2$, $y^2 - x - y = v^2$], [dP4, $A_2$ ($tilde.equiv$ II.22 over $QQ$)], [Cert. A, L 3.1],
  [II.24], [$s^2 + x$, $s^2 + y$], [$(x+y)^2 + x = u^2$, $(x+y)^2 + y = v^2$], [dP4, $A_1$], [Cert. A],
  [II.25], [$s^2 - x$, $s^2 - y$], [$(x+y)^2 - x = u^2$, $(x+y)^2 - y = v^2$], [dP4, $A_1$ ($tilde.equiv$ II.24 over $QQ$)], [Cert. A, L 3.1],
  [II.26], [$x y + x$, $x y + y$ squares, sides add to $a$], [$x y + x = u^2$, $x y + y = v^2$, $u + v = a$], [conic (in $x$ and $u - v$)], [el.],
  [II.27], [$x y - x$, $x y - y$, sides add to $a$], [$x y - x = u^2$, $x y - y = v^2$, $u + v = a$], [conic], [el.],
  [II.28], [two squares, product plus either a square], [$x^2 y^2 + x^2 = sq$, $x^2 y^2 + y^2 = sq$, i.e. $y^2 + 1 = sq$, $x^2 + 1 = sq$], [product of two conics: rational surface], [el.],
  [II.29], [product minus either], [$y^2 - 1 = sq$, $x^2 - 1 = sq$], [rational surface], [el.],
  [II.30], [$x y plus.minus s$ squares], [$x y + x + y = u^2$, $x y - x - y = v^2$], [dP4, $A_1$], [Cert. A],
  [II.31], [$s$ square, $x y plus.minus s$ squares], [$x + y = w^2$, $x y + x + y = u^2$, $x y - x - y = v^2$], [rational ($(2,2,2) subset PP^5$ with a point of embedding dim. 4)], [Pre, Cert. A],
  [II.32], [$x^2 + y$, $y^2 + z$, $z^2 + x$], [$x^2 + y = u^2$, $y^2 + z = v^2$, $z^2 + x = w^2$], [Fano $(2,2,2) subset PP^6$, $6 c A_2$; *rational over $QQ$*], [Cert. C, C 3.15],
  [II.33], [$x^2 - y$, $y^2 - z$, $z^2 - x$], [signs changed], [Fano, $6 c A_2$ ($tilde.equiv$ II.32); *rational over $QQ$*], [Cert. C, C 3.15],
  [II.34], [$x^2 + s$, $y^2 + s$, $z^2 + s$], [$x^2 + s = u^2$ etc.], [rational], [L 3.2],
  [II.35], [$x^2 - s$, $y^2 - s$, $z^2 - s$], [$x^2 - s = u^2$ etc.], [rational], [L 3.2],
)

= Book III <sec-b3>

#bk(
  [III.1], [$s - x^2$ etc. squares], [$s - x^2 = u^2$ etc.], [rational over $QQ$], [L 3.2],
  [III.2], [$s^2 + x$ etc.], [$s^2 + x = u^2$ etc.], [rational: quadric $u^2 + v^2 + w^2 = 3s^2 + s$], [L 3.2],
  [III.3], [$s^2 - x$ etc.], [$s^2 - x = u^2$ etc.], [rational (quadric)], [L 3.2],
  [III.4], [$x - s^2$ etc.], [$x - s^2 = u^2$ etc.], [rational (quadric)], [L 3.2],
  [III.5], [$s$ square, each pair exceeds the third by a square], [$s = d^2$, $s - 2x = u^2$, $s - 2y = v^2$, $s - 2z = w^2$], [quadric $u^2 + v^2 + w^2 = d^2$: rational threefold], [el.],
  [III.6], [$s$ and sums of pairs squares], [$x + y = a^2$, $y + z = b^2$, $z + x = c^2$, $s = d^2$], [quadric $a^2 + b^2 + c^2 = 2 d^2$: rational], [el.],
  [III.7], [A.P., sums of pairs squares], [$x + z = 2y$, $x + y = a^2$, $y + z = b^2$, $z + x = c^2$], [cone over the conic $a^2 + b^2 = 2c^2$: rational surface], [el.],
  [III.8], [$x + y + a$, ..., $s + a$ squares], [$x + y + a = u_1^2$, ..., $s + a = u_4^2$], [quadric $u_1^2 + u_2^2 + u_3^2 - 2u_4^2 = a$: rational], [el.],
  [III.9], [the same with $-a$], [$x + y - a = u_1^2$, ...], [quadric threefold], [el.],
  [III.10], [$x y + a$ etc. squares ($a = 12$)], [$x y + a = u^2$, $y z + a = v^2$, $z x + a = w^2$], [rational over $QQ$], [L 3.2],
  [III.11], [$x y - a$ etc. ($a = 10$)], [$x y - a = u^2$ etc.], [rational over $QQ$], [L 3.2],
  [III.12], [$x y + z$ etc.], [$x y + z = u^2$, $y z + x = v^2$, $z x + y = w^2$], [Fano $(2,2,2) subset PP^6$, 24 nodes; *rational* over $QQ(i)$], [Cert. C, C 3.15],
  [III.13], [$x y - z$ etc.], [signs changed], [Fano, 24 nodes ($tilde.equiv$ III.12); *rational* over $QQ(i)$], [Cert. C, C 3.15],
  [III.14], [$x y + z^2$ etc. (homogeneous)], [$x y + z^2 = u^2$, $y z + x^2 = v^2$, $z x + y^2 = w^2$], [*smooth K3*, degree 8 in $PP^5$], [Cert. A, L 3.16],
  [III.15], [$x y + x + y$ etc.], [$(x+1)(y+1) - 1 = u^2$ etc.], [rational over $QQ$ ($tilde.equiv$ III.11, $a = 1$)], [L 3.2],
  [III.16], [$x y - x - y$ etc.], [$(x-1)(y-1) - 1 = u^2$ etc.], [rational over $QQ$], [L 3.2],
  [III.17], [$x y + x + y$, $x y + x$, $x y + y$], [$x y + x + y = u^2$, $x y + x = v^2$, $x y + y = w^2$], [*K3*, $2A_3 + 9A_1$, $rho = 20$], [Cert. A, L 3.16, C 3.12],
  [III.18], [$x y - x$, $x y - y$, $x y - x - y$], [signs changed], [*K3* ($tilde.equiv$ III.17 over $QQ$)], [Cert. A, L 3.1],
  [III.19], [four numbers, $s^2 plus.minus x_i$ squares], [$s^2 + x_i = u_i^2$, $s^2 - x_i = v_i^2$ ($i = 1..4$)], [rational fourfold], [L 3.2],
  [III.20], [repeats II.15], [], [quadric surface], [el.],
  [III.21], [repeats II.14], [], [quadric surface], [el.],
)

= Book IV <sec-b4>

#bk(
  [IV.1], [two cubes with given sum and given sum of sides], [$x^3 + y^3 = a$, $x + y = b$], [quadratic in one variable ($x, y = b\/2 plus.minus d$)], [el.],
  [IV.2], [given difference and difference of cubes], [$x - y = a$, $x^3 - y^3 = b$], [quadratic in one variable], [el.],
  [IV.3], [$m u^2$ the side of the cube $m u$], [$m u = c^3$, $m u^2 = c$], [rational curve ($u = c^(-2)$, $m = c^5$)], [el.],
  [IV.4], [$u^2 + m$ the square of $u + m$], [$u^2 + m = (u + m)^2$], [line $m = 1 - 2u$], [el.],
  [IV.5], [$u + m$ the square of $u^2 + m$], [$u + m = (u^2 + m)^2$], [conic $w^2 - w = u - u^2$ ($w = u^2 + m$)], [el.],
  [IV.6], [add $m^2$ to a cube and a square: cube, square], [$x^3 + m^2 = c^3$, $y^2 + m^2 = d^2$], [rational threefold], [L 3.2],
  [IV.7], [the same, "opposite"], [$x^3 + m^2 = d^2$, $y^2 + m^2 = c^3$], [rational over $QQ(i)$; not stably rational over $QQ$], [L 3.8, P 3.18],
  [IV.8], [add $m$ to a cube and its side: "the same"], [$x^3 + m = (x + m)^3$], [conic $3x^2 + 3 x m + m^2 = 1$], [el.],
  [IV.9], ["opposite"], [$x^3 + m = c$, $x + m = c^3$], [conic $x^2 - x c + c^2 = 1$], [el.],
  [IV.10], [two cubes, sum = sum of sides], [$x^3 + y^3 = x + y$], [conic $x^2 - x y + y^2 = 1$], [el.],
  [IV.11], [difference = difference of sides], [$x^3 - y^3 = x - y$], [conic $x^2 + x y + y^2 = 1$], [el.],
  [IV.12], [$x^3 + y = y^3 + x$], [$x^3 + y = y^3 + x$], [conic $x^2 + x y + y^2 = 1$], [el.],
  [IV.13], [$x, y, x + y, x - y$ each plus 1 a square], [$x + 1 = u^2$, $y + 1 = v^2$, $x + y + 1 = w^2$, $x - y + 1 = r^2$], [dP4, $2A_1$], [Cert. A],
  [IV.14], [three squares, sum = sum of differences], [$x^2 + y^2 + z^2 = 2(x^2 - z^2)$], [projective conic $x^2 = y^2 + 3 z^2$], [el.],
  [IV.15], [$(x + y) z$ etc. given], [$(x+y)z = a$, $(y+z)x = b$, $(z+x)y = c$], [point(s)], [el.],
  [IV.16], [$s$ square, $x^2 + y$ etc. squares], [$s = r^2$, $x^2 + y = u^2$, $y^2 + z = v^2$, $z^2 + x = w^2$], [*Calabi--Yau*, $(2,2,2,2) subset PP^7$], [C 3.11],
  [IV.17], [$s$ square, $x^2 - y$ etc.], [signs changed], [*Calabi--Yau* ($tilde.equiv$ IV.16)], [C 3.11, L 3.1],
  [IV.18], [$x^3 + y$ a cube, $y^2 + x$ a square], [$x^3 + y = u^3$, $y^2 + x = v^2$], [*K3*, $2 D_4$], [Pre, Cert. A, L 3.16],
  [IV.19], [$x y + 1$ etc. squares (triples)], [$x y + 1 = u^2$, $y z + 1 = v^2$, $z x + 1 = w^2$], [rational over $QQ$], [L 3.2],
  [IV.20], [four numbers, $x_i x_j + 1$ squares (quadruples)], [six equations $x_i x_j + 1 = u_(i j)^2$], [*Calabi--Yau fourfold*, $(ZZ\/2)^6$-cover of $(PP^1)^4$], [C 3.13],
  [IV.21], [in proportion, differences squares], [$x z = y^2$, $y - x = a^2$, $z - y = b^2$, $z - x = c^2$], [cone over the conic $a^2 + b^2 = c^2$: rational surface], [el.],
  [IV.22], [$x y z + x$ etc. squares], [$x y z + x = u^2$ etc.], [*Calabi--Yau*, sextic in $PP(1,1,1,1,2)$], [C 3.10],
  [IV.23], [$x y z - x$ etc.], [$x y z - x = u^2$ etc.], [*Calabi--Yau* ($tilde.equiv$ IV.22)], [C 3.10],
  [IV.24], [divide $a$; product = cube minus side], [$x + y = a$, $x y = c^3 - c$], [*elliptic curve* ($27 a^4 != 64$); the tangent method], [Comp. G2],
  [IV.25], [divide $a = 4$; product a cube with side = sum of differences], [$s = 4$, $x y z = 8 (x - z)^3$], [nodal plane cubic: rational], [Comp. G2],
  [IV.26], [$x y + x$, $x y + y$ cubes], [$x(y + 1) = u^3$, $y(x + 1) = v^3$], [*K3*, double sextic, $9A_2$], [Cert. B, L 3.16],
  [IV.27], [$x y - x$, $x y - y$ cubes], [$x(y - 1) = u^3$, $y(x - 1) = v^3$], [*K3* ($tilde.equiv$ IV.26)], [Cert. B, L 3.1],
  [IV.28], [$x y plus.minus (x + y)$ cubes], [$x y + x + y = u^3$, $x y - x - y = v^3$], [*K3*, $3 A_2 + D_4$], [Cert. B, L 3.16],
  [IV.29], [four squares, $sum x_i^2 + sum x_i = a$], [$sum x_i^2 + sum x_i = a$], [quadric threefold: rational], [el.],
  [IV.30], [$sum x_i^2 - sum x_i = a$], [], [quadric threefold], [el.],
  [IV.31], [divide 1; $(x + a)(y + b)$ a square], [$x + y = 1$, $(x + a)(y + b) = u^2$], [conic], [el.],
  [IV.32], [divide $a$; $x y plus.minus z$ squares], [$s = a$, $x y + z = u^2$, $x y - z = v^2$], [dP4, smooth ($a in.not {0, -1}$); for $a != 1$, over $QQ$ rational iff $a - 1$, $-(a + 1)$ or $a^2 - 1$ is a square, otherwise not stably rational], [Pre, Cert. A, G3, P 3.17],
  [IV.33], [two numbers, fractions in given ratios], [$x + f y = m(y - f y)$, $y + f x = n(x - f x)$], [two lines (homogeneous in $x, y$; quadratic condition on $f$)], [el.],
  [Lem. IV.34], [$x y + x + y = a$ indeterminately], [$(x + 1)(y + 1) = a + 1$], [conic], [el.],
  [IV.34], [$x y + x + y$ etc. given], [$(x+1)(y+1) = a + 1$ etc.], [points (rational iff $product (a_i + 1) = sq$)], [el.],
  [Lem. IV.35], [$x y - x - y = a$], [$(x - 1)(y - 1) = a + 1$], [conic], [el.],
  [IV.35], [$x y - x - y$ etc. given], [], [points], [el.],
  [Lem. IV.36], [$x y = m(x + y)$], [], [conic], [el.],
  [IV.36], [$x y = m(x + y)$ etc.], [linear in $1\/x, 1\/y, 1\/z$], [point], [el.],
  [IV.37], [$x y = m s$, $y z = n s$, $z x = k s$], [], [point (after $s != 0$)], [el.],
  [IV.38], [$s x$ triangular, $s y$ square, $s z$ cube], [$s x = n(n+1)\/2$, $s y = m^2$, $s z = k^3$], [rational threefold], [L 3.2],
  [IV.39], [differences in ratio, sums of pairs squares], [$x - y = m(y - z)$, $x + y = a^2$, $y + z = b^2$, $z + x = c^2$], [cone over a projective conic: rational], [el.],
  [IV.40], [difference of squares in ratio, sums of pairs squares], [$x^2 - y^2 = m(y - z)$, $x + y = a^2$, $y + z = b^2$, $z + x = c^2$], [conic bundle over the $a$-line with a section ($b = a$): rational], [el.],
)

= Book V <sec-b5>

#bk(
  [V.1], [G.P., each minus $a$ a square ($a = 12$)], [$x = u^2 + a$, $y = v^2 + a$, $z = w^2 + a$, $x z = y^2$], [*K3*: quartic $(u^2 + a)(w^2 + a) = (v^2 + a)^2$, $2A_3 + 9A_1$, $rho = 20$, $tilde.equiv.not$ III.17], [Cert. A, L 3.16, C 3.12],
  [V.2], [G.P., each plus $a$ ($a = 20$)], [$(u^2 - a)(w^2 - a) = (v^2 - a)^2$], [*K3* ($tilde.equiv$ V.1 over $overline(QQ)$)], [Cert. A, L 3.16],
  [V.3], [each and each product plus $a$ squares ($a = 5$)], [$x + a = r^2$, ..., $x y + a = u^2$, ...], [*Calabi--Yau* with 24 nodes], [C 3.7],
  [V.4], [the same with $-a$ ($a = 6$)], [], [*Calabi--Yau* with 24 nodes], [C 3.7],
  [V.5], [three squares; product of two plus their sum, or plus the third, a square], [$X = x^2$ etc.; $X Y + X + Y = sq$, $X Y + Z = sq$ (cyclic)], [*general type* (genus-25 curves over a Kummer K3)], [C 3.14],
  [V.6], [each minus 2 a square; $X Y - X - Y$, $X Y - Z$ squares], [$X = x^2 + 2$ etc.], [*general type*], [C 3.14],
  [Lem. I V.7], [$x y + x^2 + y^2$ a square], [$x^2 + x y + y^2 = w^2$], [projective conic], [el.],
  [Lem. II V.7], [three triangles of equal area], [$k_1^2 g(t_1) = k_2^2 g(t_2) = k_3^2 g(t_3)$], [*Kummer threefold* $E^3\/{plus.minus 1}$ (up to a common scaling)], [L 3.4],
  [V.7], [$x_i^2 plus.minus s$ squares], [$x_i^2 + s = u_i^2$, $x_i^2 - s = v_i^2$], [*Kummer threefold* $E^3\/{plus.minus 1}$], [L 3.4],
  [Lem. V.8], [given three squares, three numbers whose pairwise products are those squares], [$y z = a^2$, $z x = b^2$, $x y = c^2$], [two points $plus.minus (b c\/a, c a\/b, a b\/c)$], [el.],
  [V.8], [$x_i x_j plus.minus s$ squares], [$P_i + s = u_i^2$, $P_i - s = v_i^2$], [$E^3\/H$, $kappa = 0$], [L 3.4],
  [V.9], [divide 1; each part plus $a$ a square], [$x + y = 1$, $x + a = u^2$, $y + a = v^2$], [conic $u^2 + v^2 = 2a + 1$ (needs $2a+1$ a sum of two squares)], [el.],
  [V.10], [different $a, b$], [$u^2 + v^2 = 1 + a + b$], [conic], [el.],
  [V.11], [divide 1 into three; each plus $a$], [$u^2 + v^2 + w^2 = 3a + 1$], [quadric surface (Diophantus: $a != 8n + 2$)], [el.],
  [V.12], [different $a, b, c$], [$u^2 + v^2 + w^2 = 1 + a + b + c$], [quadric surface], [el.],
  [V.13], [divide $a$ into three; sums of pairs squares], [$u^2 + v^2 + w^2 = 2a$], [quadric surface], [el.],
  [V.14], [divide $a$ into four; sums of three squares], [$sum u_i^2 = 3a$], [quadric threefold], [el.],
  [V.15], [$s^3 + x$ etc. cubes], [$u^3 + v^3 + w^3 = 3s^3 + s$], [*smooth cubic threefold*], [L 3.5],
  [V.16], [$s^3 - x$ etc. cubes], [$u^3 + v^3 + w^3 = 3s^3 - s$], [*smooth cubic threefold*], [L 3.5],
  [V.17], [$x - s^3$ etc. cubes], [$u^3 + v^3 + w^3 = s - 3 s^3$], [*smooth cubic threefold*], [L 3.5],
  [V.18], [$s$ square, $s^3 + x$ etc. squares], [$s = m^2$, $u^2 + v^2 + w^2 = m^2 + 3 m^6$], [quadric surface bundle over $PP^1$: rational], [el.],
  [V.19], [$s$ square, $s^3 - x$ etc.], [$s = m^2$, $u^2 + v^2 + w^2 = 3m^6 - m^2$], [rational], [el.],
  [V.20], [divide $a$; each minus $a^3$ a square], [$u^2 + v^2 + w^2 = a - 3a^3$], [quadric surface], [el.],
  [V.21], [three squares, product plus each a square], [$X^2 + 1 = sq$ etc., $X Y Z = sq$], [*Calabi--Yau* $E^3\/(ZZ\/2)^2$], [L 3.3],
  [V.22], [product minus each], [$X^2 - 1 = sq$ etc.], [*Calabi--Yau*], [L 3.3],
  [V.23], [each minus the product], [$1 - X^2 = sq$ etc.], [*Calabi--Yau*], [L 3.3],
  [V.24], [product of two plus 1], [$x^2 y^2 + 1 = sq$ etc.], [*Calabi--Yau* ($tilde.equiv$ V.21)], [L 3.3],
  [V.25], [product of two minus 1], [], [*Calabi--Yau* ($tilde.equiv$ V.22)], [L 3.3],
  [V.26], [1 minus product of two], [], [*Calabi--Yau* ($tilde.equiv$ V.23)], [L 3.3],
  [V.27], [three squares, sum of two plus $a$ ($a = 15$)], [$x^2 + y^2 + a = u^2$ etc.], [Fano $(2,2,2) subset PP^6$, 24 nodes ($tilde.equiv$ III.12); *rational* over $QQ(i, sqrt(a))$], [Cert. C, C 3.15],
  [V.28], [sum of two minus $a$ ($a = 13$)], [], [Fano, 24 nodes ($tilde.equiv$ V.27); *rational* over $QQ(i, sqrt(a))$], [Cert. C, C 3.15],
  [V.29], [three squares whose squares sum to a square], [$w^2 = x^4 + y^4 + z^4$], [dP2, smooth], [Pre, Cert. B],
  [V.30], [wine at 5 and 8 drachmas], [$x + y = n$, $8 x + 5 y = m^2$, $m^2 + 60 = n^2$, inequalities], [conic with inequalities], [el.],
)

= Book VI <sec-b6>

#bk(
  [VI.1], [$h - p$, $h - b$ cubes], [$2k = c_1^3$, $k(t - 1)^2 = c_2^3$], [rational surface (cone over a cuspidal cubic)], [el.],
  [VI.2], [$h + p$, $h + b$ cubes], [$2 k t^2 = c_1^3$, $k(t + 1)^2 = c_2^3$], [rational surface], [el.],
  [VI.3], [$A + a$ a square ($a = 5$)], [$p^2 + b^2 = h^2$, $p b + 2a = 2u^2$], [dP4, $2A_1$; over $QQ$ rational iff $a$ is a square, otherwise not stably rational], [Cert. A, P 3.17],
  [VI.4], [$A - a$ ($a = 6$)], [], [dP4, $2A_1$; over $QQ$ rational iff $-a$ is a square, otherwise not stably rational], [Cert. A, P 3.17],
  [VI.5], [$a - A$ ($a = 10$)], [], [dP4, $2A_1$; over $QQ$ rational iff $a$ is a square, otherwise not stably rational], [Cert. A, P 3.17],
  [VI.6], [$A + p = a$], [$k^2 t(t^2 - 1) + k(t^2 - 1) = a$], [genus 1 ($a != 0$)], [Comp. G2],
  [VI.7], [$A - p = a$], [], [the same curve], [Comp. G2],
  [VI.8], [$A + p + b = a$], [], [genus 1 ($a in.not {0, -1, -2}$)], [Comp. G2],
  [VI.9], [$A - p - b = a$], [], [the same curve], [Comp. G2],
  [VI.10], [$A + h + p = a$ (or $+ b$)], [], [genus 1 ($4a^2 != 27$)], [Comp. G2],
  [VI.11], [$A - h - p = a$], [], [genus 1], [Comp. G2],
  [Lem. I VI.12], [$b - p$, $b$, $A + p$ squares], [$b - p = sq$, $b = sq$, $A + p = sq$], [*elliptic ruled surface*], [L 3.6],
  [Lem. II VI.12], [$a + b = sq$ $=>$ infinitely many $a x^2 + b = sq$], [$a x^2 + b = y^2$], [conic with a point], [el.],
  [VI.12], [$A + p$, $A + b$ squares], [$p b + 2p = 2u^2$, $p b + 2b = 2v^2$], [rational ($8A_1 + tilde(E)_7$); not over $QQ$, not even stably], [C 3.9, P 3.17],
  [VI.13], [$A - p$, $A - b$], [], [rational ($tilde.equiv$ VI.12); not over $QQ$, not even stably], [C 3.9, P 3.17],
  [VI.14], [$A - h$, $A - p$], [], [rational ($A_2 + 4A_1 + tilde(E)_7$), also over $QQ$], [C 3.9, P 3.17],
  [Lem. VI.15], [from one $a x^2 - b = sq$, a larger one], [$a x^2 - b = y^2$], [conic], [el.],
  [VI.15], [$A + h$, $A + p$], [], [rational ($tilde.equiv$ VI.14), also over $QQ$], [C 3.9, P 3.17],
  [VI.16], [rational angle bisector], [], [conic], [el.],
  [VI.17], [$A + h$ square, $P$ cube], [$A + h = sq$, $P = c^3$], [*K3* (elliptic, $j = 0$)], [Comp. G1],
  [VI.18], [$A + h$ cube, $P$ square], [], [$kappa = 1$ (elliptic, $chi = 3$)], [Comp. G1],
  [VI.19], [$A + p$ square, $P$ cube], [], [*K3*], [Comp. G1],
  [VI.20], [$A + p$ cube, $P$ square], [], [$kappa = 1$], [Comp. G1],
  [VI.21], [$P$ square, $P + A$ cube], [], [$kappa = 1$], [Comp. G1],
  [VI.22], [$P$ cube, $P + A$ square], [], [*K3*], [Comp. G1],
  [VI.23], [$h^2 = u^2 + u$, $h^2\/p = c^3 + c$], [], [$kappa = 1$], [Comp. G1],
  [VI.24], [$p$ a cube, $b = v^3 - v$, $h = w^3 + w$], [$u^6 + (v^3 - v)^2 = (w^3 + w)^2$], [*general type*, $9 A_5$], [Cert. A],
)

The models used for VI.17--VI.23 (Comp. G1) are Weierstrass or quartic models over the
$t$-line. They come from the triangle parametrization: one of the two conditions is used to
express $k$, and the other becomes a genus-one curve over $QQ(t)$. Each of these fibrations
has a section, so there are no multiple fibres, and $chi(cal(O))$ decides the type.

= What is not done <sec-open>

- Isomorphisms between different problems are studied only in Lemma 3.1 (twists), in
  Computation 3.12 (V.1 and III.17) and in Computation 3.15 (III.12 and V.27).
- The arithmetic over $QQ$ (rational points, Brauer--Manin) is not treated, apart from the
  twists and _diorismoi_ mentioned, and from rationality and stable rationality over $QQ$: for the
  surfaces of Proposition 3.17, for the varieties of Lemma 3.2 (II.34, II.35, III.1--4, III.10,
  III.11, III.15, III.16, III.19, IV.6, IV.19, IV.38), for II.32 and II.33 (Computation 3.15) and
  for IV.7 (Proposition 3.18). Open over $QQ$: whether IV.7 is unirational, and whether III.12,
  III.13, V.27 and V.28 are rational (Computation 3.15 shows that they are rational over $QQ(i)$,
  resp. $QQ(i, sqrt(a))$).
- The singularity computations use Diophantus' values of the parameters. For other values
  there is only Evidence (one further value for V.3 gives the same result), except where the
  parameter scales away over $overline(QQ)$ (V.1, V.2 and VI.3--5, Lemma 3.1) or is kept
  symbolic (IV.32, VI.6--11).

= Reproducing <sec-repro>

All files named here are in the repository #link("https://github.com/r0xbk/arithmetica")[`github.com/r0xbk/arithmetica`],
and all commands are run from its root. They were tested with Singular 4.4.1, PARI/GP 2.18.1,
Python 3.14 and Typst 0.15.1. The outputs are in the folder `results/`: `arithmetica-inventory-sing.txt` and
`arithmetica-inventory-gp.txt` for the two main programs below, and the files named below for the
others.

`Singular -q arithmetica-inventory.sing` (about a minute) runs:
- Part A, the surface singularities;
- Part B, the double sextic planes;
- Part C, the threefold complete intersections;
- Part D, the tangent cones at the non-hypersurface points and the singular curves;
- Part E, V.3 and V.4;
- Part F, IV.22 and IV.23;
- Part G, the naive models of IV.20 and V.3 (§@sec-pitfall);
- Part H, the canonicity of IV.22, IV.23, IV.16 and IV.17 via Bernstein--Sato polynomials
  (`dmodapp.lib`, about a minute): H1, the charts $t = 1$ and $c = 1$ of IV.22 and IV.23; H2, the
  points of multiplicity $>= 3$ of the branch octic of IV.16; H3, its normal crossing points; H4,
  the local log canonical thresholds at the remaining points;
- Part I, the special points and curves of the branch divisor of V.6;
- Part J, the singular points of V.1 and III.17 in characteristic 0 and 11 (characteristic 5 is
  in Cert. J).

The library `arithmetica-inventory.lib` finds the singular points over $overline(QQ)$ in Galois
orbits, eliminates smooth equations locally to get a hypersurface germ, and classifies it by
Milnor number and `classify.lib`. Each run has an order $N$ to which the local equations are
expanded, and a Milnor number above $N - 2$ is reported as undecided. VI.12--15 are run with
$N = 16$ for this reason. Then
`gp -q -s 1G arithmetica-inventory.gp < /dev/null` (a few seconds) runs:
- Part G1, $chi(cal(O))$ of the minimal Weierstrass models for VI.17--23;
- Part G2, the genus checks;
- Part G3, the pencil of IV.32;
- Part G4, the extremal elliptic fibrations and torsion sections of V.1 and III.17;
- Part G5, the canonicity and $h^q (cal(O))$ of the cover model of IV.20, and the elliptic
  surface $E_m$;
- Part G6, the fibration of V.5 and the point types and section count of V.6;
- Part G7, the point counts of V.1 and III.17 over $FF_(11)$ and $FF_5$;
- Part G8, the checks of Computation 3.15 (the planes in II.32, the diagonal form of III.12, the
  seven associated points, the del Pezzo fibration of V.27).

`gp -q -s 1G arithmetica-rationality.gp < /dev/null` (a second) computes the residues for Proposition 3.17; output
in `results/arithmetica-rationality-gp.txt`. `gp -q -s 1G arithmetica-rationality-threefolds.gp < /dev/null` checks the
parametrization of Lemma 3.2(c) and the Brauer class of Proposition 3.18; output in
`results/arithmetica-rationality-threefolds-gp.txt`. `gp -q -s 1G arithmetica-stable-rationality.gp < /dev/null`
computes the Brauer groups for Proposition 3.17(e); output in `results/arithmetica-stable-rationality-gp.txt`.

Finally `arithmetica-inventory-count.c` (C, about 10 seconds; compile it with
`cc -O2` and run it with the arguments `73 97 193 241`) counts the points of III.12 over
$FF_p$; output in `results/arithmetica-inventory-count.txt`. The certificates (Cert.) are
written by `Singular -q arithmetica-inventory-cert.sing` (about 30 seconds) to
`results/arithmetica-inventory-cert-data.gp` (Bernstein--Sato) and
`results/arithmetica-inventory-cert-v6.gp` (elimination, V.6), and checked by
`gp -q -s 4G arithmetica-inventory-cert.gp < /dev/null` (about 2 seconds; output in
`results/arithmetica-inventory-cert.txt`). The check needs only differentiation and polynomial
arithmetic. The transcription check of the Conventions is
`python3 arithmetica-inventory-solutions.py` (Python's standard library only, a second; output in
`results/arithmetica-inventory-solutions.txt`, which prints each system next to the table cell);
with the option `--lean` it writes `lean/Arithmetica/Solutions.lean`.

*Lean.* `cd lean && lake exe cache get && lake build` (Lean 4.36.0 with Mathlib 4.36.0; about a
minute once Mathlib's cache is downloaded) checks the theorems named in the _Formalization_
paragraphs, and `lake env lean Axioms.lean` shows that each of them uses only the standard axioms
`propext`, `Classical.choice` and `Quot.sound`. `lean/README.md` lists the theorems by item. The
triangle parametrization of the Conventions is checked too (`tri_pyth`, `tri_area` in
`Conic.lean`; `tri_perim`, `tri_swap` in `Identities.lean`). What is
formalized is the explicit algebra: the maps, their inverses and the identities, over every field
with the stated hypotheses. That the excluded loci are proper closed subsets is read off the
formulas. For Computation 3.12, finite computations are formalized as well: the point counts, by
evaluation in the Lean kernel (`decide +kernel`, which adds no axiom), and the lattice and
discriminant-form computations.

*Singularity certificates (Cert. A--G, J).* `Singular -q arithmetica-inventory-types.sing` (a
few seconds) writes `results/arithmetica-inventory-types-data.gp`, and
`gp -q -s 4G arithmetica-inventory-types.gp < /dev/null` (a few seconds) checks it and classifies
the singular points; output in `results/arithmetica-inventory-types.txt`. For a model $F = 0$ with
$c$ equations, the polynomials $S$, namely $F$ and the $c times c$ minors of the Jacobian matrix,
cut out the singular locus. The checker computes them itself and compares them with the
certificates. Projective space is split into the strata $x_1 = dots.c = x_(k-1) = 0$, $x_k = 1$, and
on each stratum the certificate is one of the following.
- $1 = sum c_j S_j$: there is no singular point.
- A linear form $L$ and a polynomial $m$ with $m(L) = sum c_j S_j$. For each irreducible factor $q$
  of $m$, over $K = QQ[a]\/(q)$, a point $p$ with $L(p) = a$ and identities
  $(x_i - p_i)^e in (S, L - a)$. The singular points on the stratum are then exactly the
  conjugates of these points.
- For each variable a squarefree $m_i (x_i)$ with $m_i^e in (S)$. The singular points lie on a
  finite grid, and the checker searches it.

In the charts of V.3 and V.4, powers of $u v$, $v w$ and $w u$ lie in $(S)$, which splits each chart
into three pieces, and the checker verifies that no point lies in two of them. For the threefolds
singular along curves, three facts give $"Sing" = union.big V(P_i)$: $S subset P_i$; $g^e in (S)$ on
each stratum for the generators $g$ of $G = inter.big P_i$; and every product of generators of the
$P_i$ lies in $(G)$. For IV.16 and IV.17, $1 in (S, l_1, l_2)$ on each stratum for two linear forms
gives $dim "Sing" <= 1$. For IV.22 and IV.23 in $PP(1,1,1,1,2)$, powers of products of generators
lie in $(S)$: first a power of $t p$, which splits the singular locus into the pieces $t = 0$ and
$p = 0$, and then within each piece the same for its three components. For the naive models of
Part G, a power of every remaining variable lies in $(F, x_i : i in Z)$ for a set $Z$ of coordinates.
So $X$ misses the linear space $V(x_i : i in Z)$, and $dim X <= |Z| - 1$, which is the expected
dimension. The surfaces in the singular loci are Veronese surfaces, which only the PARI/gp checker
(not Singular) certifies. The
equations vanish on the parametrization, an explicit vector kills the Jacobian matrix along it,
and the parametrization has a Jacobian of rank 3. At a singular point the checker works with exact truncated power series over
$K$. It solves $c - 1$ of the equations by the implicit function theorem and splits off the
nondegenerate part of the quadratic form (splitting lemma; see @agv @gls). Then it reads the type from the
residual function. Corank 1 and order $k + 1$ give $A_k$. Corank 2 and a cubic with three distinct
factors give $D_4$, which is 3-determined. Corank 2, a zero cubic and a quartic with four distinct
factors give $tilde(E)_7$, which is 4-determined. If the Jacobian matrix has rank below $c - 1$, it
reports the embedding dimension. In characteristic $p$ (Cert. J) the normal form $A_k$ needs
$p != 2$ and $p divides.not k + 1$. The checker also compares the equations of every model with its
own transcription, so that an error in reading them into Singular would be noticed. As a negative
test, nine deliberately corrupted certificates are all rejected.

_Formalization._ The certificates are also checked in Lean, for the same parameter values. Lean
computes the polynomials $S$ itself: it differentiates $F$ and
writes out the minors. Each certificate becomes a set of identities over $ZZ$ in these polynomials.
On a stratum with points, $L(x)$ is a root $alpha$ of some $q$ by the eliminant identity.
Identities $D (d x_i - P_i (a))^e = sum c_j S_j + c (L - a) + q(a) R_i$ with integers $D, d != 0$
then force $d x = P(alpha)$, and identities $g(P(a)) = R_g (a) q(a)$ for every generator $g$ show
that these points are singular. `arithmetica-lean-certs.sage` (SageMath) writes the identities,
with the quotients by $q(a)$ made explicit, and checks them in exact arithmetic. The Lean kernel
then checks every one again by evaluation (`decide +kernel`), using a normal form for polynomials
from Lean's core library whose correctness is proved there. `Model.isSing_iff_of_certs` in
`lean/Arithmetica/Cert/Strata.lean` turns the checked certificates into a description of the
singular locus over every field of characteristic 0. This covers 46 models: those of Cert. A--C,
the four tangent cones of Cert. D, and V.15--V.17. For each model, `smooth` says that there is no
singular point, and `sing_iff` says that the singular points are exactly the nonzero multiples of
the points $P(alpha)$, $q(alpha) = 0$. The degrees of the $q$ add up to the numbers of singular
points stated in the article (24 for III.12, 11 for III.17). In characteristic $p$ (Cert. J) the
identities are checked modulo $p$, and $D$ and $d$ must be prime to $p$. The theorems then hold
over every field of characteristic 11, resp. 5, and give the eleven singular points of V.1 and of
III.17 modulo 11 and modulo 5. For III.17 modulo 5 the generator replaces the two grids by
certificates of the second kind. The other certificates consist of identities
$D g^e = sum c_j S_j$, which make $g$ vanish on $V(S)$, and of one lemma: if every product of one
element from each of several lists vanishes at a point, then all elements of one of the lists
vanish there. In `lean/Arithmetica/Cert/Loci.lean` and `Surface.lean` this gives:
- $"Sing" = union.big V(P_i)$ for the threefolds singular along curves;
- the union of the $V(H_j + C_(j l))$ for IV.22 and IV.23, on the affine cone;
- for IV.16 and IV.17, a line in the singular locus and a linear space of codimension 2 that it
  misses;
- for the naive models, the linear spaces $V(x_i : i in Z)$ that they miss;
- for the eight charts of V.3 and V.4, the singular points as grids $m_i (x_i) = 0$. On the
  pieces of a chart the $m_i^e$ lie in $(S)$, and every generator of $S$ lies in
  $(m_1(x_1), dots, m_n(x_n))$. The grids have 24 points for each model;
- for the naive models of IV.20, V.3 and V.4, the Veronese surface in the singular locus, as an
  injective image of $PP^2$. These models have six equations, and their $6 times 6$ minors are
  not written out. Instead, a nonzero vector $v$ with $v J = 0$ along the surface makes every
  minor vanish there, with three such vectors covering the whole surface.

The dimension bounds themselves are drawn from these statements on paper, and so is
non-normality by Serre's criterion. `lake build` checks
84 of these files in about two minutes. The eight largest, II.34, II.35, III.1, III.12, III.13,
V.8, V.27 and V.28, need up to 100 seconds and 21 GB each, so `lean/check-large-certs.sh` checks
them one at a time (about 8 minutes). The local types are not formalized.

#bibliography("arithmetica-inventory.bib", title: "References", style: "springer-mathphys")
