# Plan: an inventory of the four Arabic books

Working plan for a new note, `arithmetica-arabic.typ` (with `arithmetica-arabic.gp` and
`arithmetica-arabic.sing`). It does for the four books of the *Arithmetica* that survive only in
Arabic what `arithmetica-inventory.typ` does for the six Greek books: every problem as a system of
equations, and the algebro-geometric type of the variety it defines.

## Status

- Step 1 (Book IV, V.1–12) is done: `arithmetica-arabic.typ` (draft), `arithmetica-arabic.gp`,
  `results/arithmetica-arabic-gp.txt`. All 50 parametrizations and all of Diophantus' answers check.
  Corrections to the first pass below: IV.15 and IV.17–22 are determinate (finite sets with a
  *diorismos*), not curves. V.11 and V.12 have an extra degenerate point (x = −y, resp. x = y).
- Step 2 (VI.11, VI.17) is done: §3 of the note, Part D of the gp file. VI.17's curve is a known
  example: Wetherell (thesis, Berkeley 1997), Flynn–Wetherell (Manuscripta Math. 100 (1999),
  519–533) and Tho (Indian J. Pure Appl. Math. 54 (2023), 760–765) proved
  C(Q) = {∞±, (0, ±1), (±1/2, ±9/8)}. So Diophantus' answer is the only nontrivial solution.
  In VI.11, Diophantus' auxiliary condition k² − 1 = cube is the Weierstrass equation of the curve.
- Step 3 (V.13–16) is done: §4 of the note, Part E of the gp file. All four become
  u³ + v³ = g(x, t) after sign changes (V.14 and V.16 are one family). Smooth iff g has no
  repeated factor. The 27 lines are explicit; computed exactly over the splitting field, with
  the Galois action: V.13, V.14 have ρ = 1; V.15, V.16 have ρ = 2 and one rational line (V.15:
  u = v at infinity; V.16: x = 4, u = w, which gives positive solutions with the cube 64). So
  for Diophantus' numbers none is rational over Q (Iskovskikh; for V.15/16 contract the line to a
  minimal quartic del Pezzo), all are unirational. His substitutions are the lines through a
  point P0 at infinity in the tangent plane there (V.13, V.14, V.16: a nodal cubic, P0 on no
  line; V.15: P0 on the rational line, so the section is that line plus a conic, a fibre of the
  conic bundle). The V.13 diorismos (m/3)³ < 4a is exactly positivity of x. Other given numbers
  can give rational surfaces (V.15 with m = a = 2: lines over Q(ω), ρ = 4).
- Step 4 (VI.18–21) is done: §5 of the note, Part F of the gp file, and `arithmetica-arabic.sing`
  (Singular) for the singular points. VI.18–20 are one threefold up to twists (isomorphic over
  Q(ζ8)): a double cover of (P¹)³ branched in a (2,2,2) surface with exactly 4 nodes, so a nodal
  degeneration of Fano family 3.1. Unirational over Q by Diophantus' own method (degree 2).
  Conic bundle over (x, y) with Brauer class (A, B); the residue computation over F2 leaves no
  unramified class, so Br_nr = Br(Q) (0 over C): no Artin–Mumford obstruction. Rationality is
  left open. The quartic double solid model W² = T⁴ ± Σ X²Y² has three A3 points (not nodes),
  so the results of Cheltsov–Przyjalkowski–Shramov do not apply. VI.21 is NOT of general type,
  as the weighted complete intersection (K = O(1), p_g = 3, K² = 4) suggests: the trivial
  solution is a non-canonical (cusp) singularity. y = λx gives an elliptic fibration with
  Jacobian Y² = X(X + c)(X + cλ⁴), c = 1 + λ², χ = 3, fibres 2 I8 + 2 I2 + 2 I2*; so κ = 1,
  p_g = 2, q = 0. Diophantus' conic (y = 1/2) is a bisection, and his point has infinite order
  on the fibre λ = 8; with Mazur, S(Q) is Zariski dense.
- Step 5 (the rest of Book VI, and Book VII) is done: §8–9 of the note (tables and remarks), Part G
  of the gp file (35 parametrizations with inverses, all of Diophantus' answers), and Part 4 of the
  Singular script (VII.17). The first pass held. All are rational over Q: conics in VI.1–7 and
  VII.11–12, conic bundles in VI.8–14, VI.23, quadrics in VII.13–15, the lemma in VI.15–16, VI.22,
  VII.3–4, VII.7–10; VII.2 is toric (two components), VII.6 needs m = □ (diorismos). VII.16 and
  VII.18 are reducible (one difference condition follows from another, as Diophantus remarks).
  VII.17 is the cone over a quartic del Pezzo surface with 4 nodes, a conic bundle with a section.
  Diophantus' remark after VII.11 (no division with "plus" twice) is correct: z² + w² = 3a².
  Text slips noted by C&O: VII.4 parts (factor 49/9), VII.14 third part (2 166/169, not 11).
- Step 6 is done: §10 of the note (the count by type, the exceptions, the comparison with the
  Greek inventory: 46 of 200 Greek items are not rational over Q̄, at most 6 of 103 Arabic ones;
  no K3, Calabi–Yau or general type; VI.17 is the only curve of genus ≥ 2 in either inventory),
  an abstract, and the README entry. Where the Arabic books have a Greek-type problem, the type
  rises with the number of conditions (V.13–16 vs G V.15–17; VI.18–20 vs G V.21–23).
- Due diligence on VI.18–20 (2026-12-29): the intermediate Jacobian decides it. Blowing up the
  four even points of the discriminant gives a standard conic bundle over a weak dP4 with
  discriminant Δ' ~ −2K (four rational curves, eight nodes, p_a = 5; the double covers are
  elliptic curves with j = 1728). Its canonical model is the complete intersection
  u0u1 = u4² = u2u3, Σu_i² = 0 in P⁴, so Δ' is not hyperelliptic, trigonal, quasi-trigonal or a
  plane quintic, and by Shokurov's theorem the Prym (= J(X'), Beauville) is not a product of
  Jacobians: VI.18–20 are not rational, even over C (Prop. 5.1 (d); gp Part F, Singular Part 5).
  Stable rationality stays open (Br_nr = 0). "(draft)" dropped from the date line.
- Numbering (2026-12-30, the author's choice): the Arabic books are written with Arabic numerals
  (Books 4–7, problems 4.9, 6.18), the Greek books keep Roman numerals in Heath's numbering
  (IV.24), and problem references are printed in bold. The note's statements are numbered
  plainly (Lemma 1, Propositions 2, 3, Lemma 4, Proposition 5, Theorem 6, Propositions 7, 8),
  and the lemma label in the tables is L1. The gp and Singular files and their output use the
  same problem numbers. This plan keeps the old notation (IV.n, G IV.n) below.
- Open: Lean proofs (optional).

## Question

Are the problems of the Arabic books of a much simpler geometric type than those of the Greek books
(not counting Greek Book I)? A first reading suggested so. An exhaustive inventory should confirm or
refute it, and name the exceptions.

## Source

- J. Christianidis and J. Oaks, *The Arithmetica of Diophantus: A Complete Translation and
  Commentary*, Routledge, 2023 (henceforth C&O). Translation of the Arabic books pp. 328–434,
  commentary pp. 581–664, conspectus of all problems in modern notation pp. 812–840 (after
  Sesiano's).
- The local copy `sources/arithmetica-2022.pdf` is copyrighted. It stays out of the repository
  (`.gitignore`). The note cites C&O by page, writes each problem as equations of its own, and
  quotes at most a phrase where a reading depends on it.
- The editions behind C&O: J. Sesiano, *Books IV to VII of Diophantus' Arithmetica in the Arabic
  translation attributed to Qusṭā ibn Lūqā*, Springer, 1982; R. Rashed, *Diophante, Les
  Arithmétiques*, vols. III–IV, Les Belles Lettres, 1984. Cite them for readings that C&O discuss.

**Numbering.** C&O's: Arabic Books IV–VII, problems IV.1–44 (with IV.9.1, IV.9.2, two corollaries
after IV.33, and parts (a), (b), (c) in IV.26, IV.42, IV.44), V.1–16, VI.1–23, VII.1–18. The Greek
books are IV^G–VI^G in C&O, and IV–VI (Heath) in the Greek inventory. The new note must say this
at the start, and write a Greek problem as G IV.n (or IV^G.n) everywhere. That is about 110
items in all.

## Conventions (as in the Greek inventory)

- Unknowns are the sides: "a cube" becomes x³, "X is a square" becomes X = u², and similarly for
  cubes. Given numbers stay parameters, with Diophantus' values used in machine checks.
- Classification over Q̄ up to birational equivalence, with remarks over Q where they matter
  (*diorismos*, rationality over Q). Weighted projective closures where the equations are
  weighted homogeneous.
- Status labels: el., L (lemma by hand), Comp., Cert., Evidence, as in the inventory.
- Record Diophantus' given values and his answer for each problem (as numbers), so the note can
  say which point of the variety he finds.

## The main tool: a weighted-cone lemma

Most problems of the Arabic books are about cubes and squares, and their equations are weighted
homogeneous: x³ + y³ = z² with weights (2, 2, 3), x⁹ + m y⁴ = z² with weights (4, 9, 18), and so
on.

**Lemma (to prove in the note).** Let S ⊂ Aⁿ be irreducible, defined over Q by equations that are
homogeneous for positive integer weights w with gcd 1, and not contained in a coordinate
hyperplane. Let μ be a Laurent monomial of weight 1. Then Q(S) = Q(S)₀(μ), where Q(S)₀ is the
field generated by the weight-0 Laurent monomials. So S is birational over Q to C × A¹, where C
is the variety with function field Q(S)₀.

*Proof idea:* xᵢ = (xᵢ μ^(−wᵢ)) · μ^(wᵢ), and μ is transcendental over Q(S)₀ because the
G_m-action is nontrivial. This is elementary, and the maps are explicit, so they suit Lean.

Applied to a problem, C is usually a line or a conic with a rational point. Then the variety is
rational over Q, often with a one-line parametrization. Binomial equations (x²y³ = z² and the like)
are toric.

## First pass (from the conspectus; to be checked against the translation)

| Problems | Shape | Preliminary type |
|---|---|---|
| IV.1–4 | x³ ± y³ = □, x² ± y² = cube | rational surfaces (lemma; C a line) |
| IV.5–9.2 | binomial: x²y² = cube, x²y³ = □, ... | toric surfaces |
| IV.10–13 | x³ ± m x² = □ or cube | rational plane cubics |
| IV.14, IV.16 | a x = cube, b x = □; a x = cube, a y = its side | rational curves |
| IV.15, IV.17–22 | a power and its side from two given multipliers | finite; *diorismos* |
| IV.23–33, cor. | x^p ± m y^q = □ or cube, two monomials | rational surfaces (lemma; C a conic with a point) |
| IV.34–44 | two conditions; one unknown (IV.36–39) or two | conics; rational surfaces (C: e.g. Z² + W² = 2) |
| V.1–6 | x⁴ ± m y³ = □, x⁴ ± n y³ = □′, and with y⁹ | rational surfaces, as IV.40–44 |
| V.7–12 | x ± y = a, x³ ± y³ = b or m(x ∓ y)^k | finite sets; *diorismos* |
| **V.13–16** | m x² ± a = y + z, x³ ± y and ±(x³ − z) cubes | **smooth cubic surfaces**, e.g. u³ + v³ − 2x³ = m x² + a; not rational over Q (for Diophantus' numbers) |
| VI.1–7 | cube and square with sides in a given ratio | conics |
| VI.8–10 | product of a cube and a square ± its side = □ | rational surfaces |
| **VI.11** | c + c² = □, c = x³ | **elliptic curve** Y² = u³ + 1 |
| VI.12–16 | x² ± x²/y² = □, ... | rational (some conditions collapse) |
| **VI.17** | x² + x⁴ + x⁸ = □ | **curve of genus 2**, s² = x⁶ + x² + 1 |
| **VI.18–20** | x²y²z² ± (x² + y² + z²) = □ | **4-nodal Fano threefold (double cover of (P¹)³); unirational; not rational (intermediate Jacobian)** |
| **VI.21** | x⁴ + x² + y² = □, y⁴ + x² + y² = □′ | **elliptic surface, κ = 1; S(Q) dense** |
| VI.22–23 | x² + y² = □ with x²y² = cube; a²/x² + a²/y² = □, ... | rational surfaces |
| VII.1–5 | products and sums of powers = □ | toric or rational (lemma; C a graph) |
| VII.6 | x² + y² = □, x²y² = m(x² + y²) | conic; *diorismos* m = □ |
| VII.7–15 | sums and differences with a square a² | quadrics; rational |
| VII.16–18 | squares in proportion, plus differences = □ | reducible; rational components |

If this holds, the question gets a clear answer. Nearly every Arabic problem defines a rational
variety, rational over Q, mostly by one lemma. The exceptions are concentrated in V.13–16 and Book
VI. In the Greek books there are K3 surfaces, Calabi–Yau threefolds, del Pezzo surfaces of degree
4 and varieties of general type.

## The exceptions: what is known so far

1. **VI.11** (a cube c with c + c² a square). With c = x³ and u = 1/x the curve is Y² = u³ + 1, of
   conductor 36. PARI: rank 0 (2-descent), torsion Z/6, points u ∈ {∞, 0, −1, 2}. So
   c = 1/8 is the *only* positive solution, and it is the one Diophantus finds. His method (the
   side of the square is 3 Cubes, because 9 − 1 = 8 is a cube) is worth a paragraph.
2. **VI.17** (the squares x², x⁴, x⁸ with a square sum). The curve s² = x⁶ + x² + 1 has genus 2
   (disc = −2⁶·31²). Its Jacobian is isogenous to E₁ × E₂, with E₁: y² = u³ + u + 1 (u = x²,
   N = 496) and E₂: y² = v³ + v² + 1 (v = 1/x², N = 248), both of rank 1. So the rank is 2, equal
   to the genus, and classical Chabauty does not apply. Known points: x = 0, ±1/2 (Diophantus'
   x² = 1/4) and two at infinity. Settled in the literature (see Status): these are all.
   The curve is not in the LMFDB (minimal discriminant −2¹⁴·31² > 10⁶).
3. **V.13–16** (Diophantus' cubic surfaces). With y, z eliminated: V.13 u³ + v³ − 2x³ = m x² + a;
   V.14 2x³ − u³ − v³ = m x² − a; V.15 u³ − v³ = m x² − a; V.16 2x³ − u³ + v³ = m x² − a.
   - Done (see Status): smooth; ρ = 1, 1, 2, 2; not rational over Q for Diophantus' numbers;
     unirational. Diophantus parametrizes the tangent-plane section at a point at infinity.
   - These are the Arabic counterpart of the cubic threefolds G V.15–17 (three numbers there,
     two here).
4. **VI.18–20**, w² = x²y²z² ± (x² + y² + z²) and the reversed sign. Done (see Status): a
   double cover of (P¹)³ with four nodes, unirational over Q, no Brauer obstruction; not
   rational (Prym of a standard conic bundle model, Shokurov's theorem).
5. **VI.21**, z² = x⁴ + x² + y², w² = y⁴ + x² + y². Done (see Status): an elliptic surface of
   Kodaira dimension 1 with Zariski-dense rational points.

## Deliverables

- `arithmetica-arabic.typ`, `.pdf`, `.bib`. Sections: Conventions; Summary (the answer to the
  question); the lemma; the exceptions (VI.11, VI.17, V.13–16, VI.18–21); tables for Books IV–VII
  in the inventory's format (No., Problem, Equations, Variety, Status); comparison with the Greek
  books; Reproducing.
- `arithmetica-arabic.gp`: genus and rank checks, rational points, the 27 lines and their Galois
  action, the weight-0 invariants for each problem of the lemma type.
- `arithmetica-arabic.sing`: singularities of the cubic surfaces and of the models of VI.18–21,
  with certificates checked by the inventory's checker (`arithmetica-inventory-types.gp`) where
  it applies.
- Later, optionally: Lean proofs of the lemma's parametrizations and of the identities, in
  `lean/`.

## Workflow per problem

1. Read the problem in C&O's translation. Check the conspectus against the enunciation and the
   solution (implicit conditions, such as VI.8: the product of the cube and the square must be a
   square for its side to exist).
2. Write the equations in the sides, with given numbers as parameters.
3. Classify: by the lemma (write down C and the parametrization), by hand, or by computation.
4. Note Diophantus' values, his answer, and any *diorismos*.

## Order of work

1. Book IV and V.1–12 in one pass: the lemma, the tables. These are quick if the first pass holds.
2. VI.11 and VI.17: write up, and check the LMFDB for the genus-2 curve.
3. V.13–16: smoothness, 27 lines, rationality over Q.
4. VI.18–21: singularities and type. This is the most open part, so time-box it.
5. Book VII and the rest of Book VI.
6. Summary and comparison with the Greek books.

## Decisions for the author

- The note's title, and whether it cites the Greek inventory as its companion. The plan assumes a
  separate note.
- The numbering convention for Greek problems in the new note (G IV.n or IV^G.n). Decided: see
  Status (Arabic numerals for the Arabic books, Roman for the Greek, in bold).
- How far to go on VI.17 (prove completeness or leave it open) and on VI.18–20 (classification
  only, or rationality too). Current state: VI.17 is settled by the literature; VI.18–20 are
  not rational (Prop. 5.1 (d)); stable rationality is left open.
