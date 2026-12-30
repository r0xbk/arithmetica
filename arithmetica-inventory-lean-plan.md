# Lean formalization of the inventory: suggestions

Suggestions for formalizing claims of `arithmetica-inventory.typ` in Lean 4 with Mathlib. Item
numbers (Lemma 3.n, Computation 3.n, Proposition 3.n, Cert., Comp.) refer to the inventory.

**Status (December 2026).** Tier 1, items 1–9 (with the transcription check of the Book tables),
and Tier 2, items 10–16 (the finite computations of Computation 3.12, III.12 ≅ V.27, the explicit
parametrizations of IV.7, IV.32, VI.3–5, VI.12–15 and X₂₄, all singularity certificates of
Cert. A–G and J, and the arithmetic of V.6), are formalized in `lean/`. See `lean/README.md` for
the map from article items to files and theorems. Tier 3 is out of reach. The article has a
*Formalization.* paragraph after each formalized item, and §11 gives the build command.

## What can be formalized

Most headline claims of the inventory are classifications: "is a K3 surface", "is Calabi–Yau", "has
canonical singularities", "has Kodaira dimension 0". Mathlib has schemes, but not canonical divisors,
resolutions, Kodaira dimension, Hodge numbers or the classification of surfaces, and these will not be
available soon. Those claims stay on paper.

What can be formalized now is the explicit algebra behind them, and that is also where slips happen.
Three errors corrected in the proof-edit of December 2026 were of this kind: a constant that is a
square over Q̄ but not over Q (Lemma 3.3), an isomorphism V.3 ≅ V.4 that does not exist, and a
fourfold mistaken for a threefold (Lemma II to V.7 without the common scaling). A Lean check of the
explicit maps would have caught all three.

## Conventions

- One Lake project in a folder `lean/`, with Lean and Mathlib pinned (`lean-toolchain`,
  `lakefile.toml`), and one file per group of items below.
- State each result in the elementary form the article uses. Formalize elementary proofs elementarily:
  use no heavier machinery than the paper.
- Work over an arbitrary field `K` with explicit hypotheses rather than over Q̄ or a specific number
  field: `(hc : (2 : K) ≠ 0)`, `(hi : i ^ 2 = -1)`, `(hr : r ^ 2 = -2)`. Then the statement holds
  over Q, Q(i), Q(√−2) and Q̄ at once, and no number field has to be built.
- "Birational over K" is formalized by its explicit content: rational maps φ and ψ, given by
  polynomials and denominators, open sets given by the non-vanishing of explicit nonzero polynomials,
  φ maps into the solution set, and ψ ∘ φ = id and φ ∘ ψ = id on those open sets. A small reusable
  structure (say `BirationalParam`) for this saves repetition. The proofs are then `field_simp`,
  `ring` and `linear_combination`.
- Only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Check each main theorem
  with `#print axioms`. Avoid `native_decide`, which adds an axiom; arrange finite computations so that
  `decide` or kernel reduction can do them.
- No `sorry`, and no hypotheses that encode unproved claims. Where a statement depends on a theorem
  that is out of reach (Tier 3), formalize only the part before it, and say so.
- Every definition and theorem gets a docstring that names the article item; long proofs get step
  comments; lines at most 100 characters.
- Nothing labelled "Evidence" in the article is formalized: it is not claimed.
- When an item is done, the article gets a short *Formalization.* paragraph after it, naming the file
  and theorem, and §11 (Reproducing) gets the build command (`lake build`).

## Tier 1: explicit algebra, feasible now

These are polynomial identities and explicit inverses. Each is a few hours to a few days of work.

1. **Twists (Lemma 3.1).** Each listed pair, as an explicit substitution taking the equations of one
   problem to those of the other, over Q for the pairs isomorphic over Q (II.22/II.23, II.24/II.25,
   and the others listed) and over a field with `i` for the rest. For III.15/III.16 include the
   substitution X = x + 1, resp. X = x − 1, used again in Lemma 3.2(c). For IV.22/IV.23 the
   statement is about the model of Computation 3.10.
2. **Rational threefolds and fourfolds (Lemma 3.2).** The explicit parametrizations and inverses:
   - (a) II.34, II.35 via (α, β, γ) with s(2 − 1/α − 1/β − 1/γ) = −(α + β + γ); III.1 via the circle
     X² + U² = s and the slopes λ, μ, ν, with the stated inverse.
   - (b) III.2–4: the quadric u² + v² + w² = 3s² + s and its projection from the smooth point 0.
   - (c) III.10, III.11, III.15, III.16, IV.19, for every nonzero value of the given number: Euler's
     third number. If xy + a = u² and z = x + y + 2u, then yz + a = (u + y)² and xz + a = (u + x)².
     Then the rational parametrization of the conic bundle from this section, as in
     `arithmetica-rationality-threefolds.typ`, Theorem 1 and Lemma 1.
   - (d) IV.6 and IV.38.
   - (e) III.19 (a fourfold) via the conic U² + V² = 2 and s = 2 / Σ φ(θ_i).
3. **II.32 and II.33 are rational over Q (Computation 3.15).** The eight planes lie on X. After
   (a, b, c) = (u − x, v − y, w − z) the equations are linear in (x, y, z) with determinant
   t³ − 8abc, and Cramer's rule gives the inverse. This is the cleanest rationality proof in the
   article and a good first target.
4. **The models of Lemmas 3.3 and 3.4.** The formal content of "birational to E³/G" is a
   birational map to an explicit double cover. For V.21: X = (m² − 1)/(2m) gives X² + 1 = □, and
   X = 2g(m) · (1/(2m))², so V.21 is birational over Q to W² = 8 g(m₁) g(m₂) g(m₃) (the factor 8,
   which is not a square over Q, is the point of the corrected Lemma 3.3). The same for V.22–V.26 with
   g⁺, and the substitution x ↦ ix, y² = g⁺ to y² = −i g. For V.7: birational to the variety
   w₂² = g(θ₁)g(θ₂), w₃² = g(θ₁)g(θ₃). For V.8 (Lemma 3.4(b)): given q₁, q₂, q₃, the system has the
   unique solution s = (Σ q_i)² / Π q_i, xyz = s² / Σ q_i. For Lemma II to V.7: the areas are
   k_i² g(t_i), and the k_i are determined up to a common factor. The interpretation as quotients of
   E³ stays on paper.
5. **IV.7 (Proposition 3.18, first step).** The substitution m = (t² + 1)s³, c = (t² + 1)s²,
   y = tm, x = s²X, d = s³D makes IV.7 birational over Q to Σ × A¹ with
   Σ : D² = X³ + (t² + 1)². Also: (0, t² + 1) is a 3-torsion point of Σ over Q(t) (Mathlib has the
   group law on Weierstrass curves). The Brauer-group argument is Tier 3.
6. **Lemma 3.6 (Lemma I to VI.12).** The triangle parametrization, the reduction to the conic
   ν² = 2t(t² − 1)(2t²μ² + 1) over the curve C, the smooth point μ = 1/(t r), ν = 0 with r² = −2, and
   the resulting birational map to C × P¹ over any field containing r. That C has genus 1 (the cubic
   has three distinct roots) is a discriminant computation.
7. **Smoothness.** V.15–V.17 (Lemma 3.5) in characteristic not 2 or 3: the partial derivatives
   vanish only at 0; and the rational point (1 : −1 : 0 : 0 : 1). V.29 in characteristic not 2. These
   are short; unirationality and non-rationality are Tier 3.
8. **Small identities in the Computations.** The local form of a node of V.3 (Computation 3.7):
   eliminating ε from u² = r² − cε, v² = o² − cε gives u² − r² = v² − o². The diagonal form of III.12
   (8(xy + zt) = A² + B² − C² − D² and the two others). The degenerate fibre A = (p + λq)²/4 of the
   conic bundle on X₂₄ and the coordinates on Λ_λ. The two fibrations of IV.20 (Computation 3.13):
   x₁² = (x₁x₂)(x₁x₃)(x₁x₄)/m, and the substitution x_j = (s_j² − 1)/a that gives V.3 with parameter
   1/a². The generators of the function field of V.5 (Computation 3.14): Q(x, y, z) =
   Q(P, Q, R)(√(PQ), √(QR)) and the two displayed identities.
9. **Transcription check.** Diophantus' own numerical solutions (Heath) satisfy the systems as
   transcribed in the Book tables, checked by `norm_num` or `decide` over Q. This needs a data file
   with the solutions, but it is mechanical, and it tests the tables themselves, which every other
   claim depends on. *Done*: the data file `arithmetica-inventory-solutions.toml` (211 records, read
   in the page images of Heath's translation), checked by `arithmetica-inventory-solutions.py`,
   which also writes `lean/Arithmetica/Solutions.lean` (212 theorems, by `norm_num`). Every row of
   the tables has a record; every answer that Heath gives satisfies its row's system, except that
   the text of II.18 repeats the numbers of II.17.

## Tier 2: finite computations and more work

10. **Point counts (remark after Computation 3.12).** #V.1(F₁₁) = 141, #III.17(F₁₁) = 155,
    #V.1(F₅) = 41, #III.17(F₅) = 45, for the models counted by Comp. G7 (a quartic in P³ and three
    quadrics in P⁵). Enumerating all of F₁₁⁶ is slow for kernel reduction. Count instead by fibering: for
    fixed (x, y, z), the number of (u, v, w) is a product of terms 1 + (c/p), with Mathlib's
    `legendreSym`, so a few thousand evaluations suffice. That these counts decide the question needs
    Ekedahl's theorem and Matsusaka–Mumford (Tier 3), so the formal theorem is the count.
11. **The lattice part of Computation 3.12.** All elementary and finite:
    - no even positive definite binary lattice has determinant 2 (4ac − b² = 2 is impossible
      modulo 4);
    - every even positive definite binary lattice of determinant 8 is isometric to ⟨2⟩ ⊕ ⟨4⟩, and of
      determinant 16 to ⟨2⟩ ⊕ ⟨8⟩ or ⟨4⟩ ⊕ ⟨4⟩, with discriminant groups Z/2 × Z/8 and Z/4 × Z/4
      (reduction theory: finitely many reduced forms);
    - in the discriminant group Z/4 × Z/4 × Z/8 × Z/2 of D₅² + A₇ + A₁, with its discriminant form,
      h = (1, ±1, ±2, 0) gives h^⊥/⟨h⟩ ≅ Z/2 × Z/8;
    - the case analysis 4 = Σ contr_v(P) over the tables of component contributions.

    Shioda–Tate, the height formula and Nikulin's theory, which connect these to the surfaces, are
    Tier 3.
12. **The torsion sections (Computation 3.12).** On the Weierstrass model of V.1 over K(l), the
    section R with x(R) = 12l⁴ + 144l³ + 336l² + 240l + 48 has order 8; on III.17 over K(m),
    x(P) = −15m⁴ + 27m² − 12 gives a section of order 4, and the 2-division polynomial has exactly one
    root in K(m). This uses Mathlib's group law on `WeierstrassCurve.Affine.Point` over a function
    field. The Weierstrass models have to be copied from Comp. G4 with their coefficients, and the
    algebraic constants become hypotheses on elements of K, as above.
13. **III.12 ≅ V.27 over Q̄ (Computation 3.15).** Rather than formalizing the argument through the
    seven associated points and the complete quadrangle, compute an explicit linear change of
    coordinates (over a suitable number field, whose generators again become hypotheses on elements
    of K) that takes the net of quadrics of III.12 to that of V.27, and check it as an identity of
    nets. The finite part of the original argument (exactly six
    collinear triples, with the stated incidences) is also easy, by determinants.
14. **Explicit rational parametrizations not yet in the article.** Several rationality claims rest on
    Castelnuovo's criterion or on Iskovskikh's theorem: X₂₄ (Computation 3.15), IV.7 over Q̄
    (Lemma 3.8), VI.12–15 over Q̄ (Computation 3.9), VI.14 and VI.15 over Q and the "if" directions of
    Proposition 3.17(a), (b). Each can be made explicit: find the parametrization by computer algebra
    from the constructions in the proofs (the conic bundle on S_λ, the pencil of conics through
    (±√2 : ±i : 1)), then formalize it as in Tier 1. This would also make those proofs independent of
    the theorems they cite.
15. **Singularity certificates.** The certificates of Cert. A–J are identities m(L) = Σ c_j S_j and
    (x_i − p_i)^e ∈ (S, L − a). A single small one can be checked by `linear_combination`. All of them
    (the data files are several megabytes) need a verified checker by reflection: polynomial
    arithmetic proved correct once, then run in the kernel. That turns "no singular points on this
    stratum" and "the singular points are exactly these" into theorems. Reading off the types (ADE
    normal forms, determinacy) is Tier 3. *Done*: `lean/Arithmetica/Cert/`, written by
    `arithmetica-lean-certs.sage`. The strata with finitely many points (46 models, and the four
    models of Cert. J, checked modulo p), the curves of Cert. D, the unions of IV.22 and IV.23,
    the dimension certificates of IV.16 and IV.17, the linear spaces missed by the naive models,
    the grids of the charts of V.3 and V.4 (Cert. E), and the Veronese surfaces in the singular
    loci of the naive models of IV.20, V.3 and V.4 (Cert. G, by kernel vectors of the Jacobian
    matrix instead of its 6 × 6 minors).
16. **Arithmetic of V.6 (Computation 3.14).** Given the bounds as hypotheses, the inequality chain
    for the points B–G and the count (162 − 27 − 2 − 15 − 104)/48 = 7/24 are `linarith` and `norm_num`.
    Of little value alone; the bounds themselves (dimension counts of vanishing conditions) are
    elementary but laborious. *Done*: `lean/Arithmetica/V6.lean`, with the monomial counts and the
    exact lower bound for `n = 2j`.

## Tier 3: out of reach for now

These are used in the article but need theory that Mathlib lacks. Formalize the explicit parts
listed above, and cite these on paper:

- the K3 criterion (Lemma 3.16), Calabi–Yau and Kodaira-dimension claims, adjunction for complete
  intersections, h^q(O) computations;
- discrepancies, Reid–Tai, Kollár–Mori 5.20, minimal exponents and Saito's theorem,
  Bernstein–Sato polynomials (Computations 3.10, 3.11);
- Kollár's theorem C⁺_{n,m} (V.5), Clemens–Griffiths and Kollár's unirationality theorem
  (Lemma 3.5), Castelnuovo's criterion (Lemma 3.8, Computation 3.9);
- Iskovskikh's criterion, Brauer groups, purity and stable rationality (Propositions 3.17, 3.18);
  of these, the tame-symbol computations over Q(t) are algebraic and could be formalized with a
  hand-made definition of residues, but not their meaning;
- Ekedahl's theorem, Matsusaka–Mumford, Shioda–Tate, Nikulin (Computation 3.12);
- the classification of singularities by normal forms.

## Suggested order

1. Set up `lean/` and the `BirationalParam` structure (done: `IsBirat`, `IsRatParam`); do item 3
   (II.32) as the pattern.
2. Items 1, 2, 4: the twists and parametrizations, which cover the most problems per hour.
3. Items 5–8.
4. Item 9, once the solutions are in a data file (done).
5. Items 10 and 11 (point counts and lattices): self-contained and independent of the geometry.
6. Item 12 (torsion sections), then items 13 and 14, which need new computations first.
7. Item 15 only if a full check of the certificates is wanted.
