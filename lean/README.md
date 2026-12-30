# Lean formalization of the inventory: explicit algebra and finite computations

Lean 4 proofs of the explicit algebra behind the claims of `arithmetica-inventory.typ`, from
`arithmetica-inventory-lean-plan.md`: Tier 1, items 1 to 9 (item 9 is the transcription check of
the Book tables against Diophantus' own solutions), and Tier 2, items 10 to 12 (the finite
computations of Computation 3.12), item 13 (III.12 ≅ V.27 by an explicit linear map), item 14
(explicit rational parametrizations instead of the criteria of Castelnuovo and Iskovskikh, and of
the rationality of quintic del Pezzo surfaces for X₂₄), item 15 (the singularity certificates of
Cert. A–G and J, checked in the kernel) and item 16 (the arithmetic of V.6).
Lean v4.36.0, Mathlib v4.36.0.

```sh
cd lean
lake exe cache get          # prebuilt Mathlib, once
lake build                  # the library, about a minute after the cache
lake env lean Axioms.lean   # the axioms of every theorem
./check-large-certs.sh      # the eight large certificate models: ~8 min, up to 21 GB each
```

`Axioms.lean` prints `#print axioms` for every theorem of the library outside the generated
certificate files (the 212 theorems of the generated `Solutions.lean` included), and for the main
theorems (`smooth`, `sing_iff`, `line_sing`, `not_sing`, `misses`, `sing_surface`, `pt_inj`) of the
84 certificate files of the default build: 655 in all.
`AxiomsLarge.lean` does the same for the eight large models. Each depends at most on `propext`, `Classical.choice` and `Quot.sound`. Nothing
uses `sorry` or `native_decide`. The point counts and the certificates are evaluated by the kernel
(`decide +kernel`), which adds no axiom.

## What "birational" means here

`Arithmetica/Basic.lean` defines `IsBirat S U T V φ ψ`: `φ` and `ψ` are mutually inverse
bijections between `S ∩ U` and `T ∩ V`. In the applications, `S` and `T` are solution sets of
polynomial systems over a field `K`, `U` and `V` are where explicit polynomials do not vanish (there
the rational maps `φ`, `ψ` are defined), and `IsRatParam` is the case `S = K^n`. The statements hold
for every field `K`, under hypotheses such as `(2 : K) ≠ 0`, `i ^ 2 = -1` or `r ^ 2 = -2`, so over
`ℚ`, over number fields and over `ℚ̄` at once. What is not formalized is that the excluded loci are
small (proper closed subsets of irreducible varieties). This can be read off the formulas.
`IsBirat.trans` composes such maps, and `IsBirat.comp_iso` composes with an isomorphism.

## Contents

| Article | File | Main theorems |
|---|---|---|
| the problems as systems | `Problems.lean` | `II20`, …, `VI15`, `LemII_V7`, `LemI_VI12` |
| Lemma 3.1, twists | `Twists.lean` | `II20_iff_II21`, …, `V16_iff_V17`; over a field with `i`: `III1_iff_II35`, `IV16_iff_IV17`, `V15_iff_V16`, `IV22_iff_IV23`, the scalings `III10_scale`, `V1_scale`, `V27_scale`, `VI3_scale`; `III15_iff_III10`, `III16_iff_III10` |
| Conventions; Lemma 3.2(e), 3.4 | `Conic.lean` | the conic `U² + V² = 2` (`cU`, `cV`, `conic_left_inv`, `conic_right_inv`), the triangle parametrization `tri` |
| Computation 3.15, II.32, II.33 | `Fano.lean` | `II32_ratParam`, `II33_ratParam`, `II32_planes` |
| Lemma 3.2(a), (b), (d), (e) | `RationalThreefolds.lean` | `II34_ratParam`, `II35_ratParam`, `III1_ratParam`, `III2_ratParam`, `III3_ratParam`, `III4_ratParam`, `IV6_ratParam`, `IV38_ratParam`, `III19_ratParam` |
| Lemma 3.2(c) | `ConicBundle.lean` | `euler_third`, `III10_ratParam` (with `a ↦ -a`: III.11; `a = 1`: IV.19), `III15_ratParam`, `III16_ratParam` |
| Lemma 3.3 | `EllipticModels.lean` | `V21_birat`, …, `V26_birat` (to `W² = 8g(m₁)g(m₂)g(m₃)`), `quot3_mem`, `quot3_fibre`, `ell_gm_two`, `ell_gp_two`, `ell_gm_sqrt2`, `ell_gp_i` |
| Lemma 3.4 | `Kummer.lean` | `V7_birat`, `LemII_birat`, `quotK_mem`, `quotK_fibre`, `V8_q`, `V8_unique` |
| Lemma 3.5; V.29 | `Smoothness.lean` | `V15_iso`, `V16_iso`, `V17_iso`, `V15_smooth`, `V16_smooth`, `V17_smooth`, `point_V15_V16_V17`, `V29_smooth` |
| Lemma 3.6 | `EllipticRuled.lean` | `LemI_VI12_birat`, `C_iso`, `C_disc`, `C_isElliptic` |
| Proposition 3.18, first step | `IV7.lean` | `IV7_birat`, `three_torsion` |
| Computation 3.12, remark: point counts over `𝔽₁₁`, `𝔽₅` (plan item 10) | `PointCounts.lean` | `V1_card_11`, `III17_card_11`, `V1_card_5`, `III17_card_5`; the models `V1_iff`, `III17_iff`; `card_cone` (affine cone vs. projective points), `card_III17cone` (counting by fibres) |
| Computation 3.12, lattices (plan item 11) | `Lattices.lean` | `det_ne_one`, `det_ne_two`, `exists_reduced`, `det_eight`, `det_sixteen`, `not_isom_sixteen`, `disc_groups_ne`; `discQ_h`, `hPerp_quot`, `order_eight`; `height_cases`, `height_second_case`, `no_order_eight`; `mw_V1`, `mw_III17_le` |
| Computation 3.12, torsion sections (plan item 12) | `Torsion.lean` | `V1_R_order`, `III17_P_order`, `III17_two_division`, `not_sq_ratfunc`; at the generic point `V1Hyp.ratFunc`, `III17Hyp.ratFunc` |
| Lemma 3.8, Computation 3.9, Proposition 3.17: explicit rational parametrizations (plan item 14) | `Parametrizations.lean` | the general constructions `SectionData.ratParam` (a conic bundle with a section) and `PencilData.ratParam` (a conic bundle identified with a pencil of conics); (a) `IV32_ratParam₁`, `IV32_ratParam₂`, `IV32_ratParam₃`, `IV32_sq_param`; (b) `VI3_ratParam_sq`, `VI5_ratParam_sq`; (c) `VI12_ratParam`, `VI13_ratParam` (over fields with `√-2`); (d) `VI14_ratParam`, `VI15_ratParam`; Lemma 3.8 `IV7_ratParam` (over fields with `i`) |
| Computation 3.15, X₂₄ is rational (plan item 14) | `X24Rat.lean` | `V27_ratParam` (over fields with `i` and `√a`), `III12_ratParam`, `III13_ratParam` (over fields with `i`): the projection `proj` to `(λ, m, n)` and the third point `pt` of the plane through the line `ℓ_λ`; the general `chart_ratParam`, and the core `pt_mem`, `proj_pt`, `pt_proj`, `lin_quads` |
| Lemma 3.1 and Computation 3.15, III.12 ≅ V.27 (plan item 13) | `X24.lean` | `III12_iso_V27` (the explicit linear map `isoX24`, its inverse, and the projective closures `III12cone`, `V27cone`), `isoX24_quadrics`, `isoX24_add`, `isoX24_smul`, `III12_iff_cone`, `V27_iff_cone`; the seven associated points `collinear_III12`, `collinear_V27` |
| Computation 3.14, V.6 (plan item 16) | `V6.lean` | given the discrepancies and lct's: `chain`, `gamma_le_of_lct`, `ord_ge_of_mult`, `gamma_lines`, `gamma_le_of_lc`; the monomial counts `card_sections`, `card_line`, `card_point`; the count `count_exact` (`P_{2j} ≥ (7/3)j³ - (27/2)j² - (41/6)j + 1`), `count_pos`, `count_ge_cube`, `count_lead` (`7/24`) |
| Cert. A–C, the cones of Cert. D, V.15–17, Cert. J: finite singular loci (plan item 15) | `Cert/Basic.lean`, `Cert/Model.lean`, `Cert/Strata.lean`, `Cert/Models/*.lean` | `eq_of_idCheck`, `eq_of_idCheckP` (kernel-checked identities, modulo `p` for Cert. J), `Model.isSing_iff` (`Sing` via `Matrix.det`), `StratumCert.isSing_iff`, `Model.isSing_iff_of_certs`, `Model.not_isSing_of_certs`; for each model `Arithmetica.Cert.<model>.smooth` or `.sing_iff` |
| Cert. D (curves), E (V.3, V.4), the dimension and union certificates, Part G and Cert. G: other loci (plan item 15) | `Cert/Ideal.lean`, `Cert/Loci.lean`, `Cert/Surface.lean`, `Cert/Models/*.lean` | `PowCert.eq_zero`, `exists_forall_eq_zero_of_choices`, `CurveCert.isSing_iff`, `UnionCert.isSing_iff`, `DimCert.isSing_of`, `DimCert.not_isSing`, `MissCert.eq_zero_list`, `ChartCert.isSing_iff_list`, `Model.isSingDet_of_vec`, `SurfCert.isSingDet`, `veronese_inj`; for each model `.sing_iff`, `.smooth`, `.line_sing` and `.not_sing`, or `.misses` (and `.sing_surface`, `.pt_inj`) |
| the Book tables: Diophantus' own solutions (plan item 9) | `Solutions.lean` | one theorem per answer, `I_1`, …, `VI_24` (`Lem_…` for the lemmas, `_2`, `_3` for further cases); `II_18`: the numbers of the text fail |
| Computations 3.7, 3.13–3.15 | `Identities.lean` | `F3_sub`, `V3_node_point`, `V3_node_local`, `III12_diag`, `X24_Q12`, `X24_Lambda`, `X24_planes`, `X24_degenerate`, `IV20_x1sq`, `IV20_Dm`, `IV20_fibre`, `IV20_V3`, `IV20_lin`, `V5_PQR`, `tri_swap`, `tri_perim` |

The data of `Parametrizations.lean` and `X24Rat.lean` (sections, projectivities, the third point
of X₂₄ on a plane) were found by computer algebra; `arithmetica-parametrizations.sage` in the
repository root shows how, and checks them. Lean checks them independently.

Some results go beyond the wording of the article:
- `F3_sub`: near the nodes of V.3, `u² - v² = (r² - o²)(q² - a)` holds exactly, not only to first
  order.
- `three_torsion`: the 3-torsion point of Proposition 3.18 is checked in Mathlib's group law on
  Weierstrass curves.
- `IV7_ratParam`: IV.7 is rational over `ℚ(i)`, not only over `ℚ̄` (Lemma 3.8 adds this).
- `VI14_ratParam`: the isomorphism of conics behind `arithmetica-rationality.typ`, Theorem 4, which
  that note did not compute.
- `III12_ratParam`, `V27_ratParam`: X₂₄ is rational over `ℚ(i)` (III.12, III.13) and `ℚ(i, √a)`
  (V.27), by projection from a line in each quartic del Pezzo fibre, with no quintic del Pezzo
  surface (Computation 3.15 adds this).
- `V1_R_order`, `III17_P_order`: the `y`-coordinates, which the article only shows to lie in
  `ℚ̄[l]` and `ℚ̄[m]`, are `y(R) = 864 l (l + 1)³ (l + 2)` and `y(P) = 54 i m² (m² - 1)²`.

## Singularity certificates

`arithmetica-lean-certs.sage` (repository root) turns the certificates of
`results/arithmetica-inventory-types-data.gp` into `Cert/Models/<model>.lean`: 92 files, for the
parameter values of the certificates. A model is a list `F` of polynomial expressions
(`Lean.Grind.CommRing.Expr`) in `x₀, …, x_{n-1}`. Its singular points are the common zeros of `F`
and of the `c × c` minors of the Jacobian matrix (`c ≤ 4`), which Lean computes itself
(`Model.IsSing`; `Model.isSing_iff` restates it with `Matrix.det`). `Cert/Basic.lean` checks an
identity by normalizing `lhs - rhs` with the polynomial normal form of Lean's core
(`Expr.toPoly`, proved correct there), rewritten with recursors so that the kernel evaluates it
fast (`toPolyK`, `denote_toPolyK`). The generator checks every identity in exact arithmetic before
it writes it.

*Finitely many singular points* (`Cert/Strata.lean`): Cert. A–C, the four tangent cones of
Cert. D, V.15–17, and the reductions of V.1 and III.17 modulo 11 and 5 (Cert. J), 50 models. On
each stratum `x₀ = ⋯ = x_{k-1} = 0`, `x_k = 1` the certificate is
- an eliminant identity `D ∏ qₒ(L)^{eₒ} = Σ cⱼ Tⱼ` (`Tⱼ`: the generators on the stratum), so at a
  singular point some `qₒ` vanishes at `a = L(x)`; an empty stratum is the case without `q`'s;
- for each orbit, coordinate identities `D (d xᵢ - Pᵢ(a))^e = Σ cⱼ Tⱼ + c (L - a) + q(a) R`, which
  force `d x = P(α)`, and membership identities `g(P(a)) = R_g(a) q(a)` for all generators `g`,
  which make the points `P(α)` singular.

A homogeneity check lets `Model.isSing_iff_of_certs` join the strata: over every field of
characteristic `p` (`0`, or `11` and `5` for Cert. J), the singular points of `V(F) ⊆ ℙ^{n-1}`
are the nonzero multiples of the points `P(α)`, `q(α) = 0`. In characteristic `p` the identities
are checked modulo `p` (`idCheckP`: all coefficients of `lhs - rhs` divisible by `p`), and the
constants `D`, `d` must not be divisible by `p`. For III.17 modulo 5 the data describe two strata
by grids; the generator computes certificates of the kind above for them. Each model file ends
with `smooth` or `sing_iff`, whose docstring lists the points.

*Other loci* (`Cert/Ideal.lean`, `Cert/Loci.lean`). These certificates are made of identities
`D g^e = Σ cⱼ Tⱼ` (`PowCert`), which make `g` vanish where the `Tⱼ` do, and of one lemma
(`exists_forall_eq_zero_of_choices`): if every product of one element from each of several lists
vanishes, then all elements of one list vanish.
- Cert. D, the threefolds singular along curves (III.2–4, III.10, III.11, III.15, III.16, IV.19):
  `sing_iff`, `Sing = ⋃ V(Pᵢ)` (`CurveCert`).
- IV.22, IV.23 in `ℙ(1,1,1,1,2)`: `sing_iff`, `Sing = ⋃ V(Hⱼ + Cⱼₗ)` on the affine cone
  (`UnionCert`).
- IV.16, IV.17: `line_sing`, the singular locus contains a line, and `not_sing`, it misses a
  linear space of codimension 2 (`DimCert`); so it has dimension 1.
- Part G, the naive models of IV.20, V.3, V.4, V.7, V.8 and III.19: `misses`, `V(F)` meets a
  coordinate subspace `V(x_z : z ∈ Z)` only in `0` (`MissCert`); so `dim X ≤ |Z| - 1`.
- Cert. E, the eight charts of V.3 (`a = 5` and `a = 2`) and of V.4 (`a = 6`): `sing_iff`, the
  singular points of the chart with its coordinates at infinity set to `0` are the points of
  explicit grids `mᵢ(xᵢ) = 0`, or `smooth` (`ChartCert`). The grids have 24 points for each model.
- Cert. G, the naive models of IV.20, V.3 and V.4 (`Cert/Surface.lean`): `sing_surface`, every
  point of the Veronese surface is singular, and `pt_inj`, the surface is a copy of `ℙ²`
  (`SurfCert`, `veronese_inj`). With six equations the `6 × 6` minors are not written out.
  Singular points are stated with `Matrix.det` (`Model.IsSingDet`, the same as `IsSing` for
  `c ≤ 4`), and a nonzero vector in the left kernel of the Jacobian matrix makes every minor
  vanish (`Model.isSingDet_of_vec`, by Mathlib's `Matrix.exists_vecMul_eq_zero_iff`). Three
  kernel vectors, one nonzero wherever `α`, `β` or `γ` is, cover the whole surface.

The 84 smaller files take a few seconds each and are part of `lake build`. The eight large ones
(II.34, II.35, III.1, III.12, III.13, V.8, V.27, V.28; 0.8–2.5 MB of Lean each) take 25–100 s
and 9–21 GB each in the kernel. Lake would check them in parallel, so they are imported only by
`Cert/ModelsLarge.lean`, and `check-large-certs.sh` builds them one at a time. Not formalized:
the local types (the ADE classification), and that the points of an orbit or a grid are distinct
and number `deg q`.

## The transcription check

`Solutions.lean` is generated by `arithmetica-inventory-solutions.py --lean` (repository root)
from `arithmetica-inventory-solutions.toml`, the numbers of Diophantus' answers as Heath's
translation gives them. Each theorem takes the given numbers, the answer and derived quantities
(`s = x + y + z`, or `k`, `t` of a right triangle) as hypotheses and states the system of the
problem's row of the Book tables, with the square and cube roots as explicit rational witnesses;
`norm_num` proves it over `ℚ`. Answers in terms of a parameter (IV.19 and the lemmas to IV.34–36)
are checked at sample values (`_at1`, …). The text of II.18 repeats the numbers of II.17: its
theorem states that they satisfy the first two equations but not `s = a`. That the systems in the
data file are those of the article's tables is checked by eye: the Python checker prints each next
to the table cell (`results/arithmetica-inventory-solutions.txt`).

## Finite computations

`PointCounts.lean` states the counts of Comp. G7 as numbers of points of projective varieties in
Mathlib's `ℙ k V`, given by their affine cones. V.1 over `𝔽₁₁` is counted by enumerating `𝔽₁₁⁴`
(about 20 s), III.17 by fibres over `(x, y, z)`, where the number of `(u, v, w)` is a product of
numbers of square roots. `Lattices.lean` encodes the discriminant form of `D₅² + A₇ + A₁` with
values in `(1/8)ℤ/ℤ` and `(1/8)ℤ/2ℤ` as multiples of `1/8`; the quotient `h^⊥/⟨h⟩` is identified
by the first isomorphism theorem from a map whose kernel is checked over all 256 elements.

## Not formalized

Everything that needs theory Mathlib lacks (Tier 3 of the plan) stays on paper:
- that the double covers are the quotients `E³/G`, `E³/{±1}` as varieties (the fibres of the
  quotient maps are formalized);
- canonical classes, Kodaira dimension, Hodge numbers, singularity types (the singular loci are
  formalized, the types are not), the discrepancies and lct's of Computation 3.14;
- dimension itself: the certificates give its explicit content (a line in the singular locus, a
  linear space of codimension 2 or a coordinate subspace that is missed, a copy of `ℙ²` in the
  singular locus); also Serre's criterion, which makes the naive models of V.3 and V.4 non-normal;
- unirationality, non-rationality (the "only if" directions of Proposition 3.17, Proposition 3.18)
  and Brauer groups;
- Shioda–Tate, the height pairing, Nikulin's theory, Ekedahl's theorem and Matsusaka–Mumford, which
  connect the finite computations of Computation 3.12 to the surfaces.
