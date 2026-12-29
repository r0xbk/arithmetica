# Lean formalization of the inventory: explicit algebra

Lean 4 proofs of the explicit algebra behind the claims of `arithmetica-inventory.typ`: Tier 1 of
`arithmetica-inventory-lean-plan.md`, items 1 to 8 (item 9 needs a data file of Diophantus'
solutions). Lean v4.36.0, Mathlib v4.36.0.

```sh
cd lean
lake exe cache get          # prebuilt Mathlib, once
lake build                  # the library, about a minute after the cache
lake env lean Axioms.lean   # the axioms of every theorem
```

`Axioms.lean` prints `#print axioms` for every theorem of the library (138 in all). Each depends at
most on `propext`, `Classical.choice` and `Quot.sound`. Nothing uses `sorry` or `native_decide`.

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
| Computations 3.7, 3.13–3.15 | `Identities.lean` | `F3_sub`, `V3_node_point`, `V3_node_local`, `III12_diag`, `X24_Q12`, `X24_Lambda`, `X24_planes`, `X24_degenerate`, `IV20_x1sq`, `IV20_Dm`, `IV20_fibre`, `IV20_V3`, `IV20_lin`, `V5_PQR`, `tri_swap`, `tri_perim` |

Two results go beyond the wording of the article:
- `F3_sub`: near the nodes of V.3, `u² - v² = (r² - o²)(q² - a)` holds exactly, not only to first
  order.
- `three_torsion`: the 3-torsion point of Proposition 3.18 is checked in Mathlib's group law on
  Weierstrass curves.

## Not formalized

Everything that needs theory Mathlib lacks (Tier 3 of the plan) stays on paper:
- that the double covers are the quotients `E³/G`, `E³/{±1}` as varieties (the fibres of the
  quotient maps are formalized);
- canonical classes, Kodaira dimension, Hodge numbers, singularity types;
- unirationality and non-rationality, Brauer groups.

III.12 ≅ V.27 (Lemma 3.1, Computation 3.15) is Tier 2 (item 13).
