import Arithmetica.Problems

/-!
# IV.7: the model `Σ × A¹` and the 3-torsion section (Proposition 3.18, first step)

IV.7 asks for `x³ + m² = d²` and `y² + m² = c³`. The substitution
`m = (t² + 1)s³`, `c = (t² + 1)s²`, `y = tm`, `x = s²X`, `d = s³D` makes it birational over every
field to `Σ × A¹`, where `Σ : D² = X³ + (t² + 1)²` is a surface over the `t`-line, an elliptic
surface whose fibres have `j = 0` (`IV7_birat`). The inverse is `t = y/m`, `s = m/c`.

The point `(0, t² + 1)` is a 3-torsion point of the fibre: on the Weierstrass curve
`D² = X³ + b²` with `b ≠ 0`, the point `(0, b)` has order dividing 3 in Mathlib's group law
(`three_torsion`), over every field of characteristic not 2, in particular over `ℚ(t)` with
`b = t² + 1`. The Brauer-group argument of Proposition 3.18 stays on paper.
-/

namespace Arithmetica

variable {K : Type*} [Field K]

namespace IV7Param

/-- `Σ × A¹`: the points `(t, X, D, s)` with `D² = X³ + (t² + 1)²`. -/
def src : Set (K × K × K × K) :=
  {(t, X, D, _s) : K × K × K × K | D ^ 2 = X ^ 3 + (t ^ 2 + 1) ^ 2}

/-- The points of `Σ × A¹` with `s ≠ 0` and `t² + 1 ≠ 0`. -/
def dom : Set (K × K × K × K) := {(t, _X, _D, s) : K × K × K × K | s ≠ 0 ∧ t ^ 2 + 1 ≠ 0}

/-- The solutions of IV.7, in the order of `IV7 x y m c d`. -/
def sol : Set (K × K × K × K × K) := {(x, y, m, c, d) | IV7 x y m c d}

/-- The solutions with `m ≠ 0` and `c ≠ 0`. -/
def cod₀ : Set (K × K × K × K × K) := {(_x, _y, m, c, _d) : K × K × K × K × K | m ≠ 0 ∧ c ≠ 0}

/-- The map `(t, X, D, s) ↦ (s²X, t(t² + 1)s³, (t² + 1)s³, (t² + 1)s², s³D)`. -/
def toFun : K × K × K × K → K × K × K × K × K
  | (t, X, D, s) =>
    (s ^ 2 * X, t * ((t ^ 2 + 1) * s ^ 3), (t ^ 2 + 1) * s ^ 3, (t ^ 2 + 1) * s ^ 2, s ^ 3 * D)

/-- The inverse `(x, y, m, c, d) ↦ (y/m, xc²/m², dc³/m³, m/c)`. -/
def invFun : K × K × K × K × K → K × K × K × K
  | (x, y, m, c, d) => (y / m, x * c ^ 2 / m ^ 2, d * c ^ 3 / m ^ 3, m / c)

end IV7Param

open IV7Param in
/-- Proposition 3.18, first step: IV.7 is birational over every field to `Σ × A¹`,
`Σ : D² = X³ + (t² + 1)²`. -/
theorem IV7_birat :
    IsBirat (src (K := K)) dom sol (cod₀ ∩ invFun ⁻¹' dom) toFun invFun := by
  apply IsBirat.of_inv
  · rintro ⟨t, X, D, s⟩ hS ⟨hs, ht⟩
    change D ^ 2 = X ^ 3 + (t ^ 2 + 1) ^ 2 at hS
    refine ⟨⟨?_, by ring⟩, mul_ne_zero ht (pow_ne_zero 3 hs), mul_ne_zero ht (pow_ne_zero 2 hs)⟩
    linear_combination (-s ^ 6) * hS
  · rintro ⟨t, X, D, s⟩ - ⟨hs, ht⟩
    simp only [toFun, invFun, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp
  · rintro ⟨x, y, m, c, d⟩ ⟨h1, h2⟩ ⟨hm, hc⟩ -
    change (d * c ^ 3 / m ^ 3) ^ 2 = (x * c ^ 2 / m ^ 2) ^ 3 + ((y / m) ^ 2 + 1) ^ 2
    field_simp
    linear_combination (-c ^ 6) * h1 - m ^ 2 * (c ^ 3 + y ^ 2 + m ^ 2) * h2
  · rintro ⟨x, y, m, c, d⟩ ⟨h1, h2⟩ ⟨hm, hc⟩ -
    simp only [invFun, toFun, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · field_simp
    · field_simp; linear_combination y * h2
    · field_simp; linear_combination h2
    · field_simp; linear_combination h2
    · field_simp

/-! ## The 3-torsion point -/

/-- The Weierstrass curve `D² = X³ + b²`. -/
def Wb (b : K) : WeierstrassCurve K := ⟨0, 0, 0, 0, b ^ 2⟩

/-- `(0, b)` is a nonsingular point of `D² = X³ + b²` when `2b ≠ 0`. -/
theorem Wb_nonsingular {b : K} (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) :
    (Wb b).toAffine.Nonsingular 0 b := by
  rw [WeierstrassCurve.Affine.nonsingular_iff']
  refine ⟨?_, Or.inr ?_⟩
  · rw [WeierstrassCurve.Affine.equation_iff]; simp [Wb]
  · simp only [Wb, mul_zero, add_zero, ne_eq]; exact mul_ne_zero h2 hb

/-- Proposition 3.18: the point `(0, b)` of `D² = X³ + b²` (for `Σ`, `b = t² + 1`) is a
3-torsion point: `P + P = -P`, since the tangent at `P` is the flex line `D = b`. -/
theorem three_torsion [DecidableEq K] {b : K} (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) :
    (3 : ℕ) • (WeierstrassCurve.Affine.Point.some (W' := (Wb b).toAffine) 0 b
      (Wb_nonsingular h2 hb)) = 0 := by
  set P := WeierstrassCurve.Affine.Point.some (W' := (Wb b).toAffine) 0 b (Wb_nonsingular h2 hb)
  have hy : b ≠ (Wb b).toAffine.negY 0 b := by
    simp only [WeierstrassCurve.Affine.negY, Wb]
    intro h; apply mul_ne_zero h2 hb; linear_combination h
  -- `P + P = -P`: the slope at `P` is `0`, so `2P = -(0, b)`
  have hP : P + P = -P := by
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne' hy]
    congr 1
    simp only [P, WeierstrassCurve.Affine.Point.some.injEq]
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy]
    simp [Wb]
  rw [show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul, two_nsmul, hP, neg_add_cancel]

end Arithmetica
