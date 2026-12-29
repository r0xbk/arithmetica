import Arithmetica.Conic
import Arithmetica.Problems

/-!
# Lemma I to VI.12 is an elliptic ruled surface (Lemma 3.6)

With the triangle `(p, b, h) = (k(t² - 1), 2kt, k(t² + 1))`: `b = β²` means `k = 2tμ²` with
`β = 2tμ`; then `b - p = α²` means `α = μσ` with `σ² = 2t(1 + 2t - t²)`, the curve `C`; and
`A + p = γ²` means `γ = μν` with `ν² = 2t(t² - 1)(2t²μ² + 1)`, a conic over `C`. Over a field
with `r² = -2` the conic has the point `μ₀ = 1/(tr)`, `ν = 0`, and the lines `ν = λ(μ - μ₀)`
through it give `μ = μ₀(λ² + c)/(λ² - c)` with `c = 4t³(t² - 1)`. So the surface is birational to
`C × A¹` with coordinates `(t, σ, λ)` (`LemI_VI12_birat`).

`C` has genus 1: `(t, σ) ↦ (-2t, 2σ)` takes it to `Y² = X³ + 4X² - 4X`, whose discriminant is
`2¹³` (`C_iso`, `C_disc`), so it is an elliptic curve in characteristic not 2 (`C_isElliptic`).
-/

namespace Arithmetica

variable {K : Type*} [Field K]

namespace LemIVI12Param

/-- `f(t) = 2t(1 + 2t - t²)`: the curve `C : σ² = f(t)`. -/
def f (t : K) : K := 2 * t * (1 + 2 * t - t ^ 2)

/-- The point `μ₀ = 1/(tr)` of the conic, `r² = -2`. -/
def μ0 (r t : K) : K := 1 / (t * r)

/-- `c = 4t³(t² - 1)`, so that the conic is `ν² = c(μ² - μ₀²)`. -/
def cc (t : K) : K := 4 * t ^ 3 * (t ^ 2 - 1)

/-- The second intersection `μ = μ₀(λ² + c)/(λ² - c)` of the line of slope `λ` with the conic. -/
def μP (r t l : K) : K := μ0 r t * (l ^ 2 + cc t) / (l ^ 2 - cc t)

/-- `ν = λ(μ - μ₀)`. -/
def νP (r t l : K) : K := l * (μP r t l - μ0 r t)

/-- `C × A¹`. -/
def src : Set (K × K × K) := {(t, σ, _l) : K × K × K | σ ^ 2 = f t}

/-- The parameters with `t ≠ 0`, `t² ≠ 1`, `λ² ≠ ±c`. -/
def dom : Set (K × K × K) :=
  {(t, _σ, l) : K × K × K | t ≠ 0 ∧ t ^ 2 - 1 ≠ 0 ∧ l ^ 2 - cc t ≠ 0 ∧ l ^ 2 + cc t ≠ 0}

/-- The solutions of Lemma I to VI.12. -/
def sol : Set (K × K × K × K × K × K) := {(p, b, h, α, β, γ) | LemI_VI12 p b h α β γ}

/-- The map `(t, σ, λ) ↦ (p, b, h, α, β, γ)` with `k = 2tμ²`. -/
def toFun (r : K) : K × K × K → K × K × K × K × K × K
  | (t, σ, l) =>
    (2 * t * μP r t l ^ 2 * (t ^ 2 - 1), 2 * (2 * t * μP r t l ^ 2) * t,
      2 * t * μP r t l ^ 2 * (t ^ 2 + 1), μP r t l * σ, 2 * t * μP r t l, μP r t l * νP r t l)

/-- The inverse: `t = (h + p)/b`, `μ = β/(2t)`, `σ = α/μ`, `λ = (γ/μ)/(μ - μ₀)`. -/
def invFun (r : K) : K × K × K × K × K × K → K × K × K
  | (p, b, h, α, β, γ) =>
    ((h + p) / b, α / (β / (2 * ((h + p) / b))),
      γ / (β / (2 * ((h + p) / b))) / (β / (2 * ((h + p) / b)) - μ0 r ((h + p) / b)))

/-- The solutions where the inverse is defined. -/
def cod₀ (r : K) : Set (K × K × K × K × K × K) :=
  {(p, b, h, _α, β, _γ) : K × K × K × K × K × K | b ≠ 0 ∧ h + p ≠ 0 ∧ β ≠ 0 ∧
    β / (2 * ((h + p) / b)) - μ0 r ((h + p) / b) ≠ 0}

variable {r : K}

/-- `r ≠ 0` when `r² = -2` and `2 ≠ 0`. -/
theorem r_ne (h2 : (2 : K) ≠ 0) (hr : r ^ 2 = -2) : r ≠ 0 := by
  rintro rfl; exact h2 (by linear_combination hr)

/-- `2t²μ₀² = -1`. -/
theorem μ0_sq {t : K} (h2 : (2 : K) ≠ 0) (hr : r ^ 2 = -2) (ht : t ≠ 0) :
    2 * t ^ 2 * μ0 r t ^ 2 = -1 := by
  have := r_ne h2 hr
  unfold μ0; field_simp; linear_combination hr

/-- The line parametrization lands on the conic `ν² = 2t(t² - 1)(2t²μ² + 1)`. -/
theorem conic_eq {t l : K} (h2 : (2 : K) ≠ 0) (hr : r ^ 2 = -2) (ht : t ≠ 0)
    (hY : l ^ 2 - cc t ≠ 0) :
    νP r t l ^ 2 = 2 * t * (t ^ 2 - 1) * (2 * t ^ 2 * μP r t l ^ 2 + 1) := by
  have hμ0 := μ0_sq h2 hr ht
  unfold νP μP
  unfold cc at hY ⊢
  field_simp
  linear_combination (32 * l ^ 2 * t ^ 4 * (t ^ 2 - 1) ^ 2 -
    2 * t * (t ^ 2 - 1) * (l ^ 2 + 4 * t ^ 3 * (t ^ 2 - 1)) ^ 2) * hμ0

/-- The inverse of the line parametrization: a point `(μ, ν)` of the conic with `μ ≠ μ₀` is the
point of slope `λ = ν/(μ - μ₀)`. -/
theorem conic_inv {t μ ν : K} (h2 : (2 : K) ≠ 0) (hr : r ^ 2 = -2) (ht : t ≠ 0)
    (hc : ν ^ 2 = 2 * t * (t ^ 2 - 1) * (2 * t ^ 2 * μ ^ 2 + 1)) (hne : μ - μ0 r t ≠ 0)
    (hY : (ν / (μ - μ0 r t)) ^ 2 - cc t ≠ 0) :
    μP r t (ν / (μ - μ0 r t)) = μ ∧ νP r t (ν / (μ - μ0 r t)) = ν := by
  have hμ0 := μ0_sq h2 hr ht
  set L := ν / (μ - μ0 r t)
  have hL : L * (μ - μ0 r t) = ν := div_mul_cancel₀ _ hne
  -- `μ(λ² - c) = μ₀(λ² + c)`
  have key : μ * (L ^ 2 - cc t) = μ0 r t * (L ^ 2 + cc t) := by
    apply mul_left_cancel₀ hne
    unfold cc
    linear_combination (L * (μ - μ0 r t) + ν) * hL + hc + 2 * t * (t ^ 2 - 1) * hμ0
  have e : μP r t L = μ := by
    unfold μP; rw [div_eq_iff hY]; linear_combination -key
  exact ⟨e, by unfold νP; rw [e]; exact hL⟩

end LemIVI12Param

open LemIVI12Param in
/-- Lemma 3.6: over every field of characteristic not 2 that contains `r` with `r² = -2`, the
surface of Lemma I to VI.12 is birational to `C × A¹`, `C : σ² = 2t(1 + 2t - t²)`. -/
theorem LemI_VI12_birat {r : K} (h2 : (2 : K) ≠ 0) (hr : r ^ 2 = -2) :
    IsBirat (src (K := K)) dom sol (cod₀ r ∩ invFun r ⁻¹' dom) (toFun r) (invFun r) := by
  have h4 := four_ne_zero_of_two h2
  have hr0 := r_ne h2 hr
  -- facts about the parametrization at a parameter `(t, σ, λ)` of the domain
  have aux : ∀ {t l : K}, t ≠ 0 → t ^ 2 - 1 ≠ 0 → l ^ 2 - cc t ≠ 0 → l ^ 2 + cc t ≠ 0 →
      μP r t l ≠ 0 ∧ μP r t l - μ0 r t ≠ 0 ∧
      (2 * t * μP r t l ^ 2 * (t ^ 2 + 1) + 2 * t * μP r t l ^ 2 * (t ^ 2 - 1)) /
        (2 * (2 * t * μP r t l ^ 2) * t) = t ∧ 2 * t * μP r t l / (2 * t) = μP r t l := by
    intro t l ht ht1 hY hX
    have hμ0 : μ0 r t ≠ 0 := one_div_ne_zero (mul_ne_zero ht hr0)
    have hμ : μP r t l ≠ 0 := div_ne_zero (mul_ne_zero hμ0 hX) hY
    have hc : cc t ≠ 0 := mul_ne_zero (mul_ne_zero h4 (pow_ne_zero 3 ht)) ht1
    refine ⟨hμ, ?_, by field_simp; ring, by field_simp⟩
    -- `μ - μ₀ = 2cμ₀/(λ² - c)`
    rw [show μP r t l - μ0 r t = 2 * cc t * μ0 r t / (l ^ 2 - cc t) by unfold μP; field_simp; ring]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero h2 hc) hμ0) hY
  apply IsBirat.of_inv
  · -- the map lands on Lemma I to VI.12
    rintro ⟨t, σ, l⟩ hσ ⟨ht, ht1, hY, hX⟩
    change σ ^ 2 = f t at hσ
    obtain ⟨hμ, hne, htI, hβI⟩ := aux ht ht1 hY hX
    have hcon := conic_eq h2 hr ht hY
    unfold f at hσ
    refine ⟨⟨by ring, ?_, by ring, ?_⟩, ?_, ?_, ?_, ?_⟩
    · linear_combination (-(μP r t l) ^ 2) * hσ
    · linear_combination (-2 * μP r t l ^ 2) * hcon
    · exact mul_ne_zero (mul_ne_zero h2 (mul_ne_zero (mul_ne_zero h2 ht) (pow_ne_zero 2 hμ))) ht
    · rw [show 2 * t * μP r t l ^ 2 * (t ^ 2 + 1) + 2 * t * μP r t l ^ 2 * (t ^ 2 - 1) =
        4 * t ^ 3 * μP r t l ^ 2 by ring]
      exact mul_ne_zero (mul_ne_zero h4 (pow_ne_zero 3 ht)) (pow_ne_zero 2 hμ)
    · exact mul_ne_zero (mul_ne_zero h2 ht) hμ
    · change 2 * t * μP r t l / (2 * ((2 * t * μP r t l ^ 2 * (t ^ 2 + 1) +
        2 * t * μP r t l ^ 2 * (t ^ 2 - 1)) / (2 * (2 * t * μP r t l ^ 2) * t))) -
        μ0 r ((2 * t * μP r t l ^ 2 * (t ^ 2 + 1) + 2 * t * μP r t l ^ 2 * (t ^ 2 - 1)) /
        (2 * (2 * t * μP r t l ^ 2) * t)) ≠ 0
      rw [htI, hβI]; exact hne
  · -- `invFun ∘ toFun = id`
    rintro ⟨t, σ, l⟩ - ⟨ht, ht1, hY, hX⟩
    obtain ⟨hμ, hne, htI, hβI⟩ := aux ht ht1 hY hX
    simp only [toFun, invFun, htI, hβI, Prod.mk.injEq, true_and]
    constructor
    · field_simp
    · unfold νP; field_simp
  · -- `invFun` lands on `C × A¹`
    rintro ⟨p, b, h, α, β, γ⟩ ⟨hpy, hα, hβ, -⟩ ⟨hb, hhp, hβ0, -⟩ ⟨ht, -, -, -⟩
    have e := tri_right_inv h2 hpy hb hhp
    have ht' : (h + p) / b ≠ 0 := ht
    change (α / (β / (2 * ((h + p) / b)))) ^ 2 = f ((h + p) / b)
    simp only [tri, Prod.mk.injEq] at e
    generalize (h + p) / b = T at e ht' ⊢
    generalize b ^ 2 / (2 * (h + p)) = k at e
    obtain ⟨ep, eb, -⟩ := e
    rw [← eb, ← ep] at hα
    rw [← eb] at hβ
    unfold f
    field_simp
    linear_combination (-2 * T) * hα + (1 + 2 * T - T ^ 2) * hβ
  · -- `toFun ∘ invFun = id` on the solutions
    rintro ⟨p, b, h, α, β, γ⟩ ⟨hpy, hα, hβ, hγ⟩ ⟨hb, hhp, hβ0, hne⟩ ⟨ht, -, hY, -⟩
    have e := tri_right_inv h2 hpy hb hhp
    have ht' : (h + p) / b ≠ 0 := ht
    have hne' : β / (2 * ((h + p) / b)) - μ0 r ((h + p) / b) ≠ 0 := hne
    have hY' : (γ / (β / (2 * ((h + p) / b))) / (β / (2 * ((h + p) / b)) - μ0 r ((h + p) / b)))
        ^ 2 - cc ((h + p) / b) ≠ 0 := hY
    change toFun r ((h + p) / b, α / (β / (2 * ((h + p) / b))),
      γ / (β / (2 * ((h + p) / b))) / (β / (2 * ((h + p) / b)) - μ0 r ((h + p) / b))) =
      (p, b, h, α, β, γ)
    simp only [tri, Prod.mk.injEq] at e
    generalize (h + p) / b = T at e ht' hne' hY' ⊢
    generalize b ^ 2 / (2 * (h + p)) = k at e
    obtain ⟨ep, eb, eh⟩ := e
    -- `k = 2Tμ²` with `μ = β/(2T)`
    have hk2 : 2 * T * (β / (2 * T)) ^ 2 = k := by
      field_simp; linear_combination (-1) * hβ - eb
    set μ := β / (2 * T) with hμ_def
    have hμ0 : μ ≠ 0 := div_ne_zero hβ0 (mul_ne_zero h2 ht')
    -- the point `(μ, γ/μ)` lies on the conic
    have hcon : (γ / μ) ^ 2 = 2 * T * (T ^ 2 - 1) * (2 * T ^ 2 * μ ^ 2 + 1) := by
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hμ0)]
      apply mul_left_cancel₀ h2
      rw [← ep, ← eb, ← hk2] at hγ
      linear_combination (-1) * hγ
    obtain ⟨eμ, eν⟩ := conic_inv h2 hr ht' hcon hne' hY'
    simp only [toFun, eμ, eν, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hk2]; exact ep
    · rw [hk2]; exact eb
    · rw [hk2]; exact eh
    · field_simp
    · rw [hμ_def]; field_simp
    · field_simp

/-! ## The curve `C` has genus 1 -/

/-- Lemma 3.6: `(t, σ) ↦ (X, Y) = (-2t, 2σ)` takes `C : σ² = 2t(1 + 2t - t²)` to
`Y² = X³ + 4X² - 4X`. -/
theorem C_iso {t σ : K} (h2 : (2 : K) ≠ 0) :
    σ ^ 2 = 2 * t * (1 + 2 * t - t ^ 2) ↔
      (2 * σ) ^ 2 = (-2 * t) ^ 3 + 4 * (-2 * t) ^ 2 - 4 * (-2 * t) := by
  constructor
  · intro h; linear_combination 4 * h
  · intro h
    apply mul_left_cancel₀ (four_ne_zero_of_two h2)
    linear_combination h

/-- The Weierstrass curve `Y² = X³ + 4X² - 4X`. -/
def WC : WeierstrassCurve K := ⟨0, 4, 0, -4, 0⟩

/-- Its discriminant is `2¹³`. -/
theorem C_disc : (WC : WeierstrassCurve K).Δ = 2 ^ 13 := by
  simp only [WC, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- Lemma 3.6: in characteristic not 2, `C` is an elliptic curve (genus 1). -/
theorem C_isElliptic (h2 : (2 : K) ≠ 0) : (WC : WeierstrassCurve K).IsElliptic :=
  ⟨by rw [C_disc]; exact (pow_ne_zero 13 h2).isUnit⟩

end Arithmetica
