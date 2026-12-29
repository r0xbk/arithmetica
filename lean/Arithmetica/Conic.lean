import Arithmetica.Basic

/-!
# Two parametrizations used throughout

* The conic `U² + V² = 2`, parametrized from its point `(1, 1)`:
  `U = (θ² + 2θ - 1)/(θ² + 1)`, `V = (θ² - 2θ - 1)/(θ² + 1)`, with inverse
  `θ = (V - U)/(U + V - 2)`. Then `U² - V² = 8θ(θ² - 1)/(θ² + 1)²`. It is used for III.19
  (Lemma 3.2(e)) and V.7 (Lemma 3.4).
* Right triangles (Conventions of the inventory): `p = k(t² - 1)`, `b = 2kt`, `h = k(t² + 1)`, with
  inverse `t = (h + p)/b`, `k = b²/(2(h + p))`; the area is `pb/2 = k² t(t² - 1)`.
-/

namespace Arithmetica

variable {K : Type*} [Field K]

/-! ## The conic `U² + V² = 2` -/

/-- The first coordinate of the parametrization of `U² + V² = 2`. -/
def cU (θ : K) : K := (θ ^ 2 + 2 * θ - 1) / (θ ^ 2 + 1)

/-- The second coordinate of the parametrization of `U² + V² = 2`. -/
def cV (θ : K) : K := (θ ^ 2 - 2 * θ - 1) / (θ ^ 2 + 1)

/-- The parametrization lands on `U² + V² = 2`. -/
theorem cU_sq_add_cV_sq {θ : K} (h : θ ^ 2 + 1 ≠ 0) : cU θ ^ 2 + cV θ ^ 2 = 2 := by
  unfold cU cV
  rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero 2 h)]
  ring

/-- `U² - V² = 8θ(θ² - 1)/(θ² + 1)²`. -/
theorem cU_sq_sub_cV_sq (θ : K) :
    cU θ ^ 2 - cV θ ^ 2 = 8 * (θ * (θ ^ 2 - 1)) / (θ ^ 2 + 1) ^ 2 := by
  unfold cU cV
  rw [div_pow, div_pow, div_sub_div_same]
  ring

/-- `U + V - 2 = -4/(θ² + 1)`, which is never zero when `2 ≠ 0`. -/
theorem cU_add_cV_sub_two {θ : K} (h : θ ^ 2 + 1 ≠ 0) :
    cU θ + cV θ - 2 = -4 / (θ ^ 2 + 1) := by
  unfold cU cV
  rw [eq_div_iff h, sub_mul, add_mul, div_mul_cancel₀ _ h, div_mul_cancel₀ _ h]
  ring

/-- The inverse composed with the parametrization is the identity. -/
theorem conic_left_inv {θ : K} (h2 : (2 : K) ≠ 0) (h : θ ^ 2 + 1 ≠ 0) :
    (cV θ - cU θ) / (cU θ + cV θ - 2) = θ := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  rw [cU_add_cV_sub_two h, div_eq_iff (div_ne_zero (neg_ne_zero.2 h4) h)]
  unfold cU cV
  field_simp
  ring

/-- The parametrization composed with the inverse is the identity: a point `(U, V)` of
`U² + V² = 2` with `U + V ≠ 2` is the image of `θ = (V - U)/(U + V - 2)`, and `θ² + 1 ≠ 0`. -/
theorem conic_right_inv {U V : K} (h2 : (2 : K) ≠ 0) (hc : U ^ 2 + V ^ 2 = 2)
    (hD : U + V - 2 ≠ 0) :
    ((V - U) / (U + V - 2)) ^ 2 + 1 ≠ 0 ∧ cU ((V - U) / (U + V - 2)) = U ∧
      cV ((V - U) / (U + V - 2)) = V := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  -- the key identity `θ² + 1 = -4/(U + V - 2)`, from the equation of the conic
  have key : ((V - U) / (U + V - 2)) ^ 2 + 1 = -4 / (U + V - 2) := by
    rw [div_pow, div_add_one (pow_ne_zero 2 hD), div_eq_div_iff (pow_ne_zero 2 hD) hD]
    linear_combination (2 * (U + V - 2)) * hc
  have hθ : ((V - U) / (U + V - 2)) ^ 2 + 1 ≠ 0 := by
    rw [key]; exact div_ne_zero (neg_ne_zero.2 h4) hD
  refine ⟨hθ, ?_, ?_⟩
  · unfold cU
    rw [div_eq_iff hθ, key]
    field_simp
    linear_combination 2 * hc
  · unfold cV
    rw [div_eq_iff hθ, key]
    field_simp
    linear_combination 2 * hc

/-! ## Right triangles -/

/-- The triangle with parameters `(k, t)`: legs `k(t² - 1)`, `2kt`, hypotenuse `k(t² + 1)`. -/
def tri (k t : K) : K × K × K := (k * (t ^ 2 - 1), 2 * k * t, k * (t ^ 2 + 1))

/-- The parametrized triangle is a right triangle. -/
theorem tri_pyth (k t : K) :
    (tri k t).1 ^ 2 + (tri k t).2.1 ^ 2 = (tri k t).2.2 ^ 2 := by
  simp only [tri]; ring

/-- Its area (times 2) is `2k² t(t² - 1)`. -/
theorem tri_area (k t : K) : (tri k t).1 * (tri k t).2.1 = 2 * (k ^ 2 * (t * (t ^ 2 - 1))) := by
  simp only [tri]; ring

/-- Every right triangle with `b ≠ 0` and `h + p ≠ 0` is parametrized, by `t = (h + p)/b` and
`k = b²/(2(h + p))`. -/
theorem tri_right_inv {p b h : K} (h2 : (2 : K) ≠ 0) (hpyth : p ^ 2 + b ^ 2 = h ^ 2)
    (hb : b ≠ 0) (hhp : h + p ≠ 0) :
    tri (b ^ 2 / (2 * (h + p))) ((h + p) / b) = (p, b, h) := by
  simp only [tri, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    linear_combination (-1) * hpyth
  · field_simp
  · field_simp
    linear_combination hpyth

/-- The inverse of the triangle parametrization, on the parameters with `k ≠ 0`, `t ≠ 0`. -/
theorem tri_left_inv {k t : K} (h2 : (2 : K) ≠ 0) (hk : k ≠ 0) (ht : t ≠ 0) :
    ((tri k t).2.1 ^ 2 / (2 * ((tri k t).2.2 + (tri k t).1)),
      ((tri k t).2.2 + (tri k t).1) / (tri k t).2.1) = (k, t) := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  simp only [tri, Prod.mk.injEq]
  constructor
  · rw [show 2 * (k * (t ^ 2 + 1) + k * (t ^ 2 - 1)) = 4 * k * t ^ 2 by ring,
      div_eq_iff (mul_ne_zero (mul_ne_zero h4 hk) (pow_ne_zero 2 ht))]
    ring
  · rw [div_eq_iff (mul_ne_zero (mul_ne_zero h2 hk) ht)]
    ring

end Arithmetica
