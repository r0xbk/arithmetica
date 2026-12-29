import Arithmetica.EllipticModels

/-!
# V.7, Lemma II to V.7 and V.8: the Kummer model (Lemma 3.4)

* V.7 asks for `xᵢ² ± s = □` (`i = 0, 1, 2`, `s = ∑ xᵢ`). As in Lemma 3.2(e), `(uᵢ/xᵢ, vᵢ/xᵢ)`
  lies on `U² + V² = 2`, so `uᵢ/xᵢ = U(θᵢ)`, `vᵢ/xᵢ = V(θᵢ)`, and then
  `2s/xᵢ² = U² - V² = 8g(θᵢ)/(θᵢ² + 1)²`. So `g(θᵢ) = s(θᵢ² + 1)²/(4xᵢ²)`, and
  `g(θ₀)g(θ₁)`, `g(θ₀)g(θ₂)` are squares. Conversely the square roots `w₂`, `w₃` determine the
  `xᵢ` and `s`. So V.7 is birational to the Kummer model `w₂² = g(θ₀)g(θ₁)`, `w₃² = g(θ₀)g(θ₂)`
  (`V7_birat`).
* Lemma II to V.7 asks for three right triangles of equal area. With the triangles `tri kᵢ tᵢ`
  the areas are `kᵢ² g(tᵢ)`, so equal areas mean that `g(t₀)g(t₁)`, `g(t₀)g(t₂)` are squares,
  and then `k₁`, `k₂` are determined by `k₀`: the problem is birational to the Kummer model times
  a line (`LemII_birat`). Taking the triangles up to a common scaling removes the line.
* V.8 (Lemma 3.4(b)): `V8_q` and `V8_unique`.

The Kummer model is the quotient of `E³`, `E : y² = g(x)`, by `±1` (`quotK_mem`, `quotK_fibre`).
-/

namespace Arithmetica

variable {K : Type*} [Field K]

/-- The Kummer model of Lemma 3.4(a): `w₂² = g(θ₀)g(θ₁)` and `w₃² = g(θ₀)g(θ₂)`. -/
def KM : Set ((Fin 3 → K) × K × K) :=
  {(θ, w₂, w₃) : (Fin 3 → K) × K × K |
    w₂ ^ 2 = gm (θ 0) * gm (θ 1) ∧ w₃ ^ 2 = gm (θ 0) * gm (θ 2)}

/-- On the Kummer model with `w₂ ≠ 0`: `g(θ₀) ≠ 0`. -/
theorem KM_g0 {θ : Fin 3 → K} {w₂ : K} (hw : w₂ ^ 2 = gm (θ 0) * gm (θ 1)) (h : w₂ ≠ 0) :
    gm (θ 0) ≠ 0 := by
  intro h0; rw [h0, zero_mul] at hw; exact h (pow_eq_zero_iff two_ne_zero |>.1 hw)

namespace V7Param

/-- The ratios `eᵢ = (1, g₀/w₂, g₀/w₃)`: then `eᵢ² g(θᵢ) = g(θ₀)` for all `i`. -/
def e (θ : Fin 3 → K) (w₂ w₃ : K) : Fin 3 → K := ![1, gm (θ 0) / w₂, gm (θ 0) / w₃]

/-- `N = ∑ (θᵢ² + 1) eᵢ`. -/
def N (θ : Fin 3 → K) (w₂ w₃ : K) : K := ∑ i, (θ i ^ 2 + 1) * e θ w₂ w₃ i

/-- The numbers `xᵢ = N(θᵢ² + 1)eᵢ/(4g(θ₀))`; their sum is `s = N²/(4g(θ₀))`. -/
def xP (θ : Fin 3 → K) (w₂ w₃ : K) (i : Fin 3) : K :=
  N θ w₂ w₃ * ((θ i ^ 2 + 1) * e θ w₂ w₃ i) / (4 * gm (θ 0))

/-- The map from the Kummer model to V.7: `uᵢ = xᵢ U(θᵢ)`, `vᵢ = xᵢ V(θᵢ)`. -/
def toFun : (Fin 3 → K) × K × K → (Fin 3 → K) × (Fin 3 → K) × (Fin 3 → K)
  | (θ, w₂, w₃) =>
    (xP θ w₂ w₃, fun i => xP θ w₂ w₃ i * cU (θ i), fun i => xP θ w₂ w₃ i * cV (θ i))

/-- The parameters `θᵢ = (vᵢ - uᵢ)/(uᵢ + vᵢ - 2xᵢ)` of the points `(uᵢ/xᵢ, vᵢ/xᵢ)` of the
conic. -/
def θI (x u v : Fin 3 → K) : Fin 3 → K := fun i => (v i - u i) / (u i + v i - 2 * x i)

/-- The square roots `w_j = g(θ₀) x₀ (θ_j² + 1)/(x_j (θ₀² + 1))`. -/
def wI (x θ : Fin 3 → K) (j : Fin 3) : K :=
  gm (θ 0) * x 0 * (θ j ^ 2 + 1) / (x j * (θ 0 ^ 2 + 1))

/-- The map from V.7 to the Kummer model. -/
def invFun : (Fin 3 → K) × (Fin 3 → K) × (Fin 3 → K) → (Fin 3 → K) × K × K
  | (x, u, v) => (θI x u v, wI x (θI x u v) 1, wI x (θI x u v) 2)

/-- The solutions of V.7. -/
def sol : Set ((Fin 3 → K) × (Fin 3 → K) × (Fin 3 → K)) := {(x, u, v) | V7 x u v}

/-- The points of the Kummer model where the map is defined. -/
def dom : Set ((Fin 3 → K) × K × K) :=
  {(θ, w₂, w₃) : (Fin 3 → K) × K × K |
    (∀ i, θ i ^ 2 + 1 ≠ 0) ∧ w₂ ≠ 0 ∧ w₃ ≠ 0 ∧ N θ w₂ w₃ ≠ 0}

/-- The solutions with `xᵢ ≠ 0`, `uᵢ + vᵢ ≠ 2xᵢ` and `s ≠ 0`. -/
def cod₀ : Set ((Fin 3 → K) × (Fin 3 → K) × (Fin 3 → K)) :=
  {(x, u, v) : (Fin 3 → K) × (Fin 3 → K) × (Fin 3 → K) |
    (∀ i, x i ≠ 0) ∧ (∀ i, u i + v i - 2 * x i ≠ 0) ∧ ∑ j, x j ≠ 0}

/-- `eᵢ² g(θᵢ) = g(θ₀)` on the Kummer model. -/
theorem e_sq {θ : Fin 3 → K} {w₂ w₃ : K} (hw₂ : w₂ ^ 2 = gm (θ 0) * gm (θ 1))
    (hw₃ : w₃ ^ 2 = gm (θ 0) * gm (θ 2)) (h₂ : w₂ ≠ 0) (h₃ : w₃ ≠ 0) (i : Fin 3) :
    e θ w₂ w₃ i ^ 2 * gm (θ i) = gm (θ 0) := by
  fin_cases i
  · simp [e]
  · simp only [e]; simp; field_simp; linear_combination (-gm (θ 0)) * hw₂
  · simp only [e]; simp; field_simp; linear_combination (-gm (θ 0)) * hw₃

/-- The sum of the `xᵢ` is `N²/(4g(θ₀))`. -/
theorem sum_xP (θ : Fin 3 → K) (w₂ w₃ : K) :
    ∑ j, xP θ w₂ w₃ j = N θ w₂ w₃ ^ 2 / (4 * gm (θ 0)) := by
  simp only [xP]
  rw [← Finset.sum_div, ← Finset.mul_sum]
  unfold N; ring

/-- On a solution of V.7 with `xᵢ ≠ 0` and `uᵢ + vᵢ ≠ 2xᵢ`, the recovered parameters
`θᵢ` satisfy `U(θᵢ) = uᵢ/xᵢ`, `V(θᵢ) = vᵢ/xᵢ`, and `g(θᵢ) = s(θᵢ² + 1)²/(4xᵢ²)`. -/
theorem inv_aux (h2 : (2 : K) ≠ 0) {x u v : Fin 3 → K} (hsol : V7 x u v) (hx : ∀ i, x i ≠ 0)
    (hD : ∀ i, u i + v i - 2 * x i ≠ 0) (i : Fin 3) :
    θI x u v i ^ 2 + 1 ≠ 0 ∧ cU (θI x u v i) = u i / x i ∧ cV (θI x u v i) = v i / x i ∧
      gm (θI x u v i) = (∑ j, x j) * (θI x u v i ^ 2 + 1) ^ 2 / (4 * x i ^ 2) := by
  have hxi := hx i
  -- the point `(uᵢ/xᵢ, vᵢ/xᵢ)` lies on `U² + V² = 2`
  have hc : (u i / x i) ^ 2 + (v i / x i) ^ 2 = 2 := by
    field_simp; linear_combination -((hsol i).1 + (hsol i).2)
  have hD' : u i / x i + v i / x i - 2 ≠ 0 := by
    rw [← mul_ne_zero_iff_right hxi]; field_simp; convert hD i using 1; ring
  have hθ : θI x u v i = (v i / x i - u i / x i) / (u i / x i + v i / x i - 2) := by
    simp only [θI]; rw [div_eq_div_iff (hD i) hD']; field_simp
  obtain ⟨h1, hU, hV⟩ := conic_right_inv h2 hc hD'
  rw [← hθ] at h1 hU hV
  refine ⟨h1, hU, hV, ?_⟩
  -- `8g(θ)/(θ² + 1)² = U² - V² = (uᵢ² - vᵢ²)/xᵢ² = 2s/xᵢ²`
  have hφ := cU_sq_sub_cV_sq (θI x u v i)
  rw [hU, hV] at hφ
  have h4 := four_ne_zero_of_two h2
  rw [eq_div_iff (mul_ne_zero h4 (pow_ne_zero 2 hxi))]
  field_simp at hφ
  apply mul_left_cancel₀ h2
  unfold gm
  linear_combination (-1) * hφ + (θI x u v i ^ 2 + 1) ^ 2 * (-(hsol i).1 + (hsol i).2)

end V7Param

open V7Param in
/-- Lemma 3.4(a): V.7 is birational, over every field of characteristic not 2, to the Kummer
model `w₂² = g(θ₀)g(θ₁)`, `w₃² = g(θ₀)g(θ₂)`. -/
theorem V7_birat (h2 : (2 : K) ≠ 0) :
    IsBirat (KM (K := K)) dom sol (cod₀ ∩ invFun ⁻¹' dom) toFun invFun := by
  have h4 := four_ne_zero_of_two h2
  apply IsBirat.of_inv
  · -- the map lands on V.7
    rintro ⟨θ, w₂, w₃⟩ ⟨hw₂, hw₃⟩ ⟨hθ, h₂, h₃, hN⟩
    have hg0 := KM_g0 hw₂ h₂
    have he := e_sq hw₂ hw₃ h₂ h₃
    have he0 : ∀ i, e θ w₂ w₃ i ≠ 0 := fun i h => hg0 (by rw [← he i, h]; ring)
    have hx0 : ∀ i, xP θ w₂ w₃ i ≠ 0 := fun i =>
      div_ne_zero (mul_ne_zero hN (mul_ne_zero (hθ i) (he0 i))) (mul_ne_zero h4 hg0)
    have hsum := sum_xP θ w₂ w₃
    refine ⟨fun i => ?_, hx0, fun i => ?_, ?_⟩
    · -- `xᵢ² · 4g(θᵢ)/(θᵢ² + 1)² = s`
      have hx2 : xP θ w₂ w₃ i ^ 2 * (4 * gm (θ i) / (θ i ^ 2 + 1) ^ 2) =
          N θ w₂ w₃ ^ 2 / (4 * gm (θ 0)) := by
        have hi := hθ i
        unfold xP
        field_simp
        linear_combination he i
      have hU := cU_sq_add_cV_sq (hθ i)
      have hφ : cU (θ i) ^ 2 - cV (θ i) ^ 2 = 8 * gm (θ i) / (θ i ^ 2 + 1) ^ 2 :=
        cU_sq_sub_cV_sq _
      change xP θ w₂ w₃ i ^ 2 + ∑ j, xP θ w₂ w₃ j = (xP θ w₂ w₃ i * cU (θ i)) ^ 2 ∧
        xP θ w₂ w₃ i ^ 2 - ∑ j, xP θ w₂ w₃ j = (xP θ w₂ w₃ i * cV (θ i)) ^ 2
      rw [hsum]
      constructor
      · apply mul_left_cancel₀ h2
        linear_combination (-2) * hx2 - xP θ w₂ w₃ i ^ 2 * hφ - xP θ w₂ w₃ i ^ 2 * hU
      · apply mul_left_cancel₀ h2
        linear_combination 2 * hx2 + xP θ w₂ w₃ i ^ 2 * hφ - xP θ w₂ w₃ i ^ 2 * hU
    · -- `uᵢ + vᵢ - 2xᵢ = xᵢ(U + V - 2) = -4xᵢ/(θᵢ² + 1)`
      change xP θ w₂ w₃ i * cU (θ i) + xP θ w₂ w₃ i * cV (θ i) - 2 * xP θ w₂ w₃ i ≠ 0
      rw [show ∀ c a b : K, c * a + c * b - 2 * c = c * (a + b - 2) by intros; ring,
        cU_add_cV_sub_two (hθ i)]
      exact mul_ne_zero (hx0 i) (div_ne_zero (neg_ne_zero.2 h4) (hθ i))
    · rw [hsum]; exact div_ne_zero (pow_ne_zero 2 hN) (mul_ne_zero h4 hg0)
  · -- `invFun ∘ toFun = id`
    rintro ⟨θ, w₂, w₃⟩ ⟨hw₂, hw₃⟩ ⟨hθ, h₂, h₃, hN⟩
    have hg0 := KM_g0 hw₂ h₂
    have he0 : ∀ i, e θ w₂ w₃ i ≠ 0 := fun i h =>
      hg0 (by rw [← e_sq hw₂ hw₃ h₂ h₃ i, h]; ring)
    have hx0 : ∀ i, xP θ w₂ w₃ i ≠ 0 := fun i =>
      div_ne_zero (mul_ne_zero hN (mul_ne_zero (hθ i) (he0 i))) (mul_ne_zero h4 hg0)
    have hθI : θI (xP θ w₂ w₃) (fun i => xP θ w₂ w₃ i * cU (θ i))
        (fun i => xP θ w₂ w₃ i * cV (θ i)) = θ := by
      funext i
      simp only [θI]
      rw [show ∀ c a b : K, c * b - c * a = c * (b - a) by intros; ring,
        show ∀ c a b : K, c * a + c * b - 2 * c = c * (a + b - 2) by intros; ring,
        mul_div_mul_left _ _ (hx0 i), conic_left_inv h2 (hθ i)]
    simp only [toFun, invFun, hθI, Prod.mk.injEq, true_and]
    have h0 := hθ 0
    have h1 := hθ 1
    have h2' := hθ 2
    constructor <;>
    · simp only [wI, xP, e]
      simp
      field_simp
  · -- `invFun` lands on the Kummer model
    rintro ⟨x, u, v⟩ hsol ⟨hx, hD, hs⟩ -
    have hT := inv_aux h2 hsol hx hD
    have h0 := (hT 0).1
    have h1 := (hT 1).1
    have h2' := (hT 2).1
    simp only [invFun, wI]
    constructor
    · rw [(hT 0).2.2.2, (hT 1).2.2.2]; field_simp
    · rw [(hT 0).2.2.2, (hT 2).2.2.2]; field_simp
  · -- `toFun ∘ invFun = id` on the solutions
    rintro ⟨x, u, v⟩ hsol ⟨hx, hD, hs⟩ ⟨-, hw₂, hw₃, -⟩
    have hT := inv_aux h2 hsol hx hD
    simp only [invFun] at hw₂ hw₃ ⊢
    set T := θI x u v
    have hd : ∀ i, T i ^ 2 + 1 ≠ 0 := fun i => (hT i).1
    have hg0 : gm (T 0) ≠ 0 := by
      rw [(hT 0).2.2.2]
      exact div_ne_zero (mul_ne_zero hs (pow_ne_zero 2 (hd 0)))
        (mul_ne_zero (four_ne_zero_of_two h2) (pow_ne_zero 2 (hx 0)))
    -- `(θᵢ² + 1) eᵢ = (θ₀² + 1) xᵢ/x₀`, so `N = (θ₀² + 1) s/x₀`
    have hde : ∀ i, (T i ^ 2 + 1) * e T (wI x T 1) (wI x T 2) i = (T 0 ^ 2 + 1) * x i / x 0 := by
      have := hd 0; have := hd 1; have := hd 2; have := hx 0; have := hx 1; have := hx 2
      intro i; fin_cases i
      · simp [e]; field_simp
      · simp [e, wI]; field_simp
      · simp [e, wI]; field_simp
    have hN : N T (wI x T 1) (wI x T 2) = (T 0 ^ 2 + 1) * (∑ j, x j) / x 0 := by
      unfold N; simp only [hde]; rw [← Finset.sum_div, ← Finset.mul_sum]
    have hxP : ∀ i, xP T (wI x T 1) (wI x T 2) i = x i := by
      intro i
      have := hd 0; have := hx 0
      unfold xP; rw [hde, hN, (hT 0).2.2.2]
      field_simp
    simp only [toFun, Prod.mk.injEq]
    refine ⟨funext hxP, funext fun i => ?_, funext fun i => ?_⟩
    · have := hx i; rw [hxP, (hT i).2.1]; field_simp
    · have := hx i; rw [hxP, (hT i).2.2.1]; field_simp

/-! ## Lemma II to V.7: three right triangles of equal area -/

namespace LemIIParam

/-- The triangle parameters `(k, t) = (b²/(2(h + p)), (h + p)/b)` of a right triangle
`(p, b, h)`. -/
def kt (T : K × K × K) : K × K := (T.2.1 ^ 2 / (2 * (T.2.2 + T.1)), (T.2.2 + T.1) / T.2.1)

/-- The map from the Kummer model times a line: `(θ, w₂, w₃, k)` gives the triangles with
parameters `(k, θ₀)`, `(kg(θ₀)/w₂, θ₁)`, `(kg(θ₀)/w₃, θ₂)`. -/
def toFun : ((Fin 3 → K) × K × K) × K → (K × K × K) × (K × K × K) × (K × K × K)
  | ((θ, w₂, w₃), k) =>
    (tri k (θ 0), tri (k * gm (θ 0) / w₂) (θ 1), tri (k * gm (θ 0) / w₃) (θ 2))

/-- The inverse: `θᵢ = tᵢ`, `w₂ = k₀g(t₀)/k₁`, `w₃ = k₀g(t₀)/k₂`, and `k = k₀`. -/
def invFun : (K × K × K) × (K × K × K) × (K × K × K) → ((Fin 3 → K) × K × K) × K
  | (T₁, T₂, T₃) =>
    ((![(kt T₁).2, (kt T₂).2, (kt T₃).2], (kt T₁).1 * gm (kt T₁).2 / (kt T₂).1,
      (kt T₁).1 * gm (kt T₁).2 / (kt T₃).1), (kt T₁).1)

/-- The Kummer model times a line. -/
def src : Set (((Fin 3 → K) × K × K) × K) := {q | q.1 ∈ KM}

/-- The solutions of Lemma II to V.7. -/
def sol : Set ((K × K × K) × (K × K × K) × (K × K × K)) :=
  {(T₁, T₂, T₃) | LemII_V7 T₁.1 T₁.2.1 T₁.2.2 T₂.1 T₂.2.1 T₂.2.2 T₃.1 T₃.2.1 T₃.2.2}

/-- The parameters with `k ≠ 0`, `θᵢ ≠ 0`, `w₂, w₃ ≠ 0`. -/
def dom : Set (((Fin 3 → K) × K × K) × K) :=
  {q | q.2 ≠ 0 ∧ (∀ i, q.1.1 i ≠ 0) ∧ q.1.2.1 ≠ 0 ∧ q.1.2.2 ≠ 0}

/-- A right triangle where the parametrization can be inverted: `b ≠ 0`, `h + p ≠ 0`. -/
def okT (T : K × K × K) : Prop := T.2.1 ≠ 0 ∧ T.2.2 + T.1 ≠ 0

/-- The triples of triangles where the inverse is defined. -/
def cod₀ : Set ((K × K × K) × (K × K × K) × (K × K × K)) :=
  {T | okT T.1 ∧ okT T.2.1 ∧ okT T.2.2}

/-- A parametrized triangle with `k, t ≠ 0` has `b ≠ 0` and `h + p ≠ 0`. -/
theorem tri_okT {k t : K} (h2 : (2 : K) ≠ 0) (hk : k ≠ 0) (ht : t ≠ 0) : okT (tri k t) := by
  refine ⟨mul_ne_zero (mul_ne_zero h2 hk) ht, ?_⟩
  simp only [tri]
  rw [show k * (t ^ 2 + 1) + k * (t ^ 2 - 1) = 2 * k * t ^ 2 by ring]
  exact mul_ne_zero (mul_ne_zero h2 hk) (pow_ne_zero 2 ht)

/-- `kt` of a parametrized triangle gives back its parameters. -/
theorem kt_tri {k t : K} (h2 : (2 : K) ≠ 0) (hk : k ≠ 0) (ht : t ≠ 0) : kt (tri k t) = (k, t) :=
  tri_left_inv h2 hk ht

/-- A right triangle with `okT` is `tri` of its parameters, and its area is `k² g(t)`. -/
theorem tri_kt {T : K × K × K} (h2 : (2 : K) ≠ 0) (hp : T.1 ^ 2 + T.2.1 ^ 2 = T.2.2 ^ 2)
    (hT : okT T) :
    tri (kt T).1 (kt T).2 = T ∧ T.1 * T.2.1 = 2 * ((kt T).1 ^ 2 * gm (kt T).2) ∧ (kt T).1 ≠ 0 := by
  obtain ⟨p, b, h⟩ := T
  have e := tri_right_inv h2 hp hT.1 hT.2
  refine ⟨e, ?_, div_ne_zero (pow_ne_zero 2 hT.1) (mul_ne_zero h2 hT.2)⟩
  have := tri_area (kt (p, b, h)).1 (kt (p, b, h)).2
  rw [show tri (kt (p, b, h)).1 (kt (p, b, h)).2 = (p, b, h) from e] at this
  exact this

end LemIIParam

open LemIIParam in
/-- Lemma 3.4(a): Lemma II to V.7 (three right triangles of equal area) is birational, over every
field of characteristic not 2, to the Kummer model times a line (the common scaling). -/
theorem LemII_birat (h2 : (2 : K) ≠ 0) :
    IsBirat (src (K := K)) dom sol (cod₀ ∩ invFun ⁻¹' dom) toFun invFun := by
  apply IsBirat.of_inv
  · rintro ⟨⟨θ, w₂, w₃⟩, k⟩ ⟨hw₂, hw₃⟩ ⟨hk, hθ, h₂, h₃⟩
    have hg0 := KM_g0 hw₂ h₂
    have hk₂ : k * gm (θ 0) / w₂ ≠ 0 := div_ne_zero (mul_ne_zero hk hg0) h₂
    have hk₃ : k * gm (θ 0) / w₃ ≠ 0 := div_ne_zero (mul_ne_zero hk hg0) h₃
    refine ⟨⟨tri_pyth _ _, tri_pyth _ _, tri_pyth _ _, ?_, ?_⟩,
      tri_okT h2 hk (hθ 0), tri_okT h2 hk₂ (hθ 1), tri_okT h2 hk₃ (hθ 2)⟩
    · -- `(kg₀/w)² g_j = k²g₀²g_j/(g₀g_j) = k²g₀`
      have hg : gm (θ 1) ≠ 0 := fun h => h₂ (pow_eq_zero_iff two_ne_zero |>.1
        (by rw [hw₂, h, mul_zero]))
      rw [tri_area, tri_area]
      change 2 * (k ^ 2 * gm (θ 0)) = 2 * ((k * gm (θ 0) / w₂) ^ 2 * gm (θ 1))
      rw [div_pow, hw₂]
      field_simp
    · -- `(kg₀/w)² g_j = k²g₀²g_j/(g₀g_j) = k²g₀`
      have hg : gm (θ 2) ≠ 0 := fun h => h₃ (pow_eq_zero_iff two_ne_zero |>.1
        (by rw [hw₃, h, mul_zero]))
      rw [tri_area, tri_area]
      change 2 * (k ^ 2 * gm (θ 0)) = 2 * ((k * gm (θ 0) / w₃) ^ 2 * gm (θ 2))
      rw [div_pow, hw₃]
      field_simp
  · rintro ⟨⟨θ, w₂, w₃⟩, k⟩ ⟨hw₂, hw₃⟩ ⟨hk, hθ, h₂, h₃⟩
    have hg0 := KM_g0 hw₂ h₂
    have hk₂ : k * gm (θ 0) / w₂ ≠ 0 := div_ne_zero (mul_ne_zero hk hg0) h₂
    have hk₃ : k * gm (θ 0) / w₃ ≠ 0 := div_ne_zero (mul_ne_zero hk hg0) h₃
    simp only [toFun, invFun, kt_tri h2 hk (hθ 0), kt_tri h2 hk₂ (hθ 1), kt_tri h2 hk₃ (hθ 2),
      Prod.mk.injEq, and_true]
    refine ⟨?_, ?_, ?_⟩
    · funext i; fin_cases i <;> rfl
    · field_simp
    · field_simp
  · rintro ⟨T₁, T₂, T₃⟩ ⟨p₁, p₂, p₃, a₂, a₃⟩ ⟨o₁, o₂, o₃⟩ -
    obtain ⟨-, A₁, k₁⟩ := tri_kt h2 p₁ o₁
    obtain ⟨-, A₂, k₂⟩ := tri_kt h2 p₂ o₂
    obtain ⟨-, A₃, k₃⟩ := tri_kt h2 p₃ o₃
    change (_ / _) ^ 2 = _ ∧ (_ / _) ^ 2 = _
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    -- equal areas: `k₀² g(t₀) = kᵢ² g(tᵢ)`
    constructor
    · field_simp
      apply mul_left_cancel₀ h2
      linear_combination (-gm (kt T₁).2) * (A₂.symm.trans (a₂.symm.trans A₁))
    · field_simp
      apply mul_left_cancel₀ h2
      linear_combination (-gm (kt T₁).2) * (A₃.symm.trans (a₃.symm.trans A₁))
  · rintro ⟨T₁, T₂, T₃⟩ ⟨p₁, p₂, p₃, -, -⟩ ⟨o₁, o₂, o₃⟩ ⟨-, -, hw₂, -⟩
    obtain ⟨e₁, -, k₁⟩ := tri_kt h2 p₁ o₁
    obtain ⟨e₂, -, k₂⟩ := tri_kt h2 p₂ o₂
    obtain ⟨e₃, -, k₃⟩ := tri_kt h2 p₃ o₃
    simp only [invFun] at hw₂
    have hkg : (kt T₁).1 * gm (kt T₁).2 ≠ 0 := by
      intro h; apply hw₂; simp [h]
    simp only [invFun, toFun, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [div_div_cancel₀ hkg, div_div_cancel₀ hkg, e₁, e₂, e₃]

/-! ## V.8 (Lemma 3.4(b)) -/

/-- Lemma 3.4(b): if `P + s = u²` and `P - s = v²`, then with `ρ = u/v`:
`ρ² - 1 = 2s/v²`, `ρ² + 1 = 2P/v²`, so `P/s = (ρ² + 1)/(ρ² - 1)`. -/
theorem V8_q {P s u v : K} (hu : P + s = u ^ 2) (hv : P - s = v ^ 2) (hv0 : v ≠ 0) :
    (u / v) ^ 2 - 1 = 2 * s / v ^ 2 ∧ (u / v) ^ 2 + 1 = 2 * P / v ^ 2 := by
  constructor
  · field_simp; linear_combination hv - hu
  · field_simp; linear_combination (-1) * hu - hv

/-- Lemma 3.4(b): with `S = q₁ + q₂ + q₃`, the system `xy = s/q₁`, `yz = s/q₂`, `zx = s/q₃`,
`x + y + z = s` with `s ≠ 0` has the unique solution `s = S²/(q₁q₂q₃)`, `x = S/(q₁q₃)`,
`y = S/(q₁q₂)`, `z = S/(q₂q₃)`; in particular `xyz = s²/S`. -/
theorem V8_unique {q₁ q₂ q₃ x y z s : K} (h₁ : q₁ ≠ 0) (h₂ : q₂ ≠ 0) (h₃ : q₃ ≠ 0)
    (hS : q₁ + q₂ + q₃ ≠ 0) (hs : s ≠ 0) :
    (x * y = s / q₁ ∧ y * z = s / q₂ ∧ z * x = s / q₃ ∧ x + y + z = s) ↔
      (x = (q₁ + q₂ + q₃) / (q₁ * q₃) ∧ y = (q₁ + q₂ + q₃) / (q₁ * q₂) ∧
        z = (q₁ + q₂ + q₃) / (q₂ * q₃) ∧ s = (q₁ + q₂ + q₃) ^ 2 / (q₁ * q₂ * q₃)) := by
  constructor
  · rintro ⟨e₁, e₂, e₃, e₄⟩
    rw [eq_div_iff h₁] at e₁; rw [eq_div_iff h₂] at e₂; rw [eq_div_iff h₃] at e₃
    -- `xs = q₂ xyz` etc., so `s² = S xyz`
    have hP : x * y * z * (q₁ + q₂ + q₃) = s ^ 2 := by
      linear_combination z * e₁ + x * e₂ + y * e₃ + s * e₄
    have hx : x * (q₁ + q₂ + q₃) = q₂ * s := by
      apply mul_left_cancel₀ hs
      linear_combination (-(x * (q₁ + q₂ + q₃))) * e₂ + q₂ * hP
    have hy : y * (q₁ + q₂ + q₃) = q₃ * s := by
      apply mul_left_cancel₀ hs
      linear_combination (-(y * (q₁ + q₂ + q₃))) * e₃ + q₃ * hP
    have hz : z * (q₁ + q₂ + q₃) = q₁ * s := by
      apply mul_left_cancel₀ hs
      linear_combination (-(z * (q₁ + q₂ + q₃))) * e₁ + q₁ * hP
    -- then `q₁xy = s` gives `s q₁q₂q₃ = S²`
    have hsS : s * (q₁ * q₂ * q₃) = (q₁ + q₂ + q₃) ^ 2 := by
      apply mul_left_cancel₀ hs
      linear_combination (-q₁ * (y * (q₁ + q₂ + q₃))) * hx - q₁ * q₂ * s * hy +
        (q₁ + q₂ + q₃) ^ 2 * e₁
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [eq_div_iff (mul_ne_zero h₁ h₃)]; apply mul_left_cancel₀ hS
      linear_combination q₁ * q₃ * hx + hsS
    · rw [eq_div_iff (mul_ne_zero h₁ h₂)]; apply mul_left_cancel₀ hS
      linear_combination q₁ * q₂ * hy + hsS
    · rw [eq_div_iff (mul_ne_zero h₂ h₃)]; apply mul_left_cancel₀ hS
      linear_combination q₂ * q₃ * hz + hsS
    · rw [eq_div_iff (mul_ne_zero (mul_ne_zero h₁ h₂) h₃)]; exact hsS
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp; ring

end Arithmetica
