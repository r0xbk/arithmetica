import Arithmetica.Conic
import Arithmetica.Problems

/-!
# The models of Lemmas 3.3 and 3.4: double covers built from `g(θ) = θ(θ² - 1)`

The inventory proves that V.21–V.26 are birational to `E³/G` and V.7 to `E³/{±1}`. The quotient
by a finite group is not available in Mathlib, so the formal content is a birational map to an
explicit double cover, together with the quotient map from `E³` and its fibres.

* V.21–V.26 (Lemma 3.3). With `g = gm` (`θ(θ² - 1)`) for V.21, V.24 and `g = gp` (`θ(θ² + 1)`)
  for the others, the problem is birational over every field of characteristic not 2 to the
  double cover `W² = 8 g(m₁) g(m₂) g(m₃)` (`V21_birat` and so on). The map
  `(mᵢ, yᵢ) ↦ (mᵢ, y₁y₂y₃)` from `E³`, `E : y² = 2g(x)`, lands on it, and its fibres are the orbits
  of `G = {ε ∈ {±1}³ : ε₁ε₂ε₃ = 1}` (`quot3_mem`, `quot3_fibre`). The curves:
  `y² = 2gm(x)` is `y² = x³ - 4x` and `y² = 2gp(x)` is `y² = x³ + 4x` after `(x, y) ↦ (2x, 2y)`
  (`ell_gm_two`, `ell_gp_two`). Over a field with `√2`, `y² = 2gm(x)` becomes `y² = gm(x)`
  (`ell_gm_sqrt2`); over a field with `i`, so does `y² = 2gp(x)` (`ell_gp_i`).
* V.7 (Lemma 3.4(a)) is birational to the Kummer model `w₂² = g(θ₀)g(θ₁)`, `w₃² = g(θ₀)g(θ₂)`.
  This file has the map `(θᵢ, yᵢ) ↦ (θ, y₀y₁, y₀y₂)` from `E³`, `E : y² = gm(x)`, to it, whose
  fibres are the orbits of `±1` (`quotK_mem`, `quotK_fibre`). The birational maps for V.7,
  Lemma II to V.7 and V.8 are in `Arithmetica.Kummer`.

How the models are found, and why the quotients are Calabi–Yau, resp. have `κ = 0`, stays on
paper.
-/

namespace Arithmetica

variable {K : Type*} [Field K]

/-- `g(θ) = θ(θ² - 1)`: `y² = g(θ)` is the curve `y² = x³ - x` with `j = 1728`. -/
def gm (θ : K) : K := θ * (θ ^ 2 - 1)

/-- `g⁺(θ) = θ(θ² + 1)`. -/
def gp (θ : K) : K := θ * (θ ^ 2 + 1)

/-! ## The curves -/

/-- Lemma 3.3: `y² = 2g(x)` is `Y² = X³ - 4X` with `(X, Y) = (2x, 2y)`. -/
theorem ell_gm_two {x y : K} (h2 : (2 : K) ≠ 0) :
    y ^ 2 = 2 * gm x ↔ (2 * y) ^ 2 = (2 * x) ^ 3 - 4 * (2 * x) := by
  unfold gm
  constructor
  · intro h; linear_combination 4 * h
  · intro h
    apply mul_left_cancel₀ (four_ne_zero_of_two h2)
    linear_combination h

/-- Lemma 3.3: `y² = 2g⁺(x)` is `Y² = X³ + 4X` with `(X, Y) = (2x, 2y)`. -/
theorem ell_gp_two {x y : K} (h2 : (2 : K) ≠ 0) :
    y ^ 2 = 2 * gp x ↔ (2 * y) ^ 2 = (2 * x) ^ 3 + 4 * (2 * x) := by
  unfold gp
  constructor
  · intro h; linear_combination 4 * h
  · intro h
    apply mul_left_cancel₀ (four_ne_zero_of_two h2)
    linear_combination h

/-- Lemma 3.3: over a field with `r² = 2`, `y² = 2g(x)` becomes `y² = g(x)` by `y ↦ ry`. -/
theorem ell_gm_sqrt2 {r x y : K} (hr : r ^ 2 = 2) (h2 : (2 : K) ≠ 0) :
    y ^ 2 = gm x ↔ (r * y) ^ 2 = 2 * gm x := by
  constructor
  · intro h; linear_combination r ^ 2 * h + gm x * hr
  · intro h
    apply mul_left_cancel₀ h2
    linear_combination h - y ^ 2 * hr

/-- Lemma 3.3: over a field with `i² = -1`, `y² = 2g⁺(x)` becomes `y² = g(x)` by
`(x, y) ↦ (ix, (1 - i)y)`, since `(1 - i)² = -2i` and `g⁺(ix) = -i g(x)`. -/
theorem ell_gp_i {i x y : K} (hi : i ^ 2 = -1) (h2 : (2 : K) ≠ 0) :
    y ^ 2 = gm x ↔ ((1 - i) * y) ^ 2 = 2 * gp (i * x) := by
  have hi0 : i ≠ 0 := by rintro rfl; norm_num at hi
  unfold gm gp
  constructor
  · intro h; linear_combination (-2 * i) * h + (y ^ 2 - 2 * i * x ^ 3) * hi
  · intro h
    apply mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.2 h2) hi0)
    linear_combination h - (y ^ 2 - 2 * i * x ^ 3) * hi

/-! ## The quotient maps and their fibres -/

/-- Lemma 3.3: `(mᵢ, yᵢ) ↦ (mᵢ, y₁y₂y₃)` maps `E³`, `E : y² = 2G(x)`, to the double cover
`W² = 8 G(m₁) G(m₂) G(m₃)`. -/
theorem quot3_mem (G : K → K) {m₁ m₂ m₃ y₁ y₂ y₃ : K} (h₁ : y₁ ^ 2 = 2 * G m₁)
    (h₂ : y₂ ^ 2 = 2 * G m₂) (h₃ : y₃ ^ 2 = 2 * G m₃) :
    (y₁ * y₂ * y₃) ^ 2 = 8 * G m₁ * G m₂ * G m₃ := by
  linear_combination y₂ ^ 2 * y₃ ^ 2 * h₁ + 2 * G m₁ * y₃ ^ 2 * h₂ + 4 * G m₁ * G m₂ * h₃

/-- Lemma 3.3: two points of `E³` over the same point of the double cover differ by an element of
`G = {ε ∈ {±1}³ : ε₁ε₂ε₃ = 1}` (away from the 2-torsion, `yᵢ ≠ 0`). -/
theorem quot3_fibre {y₁ y₂ y₃ y₁' y₂' y₃' : K} (h₁ : y₁ ≠ 0) (h₂ : y₂ ≠ 0) (h₃ : y₃ ≠ 0)
    (e₁ : y₁' ^ 2 = y₁ ^ 2) (e₂ : y₂' ^ 2 = y₂ ^ 2) (e₃ : y₃' ^ 2 = y₃ ^ 2)
    (hW : y₁' * y₂' * y₃' = y₁ * y₂ * y₃) :
    ∃ ε₁ ε₂ ε₃ : K, ε₁ ^ 2 = 1 ∧ ε₂ ^ 2 = 1 ∧ ε₃ ^ 2 = 1 ∧ ε₁ * ε₂ * ε₃ = 1 ∧
      y₁' = ε₁ * y₁ ∧ y₂' = ε₂ * y₂ ∧ y₃' = ε₃ * y₃ := by
  refine ⟨y₁' / y₁, y₂' / y₂, y₃' / y₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_pow, e₁, div_self (pow_ne_zero 2 h₁)]
  · rw [div_pow, e₂, div_self (pow_ne_zero 2 h₂)]
  · rw [div_pow, e₃, div_self (pow_ne_zero 2 h₃)]
  · rw [div_mul_div_comm, div_mul_div_comm, hW, div_self (by positivity)]
  all_goals field_simp

/-- Lemma 3.4(a): `(θᵢ, yᵢ) ↦ (θ, y₀y₁, y₀y₂)` maps `E³`, `E : y² = g(x)`, to the Kummer model
`w₂² = g(θ₀)g(θ₁)`, `w₃² = g(θ₀)g(θ₂)`. -/
theorem quotK_mem {θ₀ θ₁ θ₂ y₀ y₁ y₂ : K} (h₀ : y₀ ^ 2 = gm θ₀) (h₁ : y₁ ^ 2 = gm θ₁)
    (h₂ : y₂ ^ 2 = gm θ₂) :
    (y₀ * y₁) ^ 2 = gm θ₀ * gm θ₁ ∧ (y₀ * y₂) ^ 2 = gm θ₀ * gm θ₂ :=
  ⟨by linear_combination y₁ ^ 2 * h₀ + gm θ₀ * h₁,
    by linear_combination y₂ ^ 2 * h₀ + gm θ₀ * h₂⟩

/-- Lemma 3.4(a): two points of `E³` over the same point of the Kummer model differ by `±1`
(away from the 2-torsion). -/
theorem quotK_fibre {y₀ y₁ y₂ y₀' y₁' y₂' : K} (h₀ : y₀ ≠ 0) (e₀ : y₀' ^ 2 = y₀ ^ 2)
    (hw₂ : y₀' * y₁' = y₀ * y₁) (hw₃ : y₀' * y₂' = y₀ * y₂) :
    ∃ ε : K, ε ^ 2 = 1 ∧ y₀' = ε * y₀ ∧ y₁' = ε * y₁ ∧ y₂' = ε * y₂ := by
  have h₀' : y₀' ≠ 0 := by
    rintro rfl; exact h₀ (pow_eq_zero_iff two_ne_zero |>.1 (by rw [← e₀]; ring))
  refine ⟨y₀' / y₀, ?_, ?_, ?_, ?_⟩
  · rw [div_pow, e₀, div_self (pow_ne_zero 2 h₀)]
  · field_simp
  · -- `y₁' = y₀y₁/y₀'` and `y₀'² = y₀²`
    field_simp
    apply mul_left_cancel₀ h₀'
    linear_combination y₀ * hw₂ - y₁ * e₀
  · field_simp
    apply mul_left_cancel₀ h₀'
    linear_combination y₀ * hw₃ - y₂ * e₀

/-! ## V.21–V.26: the double cover and the common model -/

/-- The common model of V.21–V.26, with signs `(e₁, e₂)`: `e₁ Xᵢ² + e₂ = Aᵢ²` for `i = 1, 2, 3`
and `X₁X₂X₃ = W²`. -/
def Core (e₁ e₂ : K) : Set (K × K × K × K × K × K × K) :=
  {(X₁, X₂, X₃, A₁, A₂, A₃, W) : K × K × K × K × K × K × K |
    e₁ * X₁ ^ 2 + e₂ = A₁ ^ 2 ∧ e₁ * X₂ ^ 2 + e₂ = A₂ ^ 2 ∧ e₁ * X₃ ^ 2 + e₂ = A₃ ^ 2 ∧
      X₁ * X₂ * X₃ = W ^ 2}

/-- The points of the common model with `Xᵢ ≠ 0`. -/
def coreDom : Set (K × K × K × K × K × K × K) :=
  {(X₁, X₂, X₃, _A₁, _A₂, _A₃, _W) : K × K × K × K × K × K × K | X₁ ≠ 0 ∧ X₂ ≠ 0 ∧ X₃ ≠ 0}

/-- A parametrized conic `e₁X² + e₂ = A²` with `X = 2G(m)ρ(m)²`: the data from which the double
cover `W² = 8 G(m₁)G(m₂)G(m₃)` is birational to `Core e₁ e₂`. -/
structure ConicType (K : Type*) [Field K] where
  /-- The coefficient of `X²`. -/
  e₁ : K
  /-- The constant. -/
  e₂ : K
  /-- `gm` or `gp`. -/
  G : K → K
  /-- The parametrization, first coordinate. -/
  X : K → K
  /-- The parametrization, second coordinate. -/
  A : K → K
  /-- The square factor: `X = 2Gρ²`. -/
  ρ : K → K
  /-- The inverse of the parametrization. -/
  M : K → K → K
  /-- The parameters where it is defined. -/
  ok : K → Prop
  /-- The points where the inverse is defined. -/
  okXA : K → K → Prop
  par : ∀ m, ok m → e₁ * X m ^ 2 + e₂ = A m ^ 2
  ρ_ne : ∀ m, ok m → ρ m ≠ 0
  X_eq : ∀ m, ok m → X m = 2 * G m * ρ m ^ 2
  okXA_of_ok : ∀ m, ok m → okXA (X m) (A m)
  M_XA : ∀ m, ok m → M (X m) (A m) = m
  inv : ∀ x a, e₁ * x ^ 2 + e₂ = a ^ 2 → okXA x a → ok (M x a) ∧ X (M x a) = x ∧ A (M x a) = a

namespace ConicType

variable (C : ConicType K)

/-- The double cover `W² = 8 G(m₁) G(m₂) G(m₃)`. -/
def Dsol : Set (K × K × K × K) :=
  {(m₁, m₂, m₃, W) : K × K × K × K | W ^ 2 = 8 * C.G m₁ * C.G m₂ * C.G m₃}

/-- The points of the double cover where the parametrization is defined. -/
def Ddom : Set (K × K × K × K) :=
  {(m₁, m₂, m₃, _W) : K × K × K × K | C.ok m₁ ∧ C.ok m₂ ∧ C.ok m₃}

/-- The points of the common model where the inverse is defined. -/
def Ccod : Set (K × K × K × K × K × K × K) :=
  {(X₁, X₂, X₃, A₁, A₂, A₃, _W) : K × K × K × K × K × K × K |
    C.okXA X₁ A₁ ∧ C.okXA X₂ A₂ ∧ C.okXA X₃ A₃}

/-- From the double cover to the common model. -/
def toCore : K × K × K × K → K × K × K × K × K × K × K
  | (m₁, m₂, m₃, W) =>
    (C.X m₁, C.X m₂, C.X m₃, C.A m₁, C.A m₂, C.A m₃, W * C.ρ m₁ * C.ρ m₂ * C.ρ m₃)

/-- From the common model to the double cover. -/
def fromCore : K × K × K × K × K × K × K → K × K × K × K
  | (X₁, X₂, X₃, A₁, A₂, A₃, W) =>
    (C.M X₁ A₁, C.M X₂ A₂, C.M X₃ A₃,
      W / (C.ρ (C.M X₁ A₁) * C.ρ (C.M X₂ A₂) * C.ρ (C.M X₃ A₃)))

/-- The double cover `W² = 8 G(m₁) G(m₂) G(m₃)` is birational to the common model. -/
theorem birat :
    IsBirat C.Dsol C.Ddom (Core C.e₁ C.e₂) (C.Ccod ∩ C.fromCore ⁻¹' C.Ddom) C.toCore
      C.fromCore := by
  apply IsBirat.of_inv
  · rintro ⟨m₁, m₂, m₃, W⟩ hW ⟨o₁, o₂, o₃⟩
    change W ^ 2 = _ at hW
    refine ⟨⟨C.par _ o₁, C.par _ o₂, C.par _ o₃, ?_⟩,
      C.okXA_of_ok _ o₁, C.okXA_of_ok _ o₂, C.okXA_of_ok _ o₃⟩
    rw [C.X_eq _ o₁, C.X_eq _ o₂, C.X_eq _ o₃]
    linear_combination (-(C.ρ m₁ * C.ρ m₂ * C.ρ m₃) ^ 2) * hW
  · rintro ⟨m₁, m₂, m₃, W⟩ - ⟨o₁, o₂, o₃⟩
    simp only [toCore, fromCore, C.M_XA _ o₁, C.M_XA _ o₂, C.M_XA _ o₃, Prod.mk.injEq,
      true_and]
    field_simp [C.ρ_ne _ o₁, C.ρ_ne _ o₂, C.ρ_ne _ o₃]
  · rintro ⟨X₁, X₂, X₃, A₁, A₂, A₃, W⟩ ⟨c₁, c₂, c₃, hW⟩ ⟨k₁, k₂, k₃⟩ -
    obtain ⟨o₁, x₁, -⟩ := C.inv _ _ c₁ k₁
    obtain ⟨o₂, x₂, -⟩ := C.inv _ _ c₂ k₂
    obtain ⟨o₃, x₃, -⟩ := C.inv _ _ c₃ k₃
    have hX₁ := C.X_eq _ o₁
    have hX₂ := C.X_eq _ o₂
    have hX₃ := C.X_eq _ o₃
    rw [x₁] at hX₁
    rw [x₂] at hX₂
    rw [x₃] at hX₃
    change (W / _) ^ 2 = _
    rw [div_pow, div_eq_iff (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (C.ρ_ne _ o₁)
      (C.ρ_ne _ o₂)) (C.ρ_ne _ o₃)))]
    linear_combination (-1) * hW + X₂ * X₃ * hX₁ +
      2 * C.G (C.M X₁ A₁) * C.ρ (C.M X₁ A₁) ^ 2 * X₃ * hX₂ +
      2 * C.G (C.M X₁ A₁) * C.ρ (C.M X₁ A₁) ^ 2 * (2 * C.G (C.M X₂ A₂) *
        C.ρ (C.M X₂ A₂) ^ 2) * hX₃
  · rintro ⟨X₁, X₂, X₃, A₁, A₂, A₃, W⟩ ⟨c₁, c₂, c₃, -⟩ ⟨k₁, k₂, k₃⟩ -
    obtain ⟨o₁, x₁, a₁⟩ := C.inv _ _ c₁ k₁
    obtain ⟨o₂, x₂, a₂⟩ := C.inv _ _ c₂ k₂
    obtain ⟨o₃, x₃, a₃⟩ := C.inv _ _ c₃ k₃
    simp only [fromCore, toCore, x₁, x₂, x₃, a₁, a₂, a₃, Prod.mk.injEq, true_and]
    field_simp [C.ρ_ne _ o₁, C.ρ_ne _ o₂, C.ρ_ne _ o₃]

end ConicType

/-- `X²+1 = A²`, parametrized by `X = (m² - 1)/(2m)`, `A = (m² + 1)/(2m)`, `m = X + A`: here
`X = 2 g(m) (1/(2m))²`. For V.21 and V.24. -/
def conicP (h2 : (2 : K) ≠ 0) : ConicType K where
  e₁ := 1
  e₂ := 1
  G := gm
  X m := (m ^ 2 - 1) / (2 * m)
  A m := (m ^ 2 + 1) / (2 * m)
  ρ m := 1 / (2 * m)
  M x a := x + a
  ok m := m ≠ 0
  okXA x a := x + a ≠ 0
  par m hm := by field_simp; ring
  ρ_ne m hm := one_div_ne_zero (mul_ne_zero h2 hm)
  X_eq m hm := by unfold gm; field_simp
  okXA_of_ok m hm := by
    rw [← add_div, show m ^ 2 - 1 + (m ^ 2 + 1) = 2 * m * m by ring,
      mul_div_cancel_left₀ _ (mul_ne_zero h2 hm)]
    exact hm
  M_XA m hm := by
    rw [← add_div, show m ^ 2 - 1 + (m ^ 2 + 1) = 2 * m * m by ring,
      mul_div_cancel_left₀ _ (mul_ne_zero h2 hm)]
  inv x a h hxa := by
    refine ⟨hxa, ?_, ?_⟩
    · rw [div_eq_iff (mul_ne_zero h2 hxa)]; linear_combination (-1) * h
    · rw [div_eq_iff (mul_ne_zero h2 hxa)]; linear_combination h

/-- `X² - 1 = A²`, parametrized by `X = (m² + 1)/(2m)`, `A = (m² - 1)/(2m)`, `m = X + A`: here
`X = 2 g⁺(m) (1/(2m))²`. For V.22 and V.25. -/
def conicM (h2 : (2 : K) ≠ 0) : ConicType K where
  e₁ := 1
  e₂ := -1
  G := gp
  X m := (m ^ 2 + 1) / (2 * m)
  A m := (m ^ 2 - 1) / (2 * m)
  ρ m := 1 / (2 * m)
  M x a := x + a
  ok m := m ≠ 0
  okXA x a := x + a ≠ 0
  par m hm := by field_simp; ring
  ρ_ne m hm := one_div_ne_zero (mul_ne_zero h2 hm)
  X_eq m hm := by unfold gp; field_simp
  okXA_of_ok m hm := by
    rw [← add_div, show m ^ 2 + 1 + (m ^ 2 - 1) = 2 * m * m by ring,
      mul_div_cancel_left₀ _ (mul_ne_zero h2 hm)]
    exact hm
  M_XA m hm := by
    rw [← add_div, show m ^ 2 + 1 + (m ^ 2 - 1) = 2 * m * m by ring,
      mul_div_cancel_left₀ _ (mul_ne_zero h2 hm)]
  inv x a h hxa := by
    refine ⟨hxa, ?_, ?_⟩
    · rw [div_eq_iff (mul_ne_zero h2 hxa)]; linear_combination (-1) * h
    · rw [div_eq_iff (mul_ne_zero h2 hxa)]; linear_combination h

/-- `1 - X² = A²`, parametrized by `X = 2m/(m² + 1)`, `A = (m² - 1)/(m² + 1)`, `m = (1 + A)/X`:
here `X = 2 g⁺(m) (1/(m² + 1))²`. For V.23 and V.26. -/
def conicN (h2 : (2 : K) ≠ 0) : ConicType K where
  e₁ := -1
  e₂ := 1
  G := gp
  X m := 2 * m / (m ^ 2 + 1)
  A m := (m ^ 2 - 1) / (m ^ 2 + 1)
  ρ m := 1 / (m ^ 2 + 1)
  M x a := (1 + a) / x
  ok m := m ≠ 0 ∧ m ^ 2 + 1 ≠ 0
  okXA x a := x ≠ 0 ∧ 1 + a ≠ 0
  par m hm := by have := hm.2; field_simp; ring
  ρ_ne m hm := one_div_ne_zero hm.2
  X_eq m hm := by have := hm.2; unfold gp; field_simp
  okXA_of_ok m hm := by
    obtain ⟨hm0, hm1⟩ := hm
    refine ⟨div_ne_zero (mul_ne_zero h2 hm0) hm1, ?_⟩
    rw [one_add_div hm1, show m ^ 2 + 1 + (m ^ 2 - 1) = 2 * m ^ 2 by ring]
    exact div_ne_zero (mul_ne_zero h2 (pow_ne_zero 2 hm0)) hm1
  M_XA m hm := by
    obtain ⟨hm0, hm1⟩ := hm
    field_simp
    ring
  inv x a h hxa := by
    obtain ⟨hx, ha⟩ := hxa
    -- `m² + 1 = 2(1 + a)/x²` and `m² - 1 = 2a(1 + a)/x²` on the conic
    have k1 : ((1 + a) / x) ^ 2 + 1 = 2 * (1 + a) / x ^ 2 := by
      field_simp; linear_combination (-1) * h
    have k2 : ((1 + a) / x) ^ 2 - 1 = 2 * a * (1 + a) / x ^ 2 := by
      field_simp; linear_combination h
    have hk : 2 * (1 + a) / x ^ 2 ≠ 0 := div_ne_zero (mul_ne_zero h2 ha) (pow_ne_zero 2 hx)
    refine ⟨⟨div_ne_zero ha hx, by rw [k1]; exact hk⟩, ?_, ?_⟩
    · rw [k1]; field_simp
    · rw [k1, k2]; field_simp

/-! ## V.21–V.26: the problems and the common model -/

/-- The problems of the shape of V.24–V.26: `e₁x²y² + e₂`, `e₁y²z² + e₂`, `e₁z²x² + e₂`
squares. -/
def Psol (e₁ e₂ : K) : Set (K × K × K × K × K × K) :=
  {(x, y, z, u, v, w) : K × K × K × K × K × K |
    e₁ * x ^ 2 * y ^ 2 + e₂ = u ^ 2 ∧ e₁ * y ^ 2 * z ^ 2 + e₂ = v ^ 2 ∧
      e₁ * z ^ 2 * x ^ 2 + e₂ = w ^ 2}

/-- The problems of the shape of V.21–V.23: `e₁x²y²z² + e₂x²` etc. squares. -/
def Tsol (e₁ e₂ : K) : Set (K × K × K × K × K × K) :=
  {(x, y, z, u, v, w) : K × K × K × K × K × K |
    e₁ * x ^ 2 * y ^ 2 * z ^ 2 + e₂ * x ^ 2 = u ^ 2 ∧
      e₁ * x ^ 2 * y ^ 2 * z ^ 2 + e₂ * y ^ 2 = v ^ 2 ∧
      e₁ * x ^ 2 * y ^ 2 * z ^ 2 + e₂ * z ^ 2 = w ^ 2}

/-- The solutions with `x, y, z ≠ 0`. -/
def xyzDom : Set (K × K × K × K × K × K) :=
  {(x, y, z, _u, _v, _w) : K × K × K × K × K × K | x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0}

/-- From the common model to V.24–V.26: `x = W/X₁`, `y = W/X₂`, `z = W/X₃`. -/
def toP : K × K × K × K × K × K × K → K × K × K × K × K × K
  | (X₁, X₂, X₃, A₁, A₂, A₃, W) => (W / X₁, W / X₂, W / X₃, A₃, A₁, A₂)

/-- From V.24–V.26 to the common model: `(X₁, X₂, X₃) = (yz, zx, xy)`, `W = xyz`. -/
def fromP : K × K × K × K × K × K → K × K × K × K × K × K × K
  | (x, y, z, u, v, w) => (y * z, z * x, x * y, v, w, u, x * y * z)

/-- From the common model to V.21–V.23: `x = W/X₁` etc., `u = xA₁` etc. -/
def toT : K × K × K × K × K × K × K → K × K × K × K × K × K
  | (X₁, X₂, X₃, A₁, A₂, A₃, W) => (W / X₁, W / X₂, W / X₃, W / X₁ * A₁, W / X₂ * A₂, W / X₃ * A₃)

/-- From V.21–V.23 to the common model: `(X₁, X₂, X₃) = (yz, zx, xy)`, `Aᵢ = u/x` etc. -/
def fromT : K × K × K × K × K × K → K × K × K × K × K × K × K
  | (x, y, z, u, v, w) => (y * z, z * x, x * y, u / x, v / y, w / z, x * y * z)

/-- On the common model with `Xᵢ ≠ 0`: `W ≠ 0` and `(W/X₂)(W/X₃) = X₁`. -/
theorem core_aux {X₁ X₂ X₃ W : K} (hW : X₁ * X₂ * X₃ = W ^ 2) (h₁ : X₁ ≠ 0) (h₂ : X₂ ≠ 0)
    (h₃ : X₃ ≠ 0) :
    W ≠ 0 ∧ W / X₂ * (W / X₃) = X₁ ∧ W / X₃ * (W / X₁) = X₂ ∧ W / X₁ * (W / X₂) = X₃ := by
  have hW0 : W ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (mul_ne_zero h₁ h₂) h₃ (by rw [hW]; ring)
  refine ⟨hW0, ?_, ?_, ?_⟩ <;>
  · rw [div_mul_div_comm, div_eq_iff (by positivity)]; linear_combination (-1) * hW

/-- The common model is birational to the problems of the shape of V.24–V.26. -/
theorem core_P (e₁ e₂ : K) :
    IsBirat (Core e₁ e₂) coreDom (Psol e₁ e₂) (xyzDom ∩ fromP ⁻¹' coreDom) toP fromP := by
  apply IsBirat.of_inv
  · rintro ⟨X₁, X₂, X₃, A₁, A₂, A₃, W⟩ ⟨c₁, c₂, c₃, hW⟩ ⟨h₁, h₂, h₃⟩
    obtain ⟨hW0, k₁, k₂, k₃⟩ := core_aux hW h₁ h₂ h₃
    refine ⟨⟨?_, ?_, ?_⟩, div_ne_zero hW0 h₁, div_ne_zero hW0 h₂, div_ne_zero hW0 h₃⟩
    · linear_combination c₃ + e₁ * (W / X₁ * (W / X₂) + X₃) * k₃
    · linear_combination c₁ + e₁ * (W / X₂ * (W / X₃) + X₁) * k₁
    · linear_combination c₂ + e₁ * (W / X₃ * (W / X₁) + X₂) * k₂
  · rintro ⟨X₁, X₂, X₃, A₁, A₂, A₃, W⟩ ⟨-, -, -, hW⟩ ⟨h₁, h₂, h₃⟩
    obtain ⟨hW0, k₁, k₂, k₃⟩ := core_aux hW h₁ h₂ h₃
    simp only [toP, fromP, k₁, k₂, k₃, Prod.mk.injEq, true_and]
    field_simp
  · rintro ⟨x, y, z, u, v, w⟩ ⟨h₁, h₂, h₃⟩ - -
    exact ⟨by linear_combination h₂, by linear_combination h₃, by linear_combination h₁,
      by ring⟩
  · rintro ⟨x, y, z, u, v, w⟩ - ⟨hx, hy, hz⟩ -
    simp only [fromP, toP, Prod.mk.injEq, and_true]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp

/-- The common model is birational to the problems of the shape of V.21–V.23. -/
theorem core_T (e₁ e₂ : K) :
    IsBirat (Core e₁ e₂) coreDom (Tsol e₁ e₂) (xyzDom ∩ fromT ⁻¹' coreDom) toT fromT := by
  apply IsBirat.of_inv
  · rintro ⟨X₁, X₂, X₃, A₁, A₂, A₃, W⟩ ⟨c₁, c₂, c₃, hW⟩ ⟨h₁, h₂, h₃⟩
    obtain ⟨hW0, k₁, k₂, k₃⟩ := core_aux hW h₁ h₂ h₃
    refine ⟨⟨?_, ?_, ?_⟩, div_ne_zero hW0 h₁, div_ne_zero hW0 h₂, div_ne_zero hW0 h₃⟩
    · linear_combination (W / X₁) ^ 2 * c₁ +
        e₁ * (W / X₁) ^ 2 * (W / X₂ * (W / X₃) + X₁) * k₁
    · linear_combination (W / X₂) ^ 2 * c₂ +
        e₁ * (W / X₂) ^ 2 * (W / X₃ * (W / X₁) + X₂) * k₂
    · linear_combination (W / X₃) ^ 2 * c₃ +
        e₁ * (W / X₃) ^ 2 * (W / X₁ * (W / X₂) + X₃) * k₃
  · rintro ⟨X₁, X₂, X₃, A₁, A₂, A₃, W⟩ ⟨-, -, -, hW⟩ ⟨h₁, h₂, h₃⟩
    obtain ⟨hW0, k₁, k₂, k₃⟩ := core_aux hW h₁ h₂ h₃
    simp only [toT, fromT, k₁, k₂, k₃, Prod.mk.injEq, true_and]
    refine ⟨?_, ?_, ?_, ?_⟩
    · field_simp
    · field_simp
    · field_simp
    · field_simp
  · rintro ⟨x, y, z, u, v, w⟩ ⟨h₁, h₂, h₃⟩ ⟨hx, hy, hz⟩ -
    refine ⟨?_, ?_, ?_, by ring⟩
    · field_simp; linear_combination h₁
    · field_simp; linear_combination h₂
    · field_simp; linear_combination h₃
  · rintro ⟨x, y, z, u, v, w⟩ - ⟨hx, hy, hz⟩ -
    simp only [fromT, toT, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp

/-- V.21 is the case `(e₁, e₂) = (1, 1)` of the shape of V.21–V.23. -/
theorem V21_sol : Tsol (1 : K) 1 = {(x, y, z, u, v, w) | V21 x y z u v w} := by
  ext ⟨x, y, z, u, v, w⟩; simp [Tsol, V21]

/-- V.22 is the case `(1, -1)` of the shape of V.21–V.23. -/
theorem V22_sol : Tsol (1 : K) (-1) = {(x, y, z, u, v, w) | V22 x y z u v w} := by
  ext ⟨x, y, z, u, v, w⟩; simp [Tsol, V22, sub_eq_add_neg]

/-- V.23 is the case `(-1, 1)` of the shape of V.21–V.23. -/
theorem V23_sol : Tsol (-1 : K) 1 = {(x, y, z, u, v, w) | V23 x y z u v w} := by
  ext ⟨x, y, z, u, v, w⟩; simp only [Tsol, V23, Set.mem_ofPred_eq]; ring_nf

/-- V.24 is the case `(1, 1)` of the shape of V.24–V.26. -/
theorem V24_sol : Psol (1 : K) 1 = {(x, y, z, u, v, w) | V24 x y z u v w} := by
  ext ⟨x, y, z, u, v, w⟩; simp [Psol, V24]

/-- V.25 is the case `(1, -1)` of the shape of V.24–V.26. -/
theorem V25_sol : Psol (1 : K) (-1) = {(x, y, z, u, v, w) | V25 x y z u v w} := by
  ext ⟨x, y, z, u, v, w⟩; simp [Psol, V25, sub_eq_add_neg]

/-- V.26 is the case `(-1, 1)` of the shape of V.24–V.26. -/
theorem V26_sol : Psol (-1 : K) 1 = {(x, y, z, u, v, w) | V26 x y z u v w} := by
  ext ⟨x, y, z, u, v, w⟩; simp only [Psol, V26, Set.mem_ofPred_eq]; ring_nf

/-- Lemma 3.3: V.21 is birational over every field of characteristic not 2 to the double cover
`W² = 8 g(m₁) g(m₂) g(m₃)`, `g = gm`. -/
theorem V21_birat (h2 : (2 : K) ≠ 0) :
    IsBirat (conicP h2).Dsol ((conicP h2).Ddom ∩ (conicP h2).toCore ⁻¹' coreDom)
      {(x, y, z, u, v, w) | V21 x y z u v w}
      (xyzDom ∩ fromT ⁻¹' coreDom ∩ fromT ⁻¹' ((conicP h2).Ccod ∩ (conicP h2).fromCore ⁻¹'
        (conicP h2).Ddom))
      (toT ∘ (conicP h2).toCore) ((conicP h2).fromCore ∘ fromT) := by
  rw [← V21_sol]; exact (conicP h2).birat.trans (core_T _ _)

/-- Lemma 3.3: V.24 is birational to the same double cover as V.21. -/
theorem V24_birat (h2 : (2 : K) ≠ 0) :
    IsBirat (conicP h2).Dsol ((conicP h2).Ddom ∩ (conicP h2).toCore ⁻¹' coreDom)
      {(x, y, z, u, v, w) | V24 x y z u v w}
      (xyzDom ∩ fromP ⁻¹' coreDom ∩ fromP ⁻¹' ((conicP h2).Ccod ∩ (conicP h2).fromCore ⁻¹'
        (conicP h2).Ddom))
      (toP ∘ (conicP h2).toCore) ((conicP h2).fromCore ∘ fromP) := by
  rw [← V24_sol]; exact (conicP h2).birat.trans (core_P _ _)

/-- Lemma 3.3: V.22 is birational to the double cover `W² = 8 g⁺(m₁) g⁺(m₂) g⁺(m₃)`. -/
theorem V22_birat (h2 : (2 : K) ≠ 0) :
    IsBirat (conicM h2).Dsol ((conicM h2).Ddom ∩ (conicM h2).toCore ⁻¹' coreDom)
      {(x, y, z, u, v, w) | V22 x y z u v w}
      (xyzDom ∩ fromT ⁻¹' coreDom ∩ fromT ⁻¹' ((conicM h2).Ccod ∩ (conicM h2).fromCore ⁻¹'
        (conicM h2).Ddom))
      (toT ∘ (conicM h2).toCore) ((conicM h2).fromCore ∘ fromT) := by
  rw [← V22_sol]; exact (conicM h2).birat.trans (core_T _ _)

/-- Lemma 3.3: V.25 is birational to the same double cover as V.22. -/
theorem V25_birat (h2 : (2 : K) ≠ 0) :
    IsBirat (conicM h2).Dsol ((conicM h2).Ddom ∩ (conicM h2).toCore ⁻¹' coreDom)
      {(x, y, z, u, v, w) | V25 x y z u v w}
      (xyzDom ∩ fromP ⁻¹' coreDom ∩ fromP ⁻¹' ((conicM h2).Ccod ∩ (conicM h2).fromCore ⁻¹'
        (conicM h2).Ddom))
      (toP ∘ (conicM h2).toCore) ((conicM h2).fromCore ∘ fromP) := by
  rw [← V25_sol]; exact (conicM h2).birat.trans (core_P _ _)

/-- Lemma 3.3: V.23 is birational to the double cover `W² = 8 g⁺(m₁) g⁺(m₂) g⁺(m₃)`. -/
theorem V23_birat (h2 : (2 : K) ≠ 0) :
    IsBirat (conicN h2).Dsol ((conicN h2).Ddom ∩ (conicN h2).toCore ⁻¹' coreDom)
      {(x, y, z, u, v, w) | V23 x y z u v w}
      (xyzDom ∩ fromT ⁻¹' coreDom ∩ fromT ⁻¹' ((conicN h2).Ccod ∩ (conicN h2).fromCore ⁻¹'
        (conicN h2).Ddom))
      (toT ∘ (conicN h2).toCore) ((conicN h2).fromCore ∘ fromT) := by
  rw [← V23_sol]; exact (conicN h2).birat.trans (core_T _ _)

/-- Lemma 3.3: V.26 is birational to the same double cover as V.23. -/
theorem V26_birat (h2 : (2 : K) ≠ 0) :
    IsBirat (conicN h2).Dsol ((conicN h2).Ddom ∩ (conicN h2).toCore ⁻¹' coreDom)
      {(x, y, z, u, v, w) | V26 x y z u v w}
      (xyzDom ∩ fromP ⁻¹' coreDom ∩ fromP ⁻¹' ((conicN h2).Ccod ∩ (conicN h2).fromCore ⁻¹'
        (conicN h2).Ddom))
      (toP ∘ (conicN h2).toCore) ((conicN h2).fromCore ∘ fromP) := by
  rw [← V26_sol]; exact (conicN h2).birat.trans (core_P _ _)

end Arithmetica
