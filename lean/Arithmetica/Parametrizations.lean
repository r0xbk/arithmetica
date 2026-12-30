import Arithmetica.Problems

/-!
# Explicit rational parametrizations (plan item 14)

Proposition 3.17 decides rationality over `ℚ` by Iskovskikh's criterion, and Lemma 3.8 and
Computation 3.9 prove rationality over `ℚ̄` by Castelnuovo's criterion. This file gives explicit
birational maps from the plane (for IV.7, from 3-space) instead, over every field that contains
the elements named in the hypotheses.

Two general constructions do the work:
* `SectionData.ratParam`: a conic bundle with a section is rational, by the lines through the
  section.
* `PencilData.ratParam`: a conic bundle whose standard model has three essential degenerate
  fibres is the pencil of plane conics through four conjugate points. Given linear maps `M(t)`
  and `N(t)` with `N(t)M(t) = M(t)N(t) = e(t)I` that take the conic over `t` to a member of the
  pencil and back, the point `(X, Y)` of the plane goes to the member `t` of the pencil through
  `(X : Y : 1)` and the point `N(t)(X, Y, 1)` of the conic over `t`.

The maps `M(t)` were found by computer algebra: four conjugate sections of the conic bundle,
defined over a biquadratic extension, and the projectivity that sends them to the four base
points. Lean checks the result.

* VI.14 and VI.15 over every field of characteristic not 2 (Proposition 3.17(d); the explicit
  form of `arithmetica-rationality.typ`, Theorem 4): `VI14_ratParam`, `VI15_ratParam`.
* VI.3, VI.4 and VI.5 when `a` (resp. `-a`) is a square (Proposition 3.17(b), "if"):
  `VI3_ratParam_sq`, `VI5_ratParam_sq`.
* IV.32 when `a - 1`, `-(a + 1)` or `a² - 1` is a square (Proposition 3.17(a), "if"):
  `IV32_ratParam₁`, `IV32_ratParam₂`, `IV32_ratParam₃` with `IV32_sq_param`.
* VI.12 and VI.13 over every field containing `√-2` (Proposition 3.17(c), Computation 3.9):
  `VI12_ratParam`, `VI13_ratParam`.
* IV.7 over every field containing `i` (Lemma 3.8, sharpened from `ℚ̄`): `IV7_ratParam`.
-/

namespace Arithmetica

variable {K : Type*} [Field K]

/-! ## Conic bundles that are pencils of conics -/

/-- A conic bundle `c₁(t)U² + c₂(t)V² + c₃(t)W² = 0` over the `t`-line, a pencil of plane conics
`(d₁ + td₁')x² + (d₂ + td₂')y² + (d₃ + td₃')z² = 0`, and two families of linear maps
`M(t) = (mᵢⱼ(t))`, `N(t) = (nᵢⱼ(t))` between their planes. -/
structure PencilData (K : Type*) where
  /-- coefficient of `U²` in the conic bundle -/
  c₁ : K → K
  /-- coefficient of `V²` -/
  c₂ : K → K
  /-- coefficient of `W²` -/
  c₃ : K → K
  /-- constant part of the coefficient of `x²` in the pencil -/
  d₁ : K
  /-- `t`-part of the coefficient of `x²` -/
  d₁' : K
  /-- constant part of the coefficient of `y²` -/
  d₂ : K
  /-- `t`-part of the coefficient of `y²` -/
  d₂' : K
  /-- constant part of the coefficient of `z²` -/
  d₃ : K
  /-- `t`-part of the coefficient of `z²` -/
  d₃' : K
  /-- entry of `M(t)` -/
  m₁₁ : K → K
  /-- entry of `M(t)` -/
  m₁₂ : K → K
  /-- entry of `M(t)` -/
  m₁₃ : K → K
  /-- entry of `M(t)` -/
  m₂₁ : K → K
  /-- entry of `M(t)` -/
  m₂₂ : K → K
  /-- entry of `M(t)` -/
  m₂₃ : K → K
  /-- entry of `M(t)` -/
  m₃₁ : K → K
  /-- entry of `M(t)` -/
  m₃₂ : K → K
  /-- entry of `M(t)` -/
  m₃₃ : K → K
  /-- entry of `N(t)` -/
  n₁₁ : K → K
  /-- entry of `N(t)` -/
  n₁₂ : K → K
  /-- entry of `N(t)` -/
  n₁₃ : K → K
  /-- entry of `N(t)` -/
  n₂₁ : K → K
  /-- entry of `N(t)` -/
  n₂₂ : K → K
  /-- entry of `N(t)` -/
  n₂₃ : K → K
  /-- entry of `N(t)` -/
  n₃₁ : K → K
  /-- entry of `N(t)` -/
  n₃₂ : K → K
  /-- entry of `N(t)` -/
  n₃₃ : K → K
  /-- `N(t)M(t) = M(t)N(t) = e(t)I` -/
  e : K → K
  /-- `M(t)` multiplies the forms by `λ(t)` -/
  lam : K → K
  /-- `N(t)` multiplies the forms by `μ(t)` -/
  mu : K → K

namespace PencilData

variable (P : PencilData K)

/-- The conic of the bundle over `t`. -/
def qC (t U V W : K) : K := P.c₁ t * U ^ 2 + P.c₂ t * V ^ 2 + P.c₃ t * W ^ 2

/-- The member of the pencil with parameter `t`. -/
def qD (t x y z : K) : K :=
  (P.d₁ + t * P.d₁') * x ^ 2 + (P.d₂ + t * P.d₂') * y ^ 2 + (P.d₃ + t * P.d₃') * z ^ 2

/-- First row of `M(t)`. -/
def M₁ (t U V W : K) : K := P.m₁₁ t * U + P.m₁₂ t * V + P.m₁₃ t * W
/-- Second row of `M(t)`. -/
def M₂ (t U V W : K) : K := P.m₂₁ t * U + P.m₂₂ t * V + P.m₂₃ t * W
/-- Third row of `M(t)`. -/
def M₃ (t U V W : K) : K := P.m₃₁ t * U + P.m₃₂ t * V + P.m₃₃ t * W
/-- First row of `N(t)`. -/
def N₁ (t X Y Z : K) : K := P.n₁₁ t * X + P.n₁₂ t * Y + P.n₁₃ t * Z
/-- Second row of `N(t)`. -/
def N₂ (t X Y Z : K) : K := P.n₂₁ t * X + P.n₂₂ t * Y + P.n₂₃ t * Z
/-- Third row of `N(t)`. -/
def N₃ (t X Y Z : K) : K := P.n₃₁ t * X + P.n₃₂ t * Y + P.n₃₃ t * Z

/-- `M(t)` and `N(t)` are inverse up to `e(t)`, and they map the conic of the bundle over `t` and
the member `t` of the pencil to each other. -/
structure Valid : Prop where
  NM : ∀ t U V W, P.N₁ t (P.M₁ t U V W) (P.M₂ t U V W) (P.M₃ t U V W) = P.e t * U ∧
    P.N₂ t (P.M₁ t U V W) (P.M₂ t U V W) (P.M₃ t U V W) = P.e t * V ∧
    P.N₃ t (P.M₁ t U V W) (P.M₂ t U V W) (P.M₃ t U V W) = P.e t * W
  MN : ∀ t X Y Z, P.M₁ t (P.N₁ t X Y Z) (P.N₂ t X Y Z) (P.N₃ t X Y Z) = P.e t * X ∧
    P.M₂ t (P.N₁ t X Y Z) (P.N₂ t X Y Z) (P.N₃ t X Y Z) = P.e t * Y ∧
    P.M₃ t (P.N₁ t X Y Z) (P.N₂ t X Y Z) (P.N₃ t X Y Z) = P.e t * Z
  simM : ∀ t U V W,
    P.qD t (P.M₁ t U V W) (P.M₂ t U V W) (P.M₃ t U V W) = P.lam t * P.qC t U V W
  simN : ∀ t X Y Z,
    P.qC t (P.N₁ t X Y Z) (P.N₂ t X Y Z) (P.N₃ t X Y Z) = P.mu t * P.qD t X Y Z

/-- The coefficient of `t` in `qD t X Y 1`. -/
def A (X Y : K) : K := P.d₁' * X ^ 2 + P.d₂' * Y ^ 2 + P.d₃'

/-- The member of the pencil through `(X : Y : 1)`. -/
def tOf (X Y : K) : K := -(P.d₁ * X ^ 2 + P.d₂ * Y ^ 2 + P.d₃) / P.A X Y

/-- The parametrization of the bundle by the plane: `t = tOf X Y`, `(U : V : 1) = N(t)(X, Y, 1)`. -/
def fromPlane : K × K → K × K × K
  | (X, Y) => (P.tOf X Y, P.N₁ (P.tOf X Y) X Y 1 / P.N₃ (P.tOf X Y) X Y 1,
      P.N₂ (P.tOf X Y) X Y 1 / P.N₃ (P.tOf X Y) X Y 1)

/-- Its inverse: `(X : Y : 1) = M(t)(U, V, 1)`. -/
def toPlane : K × K × K → K × K
  | (t, U, V) => (P.M₁ t U V 1 / P.M₃ t U V 1, P.M₂ t U V 1 / P.M₃ t U V 1)

/-- The affine conic bundle `qC t U V 1 = 0`. -/
def bundle : Set (K × K × K) := {(t, U, V) | P.qC t U V 1 = 0}

/-- The points of the plane where the parametrization is defined. -/
def domP : Set (K × K) :=
  {(X, Y) | P.A X Y ≠ 0 ∧ P.e (P.tOf X Y) ≠ 0 ∧ P.N₃ (P.tOf X Y) X Y 1 ≠ 0}

/-- The points of the bundle where the inverse is defined. -/
def codB : Set (K × K × K) := {(t, U, V) | P.e t ≠ 0 ∧ P.M₃ t U V 1 ≠ 0}

theorem M_div {t a b d : K} (hd : d ≠ 0) :
    P.M₁ t (a / d) (b / d) 1 = P.M₁ t a b d / d ∧ P.M₂ t (a / d) (b / d) 1 = P.M₂ t a b d / d ∧
      P.M₃ t (a / d) (b / d) 1 = P.M₃ t a b d / d := by
  simp only [M₁, M₂, M₃]; refine ⟨?_, ?_, ?_⟩ <;> field_simp

theorem N_div {t a b d : K} (hd : d ≠ 0) :
    P.N₁ t (a / d) (b / d) 1 = P.N₁ t a b d / d ∧ P.N₂ t (a / d) (b / d) 1 = P.N₂ t a b d / d ∧
      P.N₃ t (a / d) (b / d) 1 = P.N₃ t a b d / d := by
  simp only [N₁, N₂, N₃]; refine ⟨?_, ?_, ?_⟩ <;> field_simp

theorem qC_div {t a b d : K} (hd : d ≠ 0) : P.qC t (a / d) (b / d) 1 = P.qC t a b d / d ^ 2 := by
  simp only [qC]; field_simp

theorem qD_div {t a b d : K} (hd : d ≠ 0) : P.qD t (a / d) (b / d) 1 = P.qD t a b d / d ^ 2 := by
  simp only [qD]; field_simp

theorem qD_one (t X Y : K) :
    P.qD t X Y 1 = (P.d₁ * X ^ 2 + P.d₂ * Y ^ 2 + P.d₃) + t * P.A X Y := by
  simp only [qD, A]; ring

theorem qD_tOf {X Y : K} (hA : P.A X Y ≠ 0) : P.qD (P.tOf X Y) X Y 1 = 0 := by
  rw [qD_one, tOf, div_mul_cancel₀ _ hA]; ring

theorem tOf_eq {t X Y : K} (hA : P.A X Y ≠ 0) (h : P.qD t X Y 1 = 0) : P.tOf X Y = t := by
  unfold tOf; rw [div_eq_iff hA]; rw [qD_one] at h; linear_combination -h

/-- A conic bundle with such data is rational: the plane parametrizes it through the pencil. -/
theorem ratParam (hP : P.Valid) :
    IsRatParam P.domP P.bundle (P.codB ∩ P.toPlane ⁻¹' P.domP) P.fromPlane P.toPlane := by
  apply IsRatParam.of_inv
  · rintro ⟨X, Y⟩ ⟨hA, he, hn⟩
    set t := P.tOf X Y
    have hpen : P.qD t X Y 1 = 0 := P.qD_tOf hA
    obtain ⟨-, -, hmz⟩ := hP.MN t X Y 1
    obtain ⟨-, -, hz⟩ := P.M_div (t := t) (a := P.N₁ t X Y 1) (b := P.N₂ t X Y 1) hn
    refine ⟨?_, he, ?_⟩
    · change P.qC t (P.N₁ t X Y 1 / P.N₃ t X Y 1) (P.N₂ t X Y 1 / P.N₃ t X Y 1) 1 = 0
      rw [P.qC_div hn, hP.simN, hpen, mul_zero, zero_div]
    · change P.M₃ t (P.N₁ t X Y 1 / P.N₃ t X Y 1) (P.N₂ t X Y 1 / P.N₃ t X Y 1) 1 ≠ 0
      rw [hz, hmz, mul_one]
      exact div_ne_zero he hn
  · rintro ⟨X, Y⟩ ⟨hA, he, hn⟩
    set t := P.tOf X Y
    obtain ⟨hx, hy, hz⟩ := P.M_div (t := t) (a := P.N₁ t X Y 1) (b := P.N₂ t X Y 1) hn
    obtain ⟨hmx, hmy, hmz⟩ := hP.MN t X Y 1
    simp only [fromPlane, toPlane, Prod.mk.injEq]
    rw [hx, hy, hz, hmx, hmy, hmz, mul_one]
    constructor <;> field_simp
  · rintro ⟨t, U, V⟩ hB ⟨he, hm⟩ ⟨hA, -, -⟩
    simp only [Set.mem_ofPred_eq, bundle] at hB
    simp only [toPlane] at hA ⊢
    have hpen : P.qD t (P.M₁ t U V 1 / P.M₃ t U V 1) (P.M₂ t U V 1 / P.M₃ t U V 1) 1 = 0 := by
      rw [P.qD_div hm, hP.simM, hB, mul_zero, zero_div]
    have htt := P.tOf_eq hA hpen
    obtain ⟨hx, hy, hz⟩ := P.N_div (t := t) (a := P.M₁ t U V 1) (b := P.M₂ t U V 1) hm
    obtain ⟨hnx, hny, hnz⟩ := hP.NM t U V 1
    simp only [fromPlane, htt, Prod.mk.injEq, true_and]
    rw [hx, hy, hz, hnx, hny, hnz, mul_one]
    constructor <;> field_simp

end PencilData

/-! ## VI.14 and VI.15 (Proposition 3.17(d)) -/

namespace VI14Param

/-- The pencil data for VI.14: the conic bundle `(t² + 1)V² - 2tU² = t³ - t` over the shape `t`,
and the pencil `(t + 1)x² + 2ty² - 2z² = 0`, i.e. `s(x² - 2z²) + (y² + z²) = 0` with
`s = (t + 1)/(2t)`, of the conics through the four points `(±√2 : ±i : 1)`. `M(t)` sends four
conjugate sections of the bundle, defined over `ℚ(√2, i)(t)`, to these four points. -/
def pencil : PencilData K where
  c₁ t := -2 * t
  c₂ t := t ^ 2 + 1
  c₃ t := -(t ^ 3 - t)
  d₁ := 1
  d₁' := 1
  d₂ := 0
  d₂' := 2
  d₃ := -2
  d₃' := 0
  m₁₁ t := 2 * t * (t - 1)
  m₁₂ _ := 0
  m₁₃ t := -2 * t * (t - 1)
  m₂₁ t := 2 * t
  m₂₂ t := -(t ^ 2 + 1)
  m₂₃ t := t * (t ^ 2 - 1)
  m₃₁ t := -2 * t
  m₃₂ t := t * (t ^ 2 + 1)
  m₃₃ t := -t * (t ^ 2 - 1)
  n₁₁ t := t ^ 2 - 1
  n₁₂ t := 2 * t
  n₁₃ _ := 2
  n₂₁ _ := 0
  n₂₂ t := 2 * t
  n₂₃ t := 2 * t
  n₃₁ _ := -2
  n₃₂ t := 2 * t
  n₃₃ _ := 2
  e t := 2 * t * (t - 1) * (t ^ 2 + 1)
  lam t := -(2 * t * (t - 1) * (t ^ 2 + 1))
  mu t := -(2 * t * (t - 1) * (t ^ 2 + 1))

theorem pencil_valid : (pencil (K := K)).Valid := by
  refine ⟨fun t U V W => ?_, fun t X Y Z => ?_, fun t U V W => ?_, fun t X Y Z => ?_⟩ <;>
    simp only [pencil, PencilData.M₁, PencilData.M₂, PencilData.M₃, PencilData.N₁,
      PencilData.N₂, PencilData.N₃, PencilData.qC, PencilData.qD]
  · exact ⟨by ring, by ring, by ring⟩
  · exact ⟨by ring, by ring, by ring⟩
  · ring
  · ring

theorem mem_bundle (t U V : K) :
    (t, U, V) ∈ (pencil (K := K)).bundle ↔ (t ^ 2 + 1) * V ^ 2 - 2 * t * U ^ 2 = t ^ 3 - t := by
  simp only [PencilData.bundle, PencilData.qC, pencil, Set.mem_ofPred_eq]
  constructor <;> intro h <;> linear_combination h

/-- `Q(t, V) = t² + t - (t - 1)V²`: the triangle of shape `t` has scale `2t/((t - 1)Q)`. -/
def Q (t V : K) : K := t ^ 2 + t - (t - 1) * V ^ 2

/-- From the bundle to VI.14: the triangle `k(2t, t² - 1, t² + 1)` with `k = 2t/((t - 1)Q)`,
and `u = (t - 1)kU`, `v = (t - 1)kV`. -/
def toVI14 : K × K × K → K × K × K × K × K
  | (t, U, V) =>
    (4 * t ^ 2 / ((t - 1) * Q t V), 2 * t * (t + 1) / Q t V,
      2 * t * (t ^ 2 + 1) / ((t - 1) * Q t V), 2 * t * U / Q t V, 2 * t * V / Q t V)

/-- From VI.14 to the bundle: the shape `t = (h + b)/p`, and `U = 2tu/(h + b - p)`,
`V = 2tv/(h + b - p)`. -/
def fromVI14 : K × K × K × K × K → K × K × K
  | (p, b, h, u, v) =>
    ((h + b) / p, 2 * ((h + b) / p) * u / (h + b - p), 2 * ((h + b) / p) * v / (h + b - p))

/-- The solutions of VI.14. -/
def sol : Set (K × K × K × K × K) := {(p, b, h, u, v) | VI14 p b h u v}

/-- The points of the bundle off the fibres `t = 0, 1` and off `Q = 0`. -/
def domB : Set (K × K × K) := {(t, _U, V) : K × K × K | t ≠ 0 ∧ t - 1 ≠ 0 ∧ Q t V ≠ 0}

/-- The solutions with `p ≠ 0`, `h + b ≠ 0`, `h + b ≠ p`. -/
def codT : Set (K × K × K × K × K) :=
  {(p, b, h, _u, _v) : K × K × K × K × K | p ≠ 0 ∧ h + b ≠ 0 ∧ h + b - p ≠ 0}

/-- VI.14 is birational to its conic bundle over the shape (`arithmetica-rationality.typ`, §7,
with `U` and `V` divided by `t - 1`). -/
theorem birat_bundle (h2 : (2 : K) ≠ 0) {T : Set (K × K × K)}
    (hT : ∀ t U V, (t, U, V) ∈ T ↔ (t ^ 2 + 1) * V ^ 2 - 2 * t * U ^ 2 = t ^ 3 - t) :
    IsBirat T domB sol codT toVI14 fromVI14 := by
  have h4 := four_ne_zero_of_two h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨t, U, V⟩ ⟨hB, ht, ht1, hQ⟩
    rw [hT] at hB
    have hp : 4 * t ^ 2 / ((t - 1) * Q t V) ≠ 0 :=
      div_ne_zero (mul_ne_zero h4 (pow_ne_zero 2 ht)) (mul_ne_zero ht1 hQ)
    have hhb : 2 * t * (t ^ 2 + 1) / ((t - 1) * Q t V) + 2 * t * (t + 1) / Q t V =
        4 * t ^ 3 / ((t - 1) * Q t V) := by field_simp; ring
    have hs : 2 * t * (t ^ 2 + 1) / ((t - 1) * Q t V) + 2 * t * (t + 1) / Q t V -
        4 * t ^ 2 / ((t - 1) * Q t V) = 4 * t ^ 2 / Q t V := by field_simp; ring
    have key : 4 * t ^ 2 / ((t - 1) * Q t V) * (2 * t * (t + 1) / Q t V) -
        2 * (2 * t * (t ^ 2 + 1) / ((t - 1) * Q t V)) - 2 * (2 * t * U / Q t V) ^ 2 =
        4 * t / Q t V ^ 2 * ((t ^ 2 + 1) * V ^ 2 - 2 * t * U ^ 2 - (t ^ 3 - t)) := by
      simp only [Q]; field_simp; ring
    refine ⟨⟨?_, ?_, ?_⟩, hp, ?_, ?_⟩
    · field_simp; ring
    · linear_combination key + 4 * t / Q t V ^ 2 * hB
    · simp only [Q] at hQ ⊢; field_simp; ring
    · rw [hhb]; exact div_ne_zero (mul_ne_zero h4 (pow_ne_zero 3 ht)) (mul_ne_zero ht1 hQ)
    · rw [hs]; exact div_ne_zero (mul_ne_zero h4 (pow_ne_zero 2 ht)) hQ
  · rintro ⟨p, b, h, u, v⟩ ⟨⟨e1, e2, e3⟩, hp, hhb, hs⟩
    simp only [fromVI14]
    have ht : (h + b) / p ≠ 0 := div_ne_zero hhb hp
    have ht1 : (h + b) / p - 1 = (h + b - p) / p := by field_simp
    have hQ : Q ((h + b) / p) (2 * ((h + b) / p) * v / (h + b - p)) =
        4 * ((h + b) / p) ^ 2 / (h + b - p) := by
      have key : Q ((h + b) / p) (2 * ((h + b) / p) * v / (h + b - p)) -
          4 * ((h + b) / p) ^ 2 / (h + b - p) =
          (-((h + b) / p) * (p ^ 2 + b ^ 2 - h ^ 2) +
            2 * ((h + b) / p) ^ 2 * (p * b - 2 * p - 2 * v ^ 2)) / (p * (h + b - p)) := by
        simp only [Q]; field_simp; ring
      have z1 : p ^ 2 + b ^ 2 - h ^ 2 = 0 := by linear_combination e1
      have z3 : p * b - 2 * p - 2 * v ^ 2 = 0 := by linear_combination e3
      rw [z1, z3] at key
      linear_combination key
    refine ⟨(hT _ _ _).2 ?_, ht, by rw [ht1]; exact div_ne_zero hs hp, ?_⟩
    · change (((h + b) / p) ^ 2 + 1) * (2 * ((h + b) / p) * v / (h + b - p)) ^ 2 -
          2 * ((h + b) / p) * (2 * ((h + b) / p) * u / (h + b - p)) ^ 2 =
          ((h + b) / p) ^ 3 - (h + b) / p
      have key : (((h + b) / p) ^ 2 + 1) * (2 * ((h + b) / p) * v / (h + b - p)) ^ 2 -
          2 * ((h + b) / p) * (2 * ((h + b) / p) * u / (h + b - p)) ^ 2 -
          (((h + b) / p) ^ 3 - (h + b) / p) =
          (h + b) * ((h + b - p) ^ 2 - 4 * (h + b)) / ((h + b - p) ^ 2 * p ^ 3) *
              (p ^ 2 + b ^ 2 - h ^ 2) +
            4 * ((h + b) / p) ^ 3 / (h + b - p) ^ 2 * (p * b - 2 * h - 2 * u ^ 2) -
            2 * ((h + b) / p) ^ 2 * (((h + b) / p) ^ 2 + 1) / (h + b - p) ^ 2 *
              (p * b - 2 * p - 2 * v ^ 2) := by
        field_simp; ring
      have z1 : p ^ 2 + b ^ 2 - h ^ 2 = 0 := by linear_combination e1
      have z2 : p * b - 2 * h - 2 * u ^ 2 = 0 := by linear_combination e2
      have z3 : p * b - 2 * p - 2 * v ^ 2 = 0 := by linear_combination e3
      rw [z1, z2, z3] at key
      linear_combination key
    · rw [hQ]; exact div_ne_zero (mul_ne_zero h4 (pow_ne_zero 2 ht)) hs
  · rintro ⟨t, U, V⟩ ⟨-, ht, ht1, hQ⟩
    have hhb : 2 * t * (t ^ 2 + 1) / ((t - 1) * Q t V) + 2 * t * (t + 1) / Q t V =
        4 * t ^ 3 / ((t - 1) * Q t V) := by field_simp; ring
    have hs : 2 * t * (t ^ 2 + 1) / ((t - 1) * Q t V) + 2 * t * (t + 1) / Q t V -
        4 * t ^ 2 / ((t - 1) * Q t V) = 4 * t ^ 2 / Q t V := by field_simp; ring
    simp only [toVI14, fromVI14, Prod.mk.injEq]
    rw [hs, hhb]
    have et : 4 * t ^ 3 / ((t - 1) * Q t V) / (4 * t ^ 2 / ((t - 1) * Q t V)) = t := by
      field_simp
    rw [et]
    refine ⟨rfl, ?_, ?_⟩ <;> field_simp <;> ring
  · rintro ⟨p, b, h, u, v⟩ ⟨⟨e1, e2, e3⟩, hp, hhb, hs⟩
    have ht : (h + b) / p ≠ 0 := div_ne_zero hhb hp
    have ht1 : (h + b) / p - 1 = (h + b - p) / p := by field_simp
    have hQ : Q ((h + b) / p) (2 * ((h + b) / p) * v / (h + b - p)) =
        4 * ((h + b) / p) ^ 2 / (h + b - p) := by
      have key : Q ((h + b) / p) (2 * ((h + b) / p) * v / (h + b - p)) -
          4 * ((h + b) / p) ^ 2 / (h + b - p) =
          (-((h + b) / p) * (p ^ 2 + b ^ 2 - h ^ 2) +
            2 * ((h + b) / p) ^ 2 * (p * b - 2 * p - 2 * v ^ 2)) / (p * (h + b - p)) := by
        simp only [Q]; field_simp; ring
      have z1 : p ^ 2 + b ^ 2 - h ^ 2 = 0 := by linear_combination e1
      have z3 : p * b - 2 * p - 2 * v ^ 2 = 0 := by linear_combination e3
      rw [z1, z3] at key
      linear_combination key
    simp only [fromVI14, toVI14, Prod.mk.injEq]
    rw [hQ, ht1]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · field_simp
    · field_simp; linear_combination (-2) * e1
    · field_simp; linear_combination 2 * e1
    · field_simp; ring
    · field_simp; ring

/-- `(p, b, h, u, v) ↦ (-p, -b, -h, u, v)`, which takes VI.14 to VI.15. -/
def neg3 : K × K × K × K × K → K × K × K × K × K
  | (p, b, h, u, v) => (-p, -b, -h, u, v)

/-- The solutions of VI.15. -/
def sol15 : Set (K × K × K × K × K) := {(p, b, h, u, v) | VI15 p b h u v}

end VI14Param

open VI14Param in
/-- Proposition 3.17(d), made explicit (`arithmetica-rationality.typ`, Theorem 4): VI.14 is
rational over every field of characteristic not 2. The parameters are a point `(X, Y)` of the
plane: the shape of the triangle is `t = (2 - X²)/(X² + 2Y²)`, so that `(X : Y : 1)` lies on the
member `s(x² - 2z²) + (y² + z²) = 0`, `s = (t + 1)/(2t)`, of the pencil of conics through the
four conjugate points `(±√2 : ±i : 1)`. -/
theorem VI14_ratParam (h2 : (2 : K) ≠ 0) :
    IsRatParam (pencil.domP ∩ pencil.fromPlane ⁻¹' domB) (sol (K := K))
      (codT ∩ fromVI14 ⁻¹' (pencil.codB ∩ pencil.toPlane ⁻¹' pencil.domP))
      (toVI14 ∘ pencil.fromPlane) (pencil.toPlane ∘ fromVI14) :=
  (pencil.ratParam pencil_valid).trans (birat_bundle h2 mem_bundle)

open VI14Param in
/-- Proposition 3.17(d): VI.15 is rational over every field of characteristic not 2, by
`VI14_ratParam` and `(p, b, h) ↦ (-p, -b, -h)`. -/
theorem VI15_ratParam (h2 : (2 : K) ≠ 0) :
    IsRatParam (pencil.domP ∩ pencil.fromPlane ⁻¹' domB) (sol15 (K := K))
      (neg3 ⁻¹' (codT ∩ fromVI14 ⁻¹' (pencil.codB ∩ pencil.toPlane ⁻¹' pencil.domP)))
      (neg3 ∘ (toVI14 ∘ pencil.fromPlane)) ((pencil.toPlane ∘ fromVI14) ∘ neg3) := by
  refine (VI14_ratParam h2).comp_iso ?_ ?_ ?_
  · rintro ⟨p, b, h, u, v⟩; simp [neg3]
  · rintro ⟨p, b, h, u, v⟩; simp [neg3]
  · rintro ⟨p, b, h, u, v⟩
    simp only [sol, sol15, neg3, Set.mem_ofPred_eq, VI14, VI15]
    constructor <;> rintro ⟨e1, e2, e3⟩ <;>
      exact ⟨by linear_combination e1, by linear_combination e2, by linear_combination e3⟩

/-! ## Conic bundles with a section -/

/-- A conic bundle `c₁(t)U² + c₂(t)V² + c₃(t) = 0` over the `t`-line with a section
`(U₀(t), V₀(t))`. -/
structure SectionData (K : Type*) where
  /-- coefficient of `U²` -/
  c₁ : K → K
  /-- coefficient of `V²` -/
  c₂ : K → K
  /-- constant term -/
  c₃ : K → K
  /-- first coordinate of the section -/
  U₀ : K → K
  /-- second coordinate of the section -/
  V₀ : K → K

namespace SectionData

variable (S : SectionData K)

/-- The affine conic bundle. -/
def bundle : Set (K × K × K) := {(t, U, V) | S.c₁ t * U ^ 2 + S.c₂ t * V ^ 2 + S.c₃ t = 0}

/-- The parameter of the second point of the conic over `t` on the line of slope `m` through the
section. -/
def lam (t m : K) : K :=
  -2 * (S.c₁ t * S.U₀ t + S.c₂ t * S.V₀ t * m) / (S.c₁ t + S.c₂ t * m ^ 2)

/-- The parametrization `(t, m) ↦ (t, U₀ + λ, V₀ + mλ)`. -/
def toFun : K × K → K × K × K
  | (t, m) => (t, S.U₀ t + S.lam t m, S.V₀ t + m * S.lam t m)

/-- Its inverse: the slope of the line from the section. -/
def invFun : K × K × K → K × K
  | (t, U, V) => (t, (V - S.V₀ t) / (U - S.U₀ t))

/-- The parameters where the construction makes sense. -/
def dom : Set (K × K) :=
  {(t, m) | S.c₁ t + S.c₂ t * m ^ 2 ≠ 0 ∧ S.c₁ t * S.U₀ t + S.c₂ t * S.V₀ t * m ≠ 0}

/-- The points of the bundle off the line `U = U₀(t)`. -/
def cod₀ : Set (K × K × K) := {(t, U, _V) : K × K × K | U - S.U₀ t ≠ 0}

/-- A conic bundle with a section is rational: the lines through the section. -/
theorem ratParam (h2 : (2 : K) ≠ 0)
    (hS : ∀ t, S.c₁ t * S.U₀ t ^ 2 + S.c₂ t * S.V₀ t ^ 2 + S.c₃ t = 0) :
    IsRatParam S.dom S.bundle (S.cod₀ ∩ S.invFun ⁻¹' S.dom) S.toFun S.invFun := by
  apply IsRatParam.of_inv
  · rintro ⟨t, m⟩ ⟨hq, hl⟩
    have hlam : S.lam t m * (S.c₁ t + S.c₂ t * m ^ 2) =
        -2 * (S.c₁ t * S.U₀ t + S.c₂ t * S.V₀ t * m) := div_mul_cancel₀ _ hq
    have hl0 : S.lam t m ≠ 0 := div_ne_zero (mul_ne_zero (neg_ne_zero.2 h2) hl) hq
    refine ⟨?_, ?_⟩
    · change S.c₁ t * (S.U₀ t + S.lam t m) ^ 2 + S.c₂ t * (S.V₀ t + m * S.lam t m) ^ 2 + S.c₃ t = 0
      linear_combination hS t + S.lam t m * hlam
    · change S.U₀ t + S.lam t m - S.U₀ t ≠ 0
      rw [add_sub_cancel_left]; exact hl0
  · rintro ⟨t, m⟩ ⟨hq, hl⟩
    have hl0 : S.lam t m ≠ 0 := div_ne_zero (mul_ne_zero (neg_ne_zero.2 h2) hl) hq
    simp only [toFun, invFun, add_sub_cancel_left, Prod.mk.injEq, true_and]
    field_simp
  · rintro ⟨t, U, V⟩ hB hU ⟨hq, -⟩
    simp only [Set.mem_ofPred_eq, bundle] at hB
    have hU' : U - S.U₀ t ≠ 0 := hU
    simp only [invFun] at hq ⊢
    set m := (V - S.V₀ t) / (U - S.U₀ t) with hm
    have hVm : V - S.V₀ t = m * (U - S.U₀ t) := by rw [hm, div_mul_cancel₀ _ hU']
    have hkey : (U - S.U₀ t) * ((U - S.U₀ t) * (S.c₁ t + S.c₂ t * m ^ 2) +
        2 * (S.c₁ t * S.U₀ t + S.c₂ t * S.V₀ t * m)) = 0 := by
      have hV : V = S.V₀ t + m * (U - S.U₀ t) := by linear_combination hVm
      rw [hV] at hB
      linear_combination hB - hS t
    have hlam : S.lam t m = U - S.U₀ t := by
      unfold lam; rw [div_eq_iff hq]
      linear_combination -((mul_eq_zero.1 hkey).resolve_left hU')
    simp only [toFun, hlam, Prod.mk.injEq, true_and]
    constructor
    · ring
    · linear_combination -hVm

end SectionData

/-! ## VI.12 and VI.13 over `ℚ(√-2)` (Proposition 3.17(c), Computation 3.9) -/

namespace VI13Param

/-- The conic bundle of VI.13 over the shape `t`, `2tV² - (t² - 1)U² = -t(t² - 1)(t² - 2t - 1)`
(`arithmetica-rationality.typ`, §7), with the section `(U, V) = (st, s(t² - 1)/2)`, `s² = -2`. -/
def secData (s : K) : SectionData K where
  c₁ t := -(t ^ 2 - 1)
  c₂ t := 2 * t
  c₃ t := t * (t ^ 2 - 1) * (t ^ 2 - 2 * t - 1)
  U₀ t := s * t
  V₀ t := s * (t ^ 2 - 1) / 2

theorem secData_section {s : K} (h2 : (2 : K) ≠ 0) (hs : s ^ 2 = -2) (t : K) :
    (secData s).c₁ t * (secData s).U₀ t ^ 2 + (secData s).c₂ t * (secData s).V₀ t ^ 2 +
      (secData s).c₃ t = 0 := by
  simp only [secData]
  field_simp
  linear_combination (-(2 * t ^ 4) + 2 * t ^ 2 + t * (t ^ 2 - 1) ^ 2) * hs

/-- From the bundle to VI.13: the triangle `k(2t, t² - 1, t² + 1)` with `k = 2t/(t³ - t - U²)`,
and `u = kU`, `v = kV`. -/
def toVI13 : K × K × K → K × K × K × K × K
  | (t, U, V) =>
    (4 * t ^ 2 / (t ^ 3 - t - U ^ 2), 2 * t * (t ^ 2 - 1) / (t ^ 3 - t - U ^ 2),
      2 * t * (t ^ 2 + 1) / (t ^ 3 - t - U ^ 2), 2 * t * U / (t ^ 3 - t - U ^ 2),
      2 * t * V / (t ^ 3 - t - U ^ 2))

/-- From VI.13 to the bundle: the shape `t = (h + b)/p`, and `U = 2tu/p`, `V = 2tv/p`. -/
def fromVI13 : K × K × K × K × K → K × K × K
  | (p, b, h, u, v) => ((h + b) / p, 2 * ((h + b) / p) * u / p, 2 * ((h + b) / p) * v / p)

/-- The solutions of VI.13. -/
def sol : Set (K × K × K × K × K) := {(p, b, h, u, v) | VI13 p b h u v}

/-- The solutions of VI.12. -/
def sol12 : Set (K × K × K × K × K) := {(p, b, h, u, v) | VI12 p b h u v}

/-- The points of the bundle with `t ≠ 0` and `t³ - t ≠ U²`. -/
def domB : Set (K × K × K) := {(t, U, _V) : K × K × K | t ≠ 0 ∧ t ^ 3 - t - U ^ 2 ≠ 0}

/-- The solutions with `p ≠ 0` and `h + b ≠ 0`. -/
def codT : Set (K × K × K × K × K) :=
  {(p, b, h, _u, _v) : K × K × K × K × K | p ≠ 0 ∧ h + b ≠ 0}

/-- VI.13 is birational to its conic bundle over the shape. -/
theorem birat_bundle (h2 : (2 : K) ≠ 0) {T : Set (K × K × K)}
    (hT : ∀ t U V, (t, U, V) ∈ T ↔
      2 * t * V ^ 2 - (t ^ 2 - 1) * U ^ 2 = -(t * (t ^ 2 - 1) * (t ^ 2 - 2 * t - 1))) :
    IsBirat T domB sol codT toVI13 fromVI13 := by
  have h4 := four_ne_zero_of_two h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨t, U, V⟩ ⟨hB, ht, hD⟩
    rw [hT] at hB
    have key : 4 * t ^ 2 / (t ^ 3 - t - U ^ 2) * (2 * t * (t ^ 2 - 1) / (t ^ 3 - t - U ^ 2)) -
        2 * (2 * t * (t ^ 2 - 1) / (t ^ 3 - t - U ^ 2)) -
        2 * (2 * t * V / (t ^ 3 - t - U ^ 2)) ^ 2 =
        -(4 * t / (t ^ 3 - t - U ^ 2) ^ 2) *
          (2 * t * V ^ 2 - (t ^ 2 - 1) * U ^ 2 + t * (t ^ 2 - 1) * (t ^ 2 - 2 * t - 1)) := by
      field_simp; ring
    have hhb : 2 * t * (t ^ 2 + 1) / (t ^ 3 - t - U ^ 2) +
        2 * t * (t ^ 2 - 1) / (t ^ 3 - t - U ^ 2) = 4 * t ^ 3 / (t ^ 3 - t - U ^ 2) := by
      field_simp; ring
    refine ⟨⟨?_, ?_, ?_⟩, div_ne_zero (mul_ne_zero h4 (pow_ne_zero 2 ht)) hD, ?_⟩
    · field_simp; ring
    · field_simp; ring
    · linear_combination key - 4 * t / (t ^ 3 - t - U ^ 2) ^ 2 * hB
    · rw [hhb]; exact div_ne_zero (mul_ne_zero h4 (pow_ne_zero 3 ht)) hD
  · rintro ⟨p, b, h, u, v⟩ ⟨⟨e1, e2, e3⟩, hp, hhb⟩
    simp only [fromVI13]
    have ht : (h + b) / p ≠ 0 := div_ne_zero hhb hp
    have hD : ((h + b) / p) ^ 3 - (h + b) / p - (2 * ((h + b) / p) * u / p) ^ 2 =
        4 * ((h + b) / p) ^ 2 / p := by
      have key : ((h + b) / p) ^ 3 - (h + b) / p - (2 * ((h + b) / p) * u / p) ^ 2 -
          4 * ((h + b) / p) ^ 2 / p =
          (h + b) / p ^ 3 * (h ^ 2 - b ^ 2 - p ^ 2) +
            2 * ((h + b) / p) ^ 2 / p ^ 2 * (p * b - 2 * p - 2 * u ^ 2) := by
        field_simp; ring
      have z1 : h ^ 2 - b ^ 2 - p ^ 2 = 0 := by linear_combination -e1
      have z2 : p * b - 2 * p - 2 * u ^ 2 = 0 := by linear_combination e2
      rw [z1, z2] at key
      linear_combination key
    refine ⟨(hT _ _ _).2 ?_, ht, ?_⟩
    · have key : 2 * ((h + b) / p) * (2 * ((h + b) / p) * v / p) ^ 2 -
          (((h + b) / p) ^ 2 - 1) * (2 * ((h + b) / p) * u / p) ^ 2 +
          (h + b) / p * (((h + b) / p) ^ 2 - 1) * (((h + b) / p) ^ 2 - 2 * ((h + b) / p) - 1) =
          (h + b) * (-p ^ 2 - 2 * p * b + b ^ 2 - 2 * p * h + 2 * b * h + h ^ 2 + 4 * b + 4 * h) /
              p ^ 5 * (h ^ 2 - b ^ 2 - p ^ 2) +
            2 * ((h + b) / p) ^ 2 * (((h + b) / p) ^ 2 - 1) / p ^ 2 * (p * b - 2 * p - 2 * u ^ 2) -
            4 * ((h + b) / p) ^ 3 / p ^ 2 * (p * b - 2 * b - 2 * v ^ 2) := by
        field_simp; ring
      have z1 : h ^ 2 - b ^ 2 - p ^ 2 = 0 := by linear_combination -e1
      have z2 : p * b - 2 * p - 2 * u ^ 2 = 0 := by linear_combination e2
      have z3 : p * b - 2 * b - 2 * v ^ 2 = 0 := by linear_combination e3
      rw [z1, z2, z3] at key
      linear_combination key
    · rw [hD]; exact div_ne_zero (mul_ne_zero h4 (pow_ne_zero 2 ht)) hp
  · rintro ⟨t, U, V⟩ ⟨-, ht, hD⟩
    have hD' : t * (t ^ 2 - 1) - U ^ 2 ≠ 0 := by intro h; apply hD; linear_combination h
    have hhb : 2 * t * (t ^ 2 + 1) / (t ^ 3 - t - U ^ 2) +
        2 * t * (t ^ 2 - 1) / (t ^ 3 - t - U ^ 2) = 4 * t ^ 3 / (t ^ 3 - t - U ^ 2) := by
      field_simp; ring
    simp only [toVI13, fromVI13, Prod.mk.injEq]
    rw [hhb]
    have et : 4 * t ^ 3 / (t ^ 3 - t - U ^ 2) / (4 * t ^ 2 / (t ^ 3 - t - U ^ 2)) = t := by
      field_simp
    rw [et]
    refine ⟨rfl, ?_, ?_⟩ <;> field_simp <;> ring
  · rintro ⟨p, b, h, u, v⟩ ⟨⟨e1, e2, e3⟩, hp, hhb⟩
    have hD : ((h + b) / p) ^ 3 - (h + b) / p - (2 * ((h + b) / p) * u / p) ^ 2 =
        4 * ((h + b) / p) ^ 2 / p := by
      have key : ((h + b) / p) ^ 3 - (h + b) / p - (2 * ((h + b) / p) * u / p) ^ 2 -
          4 * ((h + b) / p) ^ 2 / p =
          (h + b) / p ^ 3 * (h ^ 2 - b ^ 2 - p ^ 2) +
            2 * ((h + b) / p) ^ 2 / p ^ 2 * (p * b - 2 * p - 2 * u ^ 2) := by
        field_simp; ring
      have z1 : h ^ 2 - b ^ 2 - p ^ 2 = 0 := by linear_combination -e1
      have z2 : p * b - 2 * p - 2 * u ^ 2 = 0 := by linear_combination e2
      rw [z1, z2] at key
      linear_combination key
    simp only [fromVI13, toVI13, Prod.mk.injEq]
    rw [hD]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · field_simp
    · field_simp; linear_combination (-2) * e1
    · field_simp; linear_combination 2 * e1
    · field_simp; ring
    · field_simp; ring

theorem mem_bundle (s t U V : K) : (t, U, V) ∈ (secData s).bundle ↔
    2 * t * V ^ 2 - (t ^ 2 - 1) * U ^ 2 = -(t * (t ^ 2 - 1) * (t ^ 2 - 2 * t - 1)) := by
  simp only [SectionData.bundle, secData, Set.mem_ofPred_eq]
  constructor <;> intro h <;> linear_combination h

end VI13Param

open VI13Param VI14Param in
/-- Proposition 3.17(c), the parenthesis, and Computation 3.9 made explicit: VI.13 is rational over
every field of characteristic not 2 that contains `s` with `s² = -2` (so over `ℚ(√-2)`). The
parameters are the shape `t` and the slope `m` of a line through the section
`(U, V) = (st, s(t² - 1)/2)` of its conic bundle. -/
theorem VI13_ratParam {s : K} (h2 : (2 : K) ≠ 0) (hs : s ^ 2 = -2) :
    IsRatParam ((secData s).dom ∩ (secData s).toFun ⁻¹' VI13Param.domB) (VI13Param.sol (K := K))
      (VI13Param.codT ∩ fromVI13 ⁻¹' ((secData s).cod₀ ∩ (secData s).invFun ⁻¹' (secData s).dom))
      (toVI13 ∘ (secData s).toFun) ((secData s).invFun ∘ fromVI13) :=
  ((secData s).ratParam h2 (secData_section h2 hs)).trans
    (VI13Param.birat_bundle h2 (mem_bundle s))

open VI13Param VI14Param in
/-- Proposition 3.17(c), the parenthesis: VI.12 is rational over every field of characteristic
not 2 that contains `√-2`, by `VI13_ratParam` and `(p, b, h) ↦ (-p, -b, -h)`. -/
theorem VI12_ratParam {s : K} (h2 : (2 : K) ≠ 0) (hs : s ^ 2 = -2) :
    IsRatParam ((secData s).dom ∩ (secData s).toFun ⁻¹' VI13Param.domB) (sol12 (K := K))
      (neg3 ⁻¹' (VI13Param.codT ∩
        fromVI13 ⁻¹' ((secData s).cod₀ ∩ (secData s).invFun ⁻¹' (secData s).dom)))
      (neg3 ∘ (toVI13 ∘ (secData s).toFun)) (((secData s).invFun ∘ fromVI13) ∘ neg3) := by
  refine (VI13_ratParam h2 hs).comp_iso ?_ ?_ ?_
  · rintro ⟨p, b, h, u, v⟩; simp [neg3]
  · rintro ⟨p, b, h, u, v⟩; simp [neg3]
  · rintro ⟨p, b, h, u, v⟩
    simp only [VI13Param.sol, sol12, neg3, Set.mem_ofPred_eq, VI13, VI12]
    constructor <;> rintro ⟨e1, e2, e3⟩ <;>
      exact ⟨by linear_combination e1, by linear_combination e2, by linear_combination e3⟩

/-! ## IV.7 over `ℚ(i)` (Lemma 3.8) -/

/-- A rational parametrization times a line. -/
theorem IsRatParam.prod_line {P X L : Type*} {U : Set P} {T V : Set X} {φ : P → X}
    {ψ : X → P} (h : IsRatParam U T V φ ψ) :
    IsRatParam (U ×ˢ (Set.univ : Set L)) (T ×ˢ Set.univ) (V ×ˢ Set.univ) (Prod.map φ id)
      (Prod.map ψ id) := by
  refine ⟨fun p hp => ?_, fun x hx => ?_, fun p hp => ?_, fun x hx => ?_⟩
  · obtain ⟨h1, h2⟩ := h.mapsTo ⟨trivial, hp.2.1⟩
    exact ⟨⟨h1, trivial⟩, ⟨h2, trivial⟩⟩
  · obtain ⟨-, h2⟩ := h.mapsTo_inv ⟨hx.1.1, hx.2.1⟩
    exact ⟨trivial, ⟨h2, trivial⟩⟩
  · simp only [Prod.map, id, h.left_inv ⟨trivial, hp.2.1⟩]
  · simp only [Prod.map, id, h.right_inv ⟨hx.1.1, hx.2.1⟩]

namespace IV7Rat

/-- The surface `S : D² - 1 = r³(Y² + 1)`, as a conic bundle over the `r`-line, with the section
`(D, Y) = (1, i)`. -/
def secData (i : K) : SectionData K where
  c₁ _ := 1
  c₂ r := -r ^ 3
  c₃ r := -(1 + r ^ 3)
  U₀ _ := 1
  V₀ _ := i

theorem secData_section {i : K} (hi : i ^ 2 = -1) (r : K) :
    (secData i).c₁ r * (secData i).U₀ r ^ 2 + (secData i).c₂ r * (secData i).V₀ r ^ 2 +
      (secData i).c₃ r = 0 := by
  simp only [secData]; linear_combination (-r ^ 3) * hi

/-- From `S × 𝔸¹` to IV.7: `c = (Y² + 1)w²`, `m = (Y² + 1)w³`, `x = rc`, `y = Ym`, `d = Dm`. -/
def toIV7 : (K × K × K) × K → K × K × K × K × K
  | ((r, D, Y), w) =>
    (r * (Y ^ 2 + 1) * w ^ 2, Y * (Y ^ 2 + 1) * w ^ 3, (Y ^ 2 + 1) * w ^ 3, (Y ^ 2 + 1) * w ^ 2,
      D * (Y ^ 2 + 1) * w ^ 3)

/-- From IV.7 to `S × 𝔸¹`: `r = x/c`, `D = d/m`, `Y = y/m`, `w = m/c`. -/
def fromIV7 : K × K × K × K × K → (K × K × K) × K
  | (x, y, m, c, d) => ((x / c, d / m, y / m), m / c)

/-- The solutions of IV.7. -/
def sol : Set (K × K × K × K × K) := {(x, y, m, c, d) | IV7 x y m c d}

/-- The points of `S × 𝔸¹` with `Y² + 1 ≠ 0` and `w ≠ 0`. -/
def domS : Set ((K × K × K) × K) :=
  {((_r, _D, Y), w) : (K × K × K) × K | Y ^ 2 + 1 ≠ 0 ∧ w ≠ 0}

/-- The solutions with `m ≠ 0` and `c ≠ 0`. -/
def codT : Set (K × K × K × K × K) :=
  {(_x, _y, m, c, _d) : K × K × K × K × K | m ≠ 0 ∧ c ≠ 0}

/-- IV.7 is birational over every field to `S × 𝔸¹`, `S : D² - 1 = r³(Y² + 1)`. -/
theorem birat_S {T : Set (K × K × K)}
    (hT : ∀ r D Y, (r, D, Y) ∈ T ↔ D ^ 2 - 1 = r ^ 3 * (Y ^ 2 + 1)) :
    IsBirat (T ×ˢ Set.univ) domS sol codT toIV7 fromIV7 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨r, D, Y⟩, w⟩ ⟨⟨hS, -⟩, hY, hw⟩
    rw [hT] at hS
    refine ⟨⟨?_, by ring⟩, mul_ne_zero hY (pow_ne_zero 3 hw), mul_ne_zero hY (pow_ne_zero 2 hw)⟩
    linear_combination (-(Y ^ 2 + 1) ^ 2 * w ^ 6) * hS
  · rintro ⟨x, y, m, c, d⟩ ⟨⟨e1, e2⟩, hm, hc⟩
    have hY : (y / m) ^ 2 + 1 = c ^ 3 / m ^ 2 := by field_simp; linear_combination e2
    refine ⟨⟨(hT _ _ _).2 ?_, trivial⟩, ?_, div_ne_zero hm hc⟩
    · rw [hY]; field_simp; linear_combination -e1
    · rw [hY]; exact div_ne_zero (pow_ne_zero 3 hc) (pow_ne_zero 2 hm)
  · rintro ⟨⟨r, D, Y⟩, w⟩ ⟨-, hY, hw⟩
    simp only [toIV7, fromIV7, Prod.mk.injEq]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> field_simp
  · rintro ⟨x, y, m, c, d⟩ ⟨⟨e1, e2⟩, hm, hc⟩
    have hY : (y / m) ^ 2 + 1 = c ^ 3 / m ^ 2 := by field_simp; linear_combination e2
    simp only [fromIV7, toIV7, hY, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> field_simp

theorem mem_bundle (i r D Y : K) :
    (r, D, Y) ∈ (secData i).bundle ↔ D ^ 2 - 1 = r ^ 3 * (Y ^ 2 + 1) := by
  simp only [SectionData.bundle, secData, Set.mem_ofPred_eq]
  constructor <;> intro h <;> linear_combination h

end IV7Rat

open IV7Rat in
/-- Lemma 3.8 made explicit, and sharpened: IV.7 is rational over every field of characteristic
not 2 that contains `i` with `i² = -1` (so over `ℚ(i)`; over `ℚ` it is not even stably rational,
Proposition 3.18). The parameters are `(r, n, w)`: `r = x/c` and `w = m/c`, and `n` is the slope
of a line through the section `(D, Y) = (1, i)` of `S : D² - 1 = r³(Y² + 1)`, where `D = d/m`,
`Y = y/m`. -/
theorem IV7_ratParam {i : K} (h2 : (2 : K) ≠ 0) (hi : i ^ 2 = -1) :
    IsRatParam (((secData i).dom ×ˢ Set.univ) ∩ Prod.map (secData i).toFun id ⁻¹' domS)
      (IV7Rat.sol (K := K))
      (codT ∩ fromIV7 ⁻¹'
        (((secData i).cod₀ ∩ (secData i).invFun ⁻¹' (secData i).dom) ×ˢ Set.univ))
      (toIV7 ∘ Prod.map (secData i).toFun id) (Prod.map (secData i).invFun id ∘ fromIV7) :=
  (IsRatParam.prod_line (L := K) ((secData i).ratParam h2 (secData_section hi))).trans
    (birat_S (mem_bundle i))

/-! ## VI.3, VI.4 and VI.5 (Proposition 3.17(b)) -/

namespace VI3Param

/-- The scale `k = 2cm/(t³ - t - m²)` of the triangle of shape `t` on the line `u = c + mk`
through the point `(u, k) = (c, 0)` of the conic `u² - t(t² - 1)k² = c²`. -/
def k (c t m : K) : K := 2 * c * m / (t ^ 3 - t - m ^ 2)

/-- The parametrization `(t, m) ↦ (p, b, h, u)` of VI.3 with given number `c²`. -/
def toFun (c : K) : K × K → K × K × K × K
  | (t, m) => (2 * k c t m * t, k c t m * (t ^ 2 - 1), k c t m * (t ^ 2 + 1), c + m * k c t m)

/-- Its inverse: the shape `t = (h + b)/p` and the slope `m = 2(u - c)/(h - b)`. -/
def invFun (c : K) : K × K × K × K → K × K
  | (p, b, h, u) => ((h + b) / p, 2 * (u - c) / (h - b))

/-- The solutions of VI.3 with given number `a`. -/
def sol (a : K) : Set (K × K × K × K) := {(p, b, h, u) | VI3 a p b h u}

/-- The solutions of VI.5 with given number `a`. -/
def sol5 (a : K) : Set (K × K × K × K) := {(p, b, h, u) | VI5 a p b h u}

/-- The parameters where the construction makes sense. -/
def dom : Set (K × K) := {(t, m) : K × K | t ≠ 0 ∧ m ≠ 0 ∧ t ^ 3 - t - m ^ 2 ≠ 0}

/-- The solutions with `p ≠ 0`, `h ≠ b`, `u ≠ c`. -/
def cod₀ (c : K) : Set (K × K × K × K) :=
  {(p, b, h, u) : K × K × K × K | p ≠ 0 ∧ h - b ≠ 0 ∧ u - c ≠ 0}

/-- `(p, b, h, u) ↦ (p, -b, h, u)`, which takes VI.3 to VI.5. -/
def negb : K × K × K × K → K × K × K × K
  | (p, b, h, u) => (p, -b, h, u)

end VI3Param

open VI3Param in
/-- Proposition 3.17(b), "if": VI.3 with given number `a = c² ≠ 0` is rational over every field of
characteristic not 2. Fixing the shape `t` of the triangle `k(2t, t² - 1, t² + 1)` leaves the
conic `u² - t(t² - 1)k² = c²`, with the point `(c, 0)`; its lines `u = c + mk` give the
parameters `(t, m)`. VI.4 with `-a = c²` is the same system (`VI3 (-a)`). -/
theorem VI3_ratParam_sq {c : K} (h2 : (2 : K) ≠ 0) (hc : c ≠ 0) :
    IsRatParam dom (sol (c ^ 2)) (cod₀ c ∩ invFun c ⁻¹' dom) (toFun c) (invFun c) := by
  apply IsRatParam.of_inv
  · rintro ⟨t, m⟩ ⟨ht, hm, hD⟩
    have hk : k c t m * (t ^ 3 - t - m ^ 2) = 2 * c * m := div_mul_cancel₀ _ hD
    have hk0 : k c t m ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero h2 hc) hm) hD
    refine ⟨⟨by ring, by linear_combination (2 * k c t m) * hk⟩, ?_, ?_, ?_⟩
    · exact mul_ne_zero (mul_ne_zero h2 hk0) ht
    · have : k c t m * (t ^ 2 + 1) - k c t m * (t ^ 2 - 1) = 2 * k c t m := by ring
      rw [this]; exact mul_ne_zero h2 hk0
    · have : c + m * k c t m - c = m * k c t m := by ring
      rw [this]; exact mul_ne_zero hm hk0
  · rintro ⟨t, m⟩ ⟨ht, hm, hD⟩
    have hk0 : k c t m ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero h2 hc) hm) hD
    simp only [toFun, invFun, Prod.mk.injEq]
    refine ⟨by field_simp; ring, ?_⟩
    have hd : k c t m * (t ^ 2 + 1) - k c t m * (t ^ 2 - 1) = 2 * k c t m := by ring
    rw [hd, div_eq_iff (mul_ne_zero h2 hk0)]; ring
  · rintro ⟨p, b, h, u⟩ ⟨e1, e2⟩ ⟨hp, hhb, huc⟩ ⟨-, -, hD⟩
    simp only [invFun] at hD ⊢
    have hbh : b - h ≠ 0 := by intro e; apply hhb; linear_combination -e
    have hkey : (h - b) / 2 * (((h + b) / p) ^ 3 - (h + b) / p - (2 * (u - c) / (h - b)) ^ 2) =
        2 * c * (2 * (u - c) / (h - b)) := by
      have key : (h - b) / 2 * (((h + b) / p) ^ 3 - (h + b) / p - (2 * (u - c) / (h - b)) ^ 2) -
          2 * c * (2 * (u - c) / (h - b)) =
          (2 * p ^ 2 * b - b ^ 3 - b ^ 2 * h + b * h ^ 2 + h ^ 3) / (2 * (b - h) * p ^ 3) *
            (p ^ 2 + b ^ 2 - h ^ 2) + 1 / (h - b) * (p * b + 2 * c ^ 2 - 2 * u ^ 2) := by
        field_simp; ring
      have z1 : p ^ 2 + b ^ 2 - h ^ 2 = 0 := by linear_combination e1
      have z2 : p * b + 2 * c ^ 2 - 2 * u ^ 2 = 0 := by linear_combination e2
      rw [z1, z2] at key
      linear_combination key
    have hkk : k c ((h + b) / p) (2 * (u - c) / (h - b)) = (h - b) / 2 := by
      unfold k; rw [div_eq_iff hD]; exact hkey.symm
    simp only [toFun, hkk, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · field_simp; linear_combination -e1
    · field_simp; linear_combination (-(h + b)) * e1
    · field_simp; linear_combination (-(h + b)) * e1
    · field_simp; ring

open VI3Param in
/-- Proposition 3.17(b), "if": VI.5 with given number `a = c² ≠ 0` is rational over every field of
characteristic not 2, by `VI3_ratParam_sq` and `b ↦ -b`. -/
theorem VI5_ratParam_sq {c : K} (h2 : (2 : K) ≠ 0) (hc : c ≠ 0) :
    IsRatParam dom (sol5 (c ^ 2)) (negb ⁻¹' (cod₀ c ∩ invFun c ⁻¹' dom)) (negb ∘ toFun c)
      (invFun c ∘ negb) := by
  refine (VI3_ratParam_sq h2 hc).comp_iso ?_ ?_ ?_
  · rintro ⟨p, b, h, u⟩; simp [negb]
  · rintro ⟨p, b, h, u⟩; simp [negb]
  · rintro ⟨p, b, h, u⟩
    simp only [sol, sol5, negb, Set.mem_ofPred_eq, VI3, VI5]
    constructor <;> rintro ⟨e1, e2⟩ <;>
      exact ⟨by linear_combination e1, by linear_combination e2⟩


/-! ## IV.32 (Proposition 3.17(a)) -/

namespace IV32Param

/-- From the conic bundle over the second part `y = t` to IV.32: `x = (u² - a + t)/(t - 1)`,
`z = a - x - t`. -/
def toIV32 (a : K) : K × K × K → K × K × K × K × K
  | (t, u, v) => ((u ^ 2 - a + t) / (t - 1), t, a - t - (u ^ 2 - a + t) / (t - 1), u, v)

/-- From IV.32 to the conic bundle: `(x, y, z, u, v) ↦ (y, u, v)`. -/
def fromIV32 : K × K × K × K × K → K × K × K
  | (_x, y, _z, u, v) => (y, u, v)

/-- The solutions of IV.32 with given number `a`. -/
def sol (a : K) : Set (K × K × K × K × K) := {(x, y, z, u, v) | IV32 a x y z u v}

/-- The points of the bundle off the fibre `t = 1`. -/
def domB : Set (K × K × K) := {(t, _u, _v) : K × K × K | t - 1 ≠ 0}

/-- The solutions with second part `y ≠ 1`. -/
def codT : Set (K × K × K × K × K) := {(_x, y, _z, _u, _v) : K × K × K × K × K | y - 1 ≠ 0}

/-- IV.32 is birational to the conic bundle `(t + 1)u² - (t - 1)v² = 2t(a - t)` over the second
part `t` (`arithmetica-rationality.typ`, §5, with `u` and `v` exchanged). -/
theorem birat_bundle {a : K} {T : Set (K × K × K)}
    (hT : ∀ t u v, (t, u, v) ∈ T ↔ (t + 1) * u ^ 2 - (t - 1) * v ^ 2 = 2 * t * (a - t)) :
    IsBirat T domB (sol a) codT (toIV32 a) fromIV32 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨t, u, v⟩ ⟨hB, ht1⟩
    rw [hT] at hB
    have ht : t - 1 ≠ 0 := ht1
    refine ⟨⟨by ring, ?_, ?_⟩, ht1⟩
    · field_simp; ring
    · field_simp; linear_combination hB
  · rintro ⟨x, y, z, u, v⟩ ⟨⟨e1, e2, e3⟩, hy⟩
    refine ⟨(hT _ _ _).2 ?_, hy⟩
    have hz : z = a - x - y := by linear_combination e1
    subst hz
    linear_combination (y - 1) * e3 - (y + 1) * e2
  · rintro ⟨t, u, v⟩ ⟨-, ht1⟩
    rfl
  · rintro ⟨x, y, z, u, v⟩ ⟨⟨e1, e2, e3⟩, hy⟩
    have hz : z = a - x - y := by linear_combination e1
    have hx : (u ^ 2 - a + y) / (y - 1) = x := by
      rw [div_eq_iff hy]; subst hz; linear_combination -e2
    simp only [fromIV32, toIV32, hx, Prod.mk.injEq, true_and, and_true]
    linear_combination -e1

/-- Case `a - 1 = c²`: the bundle is the pencil through `(±i : ±√(a + 1) : 1)`,
`s(x² + z²) + (y² - (a + 1)z²) = 0` with `s = (t - a)/t`. -/
def pencil₁ (c : K) : PencilData K where
  c₁ t := t + 1
  c₂ t := -(t - 1)
  c₃ t := -(2 * t * (c ^ 2 + 1 - t))
  d₁ := -(c ^ 2 + 1)
  d₁' := 1
  d₂ := 0
  d₂' := 1
  d₃ := -(c ^ 2 + 1)
  d₃' := -(c ^ 2 + 1)
  m₁₁ t := t + 1
  m₁₂ t := -(t - 1)
  m₁₃ t := -2 * c * t
  m₂₁ t := -c * (t + 1)
  m₂₂ t := c * (t - 1)
  m₂₃ t := -2 * (t - (c ^ 2 + 1))
  m₃₁ t := t - 1
  m₃₂ t := -(t - 1)
  m₃₃ _ := 0
  n₁₁ t := 2 * (c ^ 2 + 1 - t)
  n₁₂ t := 2 * c * t
  n₁₃ t := 2 * (c ^ 2 + 1) * (t - 1)
  n₂₁ t := 2 * (c ^ 2 + 1 - t)
  n₂₂ t := 2 * c * t
  n₂₃ t := 2 * (c ^ 2 + 1) * (t + 1)
  n₃₁ _ := 2 * c
  n₃₂ _ := 2
  n₃₃ _ := 0
  e t := -4 * (c ^ 2 + 1) * (t - 1)
  lam t := 2 * (c ^ 2 + 1) * (t - 1)
  mu t := 8 * (c ^ 2 + 1) * (t - 1)

/-- Case `-(a + 1) = c²`: the pencil through `(±i : ±√(1 - a) : 1)`, `s = (t - a)/t`. -/
def pencil₂ (c : K) : PencilData K where
  c₁ t := t + 1
  c₂ t := -(t - 1)
  c₃ t := -(2 * t * (-c ^ 2 - 1 - t))
  d₁ := c ^ 2 + 1
  d₁' := 1
  d₂ := 0
  d₂' := 1
  d₃ := c ^ 2 + 1
  d₃' := -(c ^ 2 + 1)
  m₁₁ t := t + 1
  m₁₂ t := -(t - 1)
  m₁₃ t := -2 * c * t
  m₂₁ t := -c * (t + 1)
  m₂₂ t := c * (t - 1)
  m₂₃ t := -2 * (t + c ^ 2 + 1)
  m₃₁ t := -(t + 1)
  m₃₂ t := t + 1
  m₃₃ _ := 0
  n₁₁ t := 2 * (c ^ 2 + t + 1)
  n₁₂ t := -2 * c * t
  n₁₃ t := 2 * (c ^ 2 + 1) * (t - 1)
  n₂₁ t := 2 * (c ^ 2 + t + 1)
  n₂₂ t := -2 * c * t
  n₂₃ t := 2 * (c ^ 2 + 1) * (t + 1)
  n₃₁ _ := -2 * c
  n₃₂ _ := -2
  n₃₃ _ := 0
  e t := 4 * (c ^ 2 + 1) * (t + 1)
  lam t := 2 * (c ^ 2 + 1) * (t + 1)
  mu t := 8 * (c ^ 2 + 1) * (t + 1)

/-- Case `a² - 1 = c²`, written with `r = a + c`, so `2ra = r² + 1`: the bundle (times `r`) is the
pencil through `(±i : ±√(2r) : 1)`, `s(x² + z²) + (y² - 2rz²) = 0` with `s = r(t - 1)/t`. -/
def pencil₃ (r : K) : PencilData K where
  c₁ t := r * (t + 1)
  c₂ t := -(r * (t - 1))
  c₃ t := -(t * (r ^ 2 + 1 - 2 * r * t))
  d₁ := -r
  d₁' := r
  d₂ := 0
  d₂' := 1
  d₃ := -r
  d₃' := -r
  m₁₁ t := r * (t + 1)
  m₁₂ t := -(r * t - 1)
  m₁₃ _ := 0
  m₂₁ _ := 0
  m₂₂ _ := 0
  m₂₃ t := r ^ 2 + 1 - 2 * r * t
  m₃₁ t := r * t - 1
  m₃₂ t := -(r * (t - 1))
  m₃₃ _ := 0
  n₁₁ t := r * t - r
  n₁₂ _ := 0
  n₁₃ t := -(r * t) + 1
  n₂₁ t := r * t - 1
  n₂₂ _ := 0
  n₂₃ t := -(r * t) - r
  n₃₁ _ := 0
  n₃₂ _ := -1
  n₃₃ _ := 0
  e t := 2 * r * t - r ^ 2 - 1
  lam t := 2 * r * t - r ^ 2 - 1
  mu t := 2 * r * t - r ^ 2 - 1

theorem pencil₁_valid (c : K) : (pencil₁ c).Valid := by
  refine ⟨fun t U V W => ?_, fun t X Y Z => ?_, fun t U V W => ?_, fun t X Y Z => ?_⟩ <;>
    simp only [pencil₁, PencilData.M₁, PencilData.M₂, PencilData.M₃, PencilData.N₁,
      PencilData.N₂, PencilData.N₃, PencilData.qC, PencilData.qD]
  · exact ⟨by ring, by ring, by ring⟩
  · exact ⟨by ring, by ring, by ring⟩
  · ring
  · ring

theorem pencil₂_valid (c : K) : (pencil₂ c).Valid := by
  refine ⟨fun t U V W => ?_, fun t X Y Z => ?_, fun t U V W => ?_, fun t X Y Z => ?_⟩ <;>
    simp only [pencil₂, PencilData.M₁, PencilData.M₂, PencilData.M₃, PencilData.N₁,
      PencilData.N₂, PencilData.N₃, PencilData.qC, PencilData.qD]
  · exact ⟨by ring, by ring, by ring⟩
  · exact ⟨by ring, by ring, by ring⟩
  · ring
  · ring

theorem pencil₃_valid (r : K) : (pencil₃ r).Valid := by
  refine ⟨fun t U V W => ?_, fun t X Y Z => ?_, fun t U V W => ?_, fun t X Y Z => ?_⟩ <;>
    simp only [pencil₃, PencilData.M₁, PencilData.M₂, PencilData.M₃, PencilData.N₁,
      PencilData.N₂, PencilData.N₃, PencilData.qC, PencilData.qD]
  · exact ⟨by ring, by ring, by ring⟩
  · exact ⟨by ring, by ring, by ring⟩
  · ring
  · ring

theorem mem_bundle₁ (c t u v : K) : (t, u, v) ∈ (pencil₁ c).bundle ↔
    (t + 1) * u ^ 2 - (t - 1) * v ^ 2 = 2 * t * (c ^ 2 + 1 - t) := by
  simp only [PencilData.bundle, PencilData.qC, pencil₁, Set.mem_ofPred_eq]
  constructor <;> intro h <;> linear_combination h

theorem mem_bundle₂ (c t u v : K) : (t, u, v) ∈ (pencil₂ c).bundle ↔
    (t + 1) * u ^ 2 - (t - 1) * v ^ 2 = 2 * t * (-c ^ 2 - 1 - t) := by
  simp only [PencilData.bundle, PencilData.qC, pencil₂, Set.mem_ofPred_eq]
  constructor <;> intro h <;> linear_combination h

theorem mem_bundle₃ {a r : K} (hr0 : r ≠ 0) (hr : 2 * r * a = r ^ 2 + 1) (t u v : K) :
    (t, u, v) ∈ (pencil₃ r).bundle ↔ (t + 1) * u ^ 2 - (t - 1) * v ^ 2 = 2 * t * (a - t) := by
  simp only [PencilData.bundle, PencilData.qC, pencil₃, Set.mem_ofPred_eq]
  constructor <;> intro h
  · apply mul_left_cancel₀ hr0; linear_combination h - t * hr
  · linear_combination r * h + t * hr

end IV32Param

open IV32Param in
/-- Proposition 3.17(a), "if", first case: IV.32 with given number `a = c² + 1` is rational over
every field. -/
theorem IV32_ratParam₁ (c : K) :
    IsRatParam ((pencil₁ c).domP ∩ (pencil₁ c).fromPlane ⁻¹' domB) (sol (c ^ 2 + 1))
      (codT ∩ fromIV32 ⁻¹' ((pencil₁ c).codB ∩ (pencil₁ c).toPlane ⁻¹' (pencil₁ c).domP))
      (toIV32 (c ^ 2 + 1) ∘ (pencil₁ c).fromPlane) ((pencil₁ c).toPlane ∘ fromIV32) :=
  ((pencil₁ c).ratParam (pencil₁_valid c)).trans (birat_bundle (mem_bundle₁ c))

open IV32Param in
/-- Proposition 3.17(a), "if", second case: IV.32 with given number `a = -c² - 1` is rational over
every field. -/
theorem IV32_ratParam₂ (c : K) :
    IsRatParam ((pencil₂ c).domP ∩ (pencil₂ c).fromPlane ⁻¹' domB) (sol (-c ^ 2 - 1))
      (codT ∩ fromIV32 ⁻¹' ((pencil₂ c).codB ∩ (pencil₂ c).toPlane ⁻¹' (pencil₂ c).domP))
      (toIV32 (-c ^ 2 - 1) ∘ (pencil₂ c).fromPlane) ((pencil₂ c).toPlane ∘ fromIV32) :=
  ((pencil₂ c).ratParam (pencil₂_valid c)).trans (birat_bundle (mem_bundle₂ c))

open IV32Param in
/-- Proposition 3.17(a), "if", third case: IV.32 with given number `a` such that `a² - 1 = c²` is
rational over every field. With `r = a + c` (so `r(a - c) = 1` and `2ra = r² + 1`). -/
theorem IV32_ratParam₃ {a r : K} (hr0 : r ≠ 0) (hr : 2 * r * a = r ^ 2 + 1) :
    IsRatParam ((pencil₃ r).domP ∩ (pencil₃ r).fromPlane ⁻¹' domB) (sol a)
      (codT ∩ fromIV32 ⁻¹' ((pencil₃ r).codB ∩ (pencil₃ r).toPlane ⁻¹' (pencil₃ r).domP))
      (toIV32 a ∘ (pencil₃ r).fromPlane) ((pencil₃ r).toPlane ∘ fromIV32) :=
  ((pencil₃ r).ratParam (pencil₃_valid r)).trans (birat_bundle (mem_bundle₃ hr0 hr))

/-- The third case applies whenever `a² - 1 = c²`: then `r = a + c` is nonzero and
`2ra = r² + 1`. -/
theorem IV32_sq_param {a c : K} (h : a ^ 2 - 1 = c ^ 2) :
    a + c ≠ 0 ∧ 2 * (a + c) * a = (a + c) ^ 2 + 1 := by
  refine ⟨fun h0 => ?_, by linear_combination h⟩
  have : (a + c) * (a - c) = 1 := by linear_combination h
  rw [h0, zero_mul] at this
  exact zero_ne_one this

end Arithmetica
