import Arithmetica.Fano
import Arithmetica.Conic

/-!
# Rational threefolds and a fourfold (Lemma 3.2 (a), (b), (d), (e))

Explicit rational parametrizations, with their inverses:

All of them are over every field of characteristic not 2 (III.1 and III.2–III.4 over every
field).

* (a) II.34 by `(α, β, γ) = (u - x, v - y, w - z)`, and II.35 by the twist of Lemma 3.1
  (`II34_ratParam`, `II35_ratParam`); III.1 by the circle `X² + U² = s` through `(x, u)` and the
  slopes `λ, μ, ν` (`III1_ratParam`);
* (b) III.2, III.3, III.4: a quadric `u² + v² + w² = 3δs² + εs` with the point `0`, projected
  from it (`quadric_ratParam` and its three instances);
* (d) IV.6 and IV.38 (`IV6_ratParam`, `IV38_ratParam`);
* (e) III.19, a fourfold, by the conic `U² + V² = 2` (`III19_ratParam`).

Part (c), III.10, III.11, III.15, III.16 and IV.19, is in `Arithmetica.ConicBundle`.
-/

namespace Arithmetica

variable {K : Type*} [Field K]

/-! ## II.34 and II.35 -/

namespace II34Param

/-- The polynomial `2αβγ - (βγ + γα + αβ)`; the linear system for `(x, y, z)` has determinant
`-4` times it. -/
def F (α β γ : K) : K := 2 * α * β * γ - (β * γ + γ * α + α * β)

/-- The numerator of `x` (those of `y` and `z` are obtained by permuting cyclically). -/
def num (α β γ : K) : K := -((α + β + γ) * β * γ + α * F α β γ)

/-- `F` is invariant under cyclic permutation. -/
theorem F_cycle (α β γ : K) : F β γ α = F α β γ := by unfold F; ring

/-- The parametrization `(α, β, γ) ↦ (x, y, z, x + α, y + β, z + γ)` of II.34. -/
def toFun : K × K × K → K × K × K × K × K × K
  | (α, β, γ) =>
    (num α β γ / (2 * F α β γ), num β γ α / (2 * F α β γ), num γ α β / (2 * F α β γ),
      num α β γ / (2 * F α β γ) + α, num β γ α / (2 * F α β γ) + β,
      num γ α β / (2 * F α β γ) + γ)

/-- The inverse `(x, y, z, u, v, w) ↦ (u - x, v - y, w - z)`. -/
def invFun : K × K × K × K × K × K → K × K × K
  | (x, y, z, u, v, w) => (u - x, v - y, w - z)

/-- The solutions of II.34. -/
def sol : Set (K × K × K × K × K × K) := {(x, y, z, u, v, w) | II34 x y z u v w}

/-- The parameters where `F` does not vanish. -/
def dom : Set (K × K × K) := {(α, β, γ) | F α β γ ≠ 0}

/-- The solutions where `F (u - x) (v - y) (w - z)` does not vanish. -/
def cod : Set (K × K × K × K × K × K) := {(x, y, z, u, v, w) | F (u - x) (v - y) (w - z) ≠ 0}

end II34Param

open II34Param in
/-- Lemma 3.2(a): II.34 is rational over every field of characteristic not 2. -/
theorem II34_ratParam (h2 : (2 : K) ≠ 0) : IsRatParam (dom (K := K)) sol cod toFun invFun := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the three equations, each `s = 2αx + α²`
    rintro ⟨α, β, γ⟩ ⟨-, hF⟩
    change F α β γ ≠ 0 at hF
    have h2F : 2 * F α β γ ≠ 0 := mul_ne_zero h2 hF
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [num, F] at h2F ⊢; linear_combination α ^ 2 * mul_inv_cancel₀ h2F
    · simp only [num, F] at h2F ⊢; linear_combination β ^ 2 * mul_inv_cancel₀ h2F
    · simp only [num, F] at h2F ⊢; linear_combination γ ^ 2 * mul_inv_cancel₀ h2F
    · change F (_ + α - _) (_ + β - _) (_ + γ - _) ≠ 0
      simpa only [add_sub_cancel_left] using hF
  · rintro ⟨x, y, z, u, v, w⟩ ⟨-, hF⟩
    exact ⟨trivial, hF⟩
  · rintro ⟨α, β, γ⟩ -
    simp only [toFun, invFun, add_sub_cancel_left]
  · -- solve the linear system `s = 2αx + α²` etc. by Cramer's rule
    rintro ⟨x, y, z, u, v, w⟩ ⟨⟨h1, h2', h3⟩, hF⟩
    change F (u - x) (v - y) (w - z) ≠ 0 at hF
    have h2F : 2 * F (u - x) (v - y) (w - z) ≠ 0 := mul_ne_zero h2 hF
    have ex : num (u - x) (v - y) (w - z) / (2 * F (u - x) (v - y) (w - z)) = x := by
      rw [div_eq_iff h2F]; simp only [num, F]
      linear_combination (-((v - y) + (w - z) - 2 * (v - y) * (w - z))) * h1 +
        (w - z) * h2' + (v - y) * h3
    have ey : num (v - y) (w - z) (u - x) / (2 * F (u - x) (v - y) (w - z)) = y := by
      rw [div_eq_iff h2F]; simp only [num, F]
      linear_combination (w - z) * h1 +
        (-((u - x) + (w - z) - 2 * (u - x) * (w - z))) * h2' + (u - x) * h3
    have ez : num (w - z) (u - x) (v - y) / (2 * F (u - x) (v - y) (w - z)) = z := by
      rw [div_eq_iff h2F]; simp only [num, F]
      linear_combination (v - y) * h1 + (u - x) * h2' +
        (-((u - x) + (v - y) - 2 * (u - x) * (v - y))) * h3
    simp only [invFun, toFun, ex, ey, ez, add_sub_cancel]

/-- The solutions of II.35. -/
def II35sol : Set (K × K × K × K × K × K) := {(x, y, z, u, v, w) | II35 x y z u v w}

open II34Param in
/-- Lemma 3.2(a): II.35 is rational over every field of characteristic not 2, by the
parametrization of II.34 followed by the sign change of Lemma 3.1. -/
theorem II35_ratParam (h2 : (2 : K) ≠ 0) :
    IsRatParam (dom (K := K)) II35sol (negXYZ ⁻¹' cod) (negXYZ ∘ toFun) (invFun ∘ negXYZ) := by
  refine (II34_ratParam h2).comp_iso ?_ ?_ ?_
  · rintro ⟨x, y, z, u, v, w⟩; simp [negXYZ]
  · rintro ⟨x, y, z, u, v, w⟩; simp [negXYZ]
  · rintro ⟨x, y, z, u, v, w⟩; exact II34_iff_II35 x y z u v w

/-! ## III.1 -/

namespace III1Param

/-- `x f(m)` is the first coordinate of the second point where the line of slope `m` through
`(x, λx)` meets the circle `X² + U² = (1 + λ²)x²`. -/
def f (l m : K) : K := (m ^ 2 - 2 * l * m - 1) / (1 + m ^ 2)

/-- `x g(m)` is the second coordinate of that point. -/
def g (l m : K) : K := (l - 2 * m - l * m ^ 2) / (1 + m ^ 2)

/-- The point `(f, g)` lies on the circle `X² + U² = 1 + λ²`. -/
theorem f_sq_add_g_sq {l m : K} (hm : 1 + m ^ 2 ≠ 0) : f l m ^ 2 + g l m ^ 2 = 1 + l ^ 2 := by
  unfold f g
  rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero 2 hm)]
  ring

/-- The point `(f, g)` lies on the line of slope `m` through `(1, λ)`. -/
theorem g_eq {l m : K} (hm : 1 + m ^ 2 ≠ 0) : g l m = l + m * (f l m - 1) := by
  unfold f g
  field_simp
  ring

/-- The first coordinate `x = (1 + f(μ) + f(ν))/(1 + λ²)`. -/
def xx (l μ ν : K) : K := (1 + f l μ + f l ν) / (1 + l ^ 2)

/-- The parametrization `(λ, μ, ν) ↦ (x, x f(μ), x f(ν), λx, x g(μ), x g(ν))` of III.1. -/
def toFun : K × K × K → K × K × K × K × K × K
  | (l, μ, ν) =>
    (xx l μ ν, xx l μ ν * f l μ, xx l μ ν * f l ν, l * xx l μ ν, xx l μ ν * g l μ,
      xx l μ ν * g l ν)

/-- The inverse `(x, y, z, u, v, w) ↦ (u/x, (v - u)/(y - x), (w - u)/(z - x))`: the slope of
`(x, u)` and the slopes of the lines from it to `(y, v)` and `(z, w)`. -/
def invFun : K × K × K × K × K × K → K × K × K
  | (x, y, z, u, v, w) => (u / x, (v - u) / (y - x), (w - u) / (z - x))

/-- The solutions of III.1. -/
def sol : Set (K × K × K × K × K × K) := {(x, y, z, u, v, w) | III1 x y z u v w}

/-- The parameters where the parametrization is defined and gives `x ≠ 0`, `y ≠ x`, `z ≠ x`. -/
def dom : Set (K × K × K) :=
  {(l, μ, ν) | 1 + l ^ 2 ≠ 0 ∧ 1 + μ ^ 2 ≠ 0 ∧ 1 + ν ^ 2 ≠ 0 ∧ 1 + f l μ + f l ν ≠ 0 ∧
    f l μ ≠ 1 ∧ f l ν ≠ 1}

/-- The solutions with `x ≠ 0`, `y ≠ x`, `z ≠ x`. -/
def cod₀ : Set (K × K × K × K × K × K) :=
  {(x, y, z, _u, _v, _w) : K × K × K × K × K × K | x ≠ 0 ∧ y ≠ x ∧ z ≠ x}

/-- Recovering `f` from a solution: if `(x, u)` and `(y, v)` lie on one circle `X² + U² = s`,
then `f(u/x, (v - u)/(y - x)) = y/x`. -/
theorem f_inv {x y u v : K} (hx : x ≠ 0) (hd : y - x ≠ 0) (hc : x ^ 2 + u ^ 2 = y ^ 2 + v ^ 2)
    (hm : 1 + ((v - u) / (y - x)) ^ 2 ≠ 0) : f (u / x) ((v - u) / (y - x)) = y / x := by
  unfold f
  rw [div_eq_div_iff hm hx]
  field_simp
  linear_combination (y - x) * hc

end III1Param

open III1Param in
/-- Lemma 3.2(a): III.1 is rational over every field. -/
theorem III1_ratParam :
    IsRatParam (dom (K := K)) sol (cod₀ ∩ invFun ⁻¹' dom) toFun invFun := by
  apply IsRatParam.of_inv
  · -- the parametrization lands on III.1, with `x ≠ 0`, `y ≠ x`, `z ≠ x`
    rintro ⟨l, μ, ν⟩ ⟨hl, hμ, hν, hs, hfμ, hfν⟩
    have hx : xx l μ ν * (1 + l ^ 2) = 1 + f l μ + f l ν := div_mul_cancel₀ _ hl
    have hx0 : xx l μ ν ≠ 0 := div_ne_zero hs hl
    -- the sum of the three numbers is `(1 + λ²) x²`
    have hsum : xx l μ ν + xx l μ ν * f l μ + xx l μ ν * f l ν =
        (1 + l ^ 2) * xx l μ ν ^ 2 := by linear_combination (-(xx l μ ν)) * hx
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · linear_combination hsum
    · linear_combination hsum - xx l μ ν ^ 2 * f_sq_add_g_sq (l := l) hμ
    · linear_combination hsum - xx l μ ν ^ 2 * f_sq_add_g_sq (l := l) hν
    · exact hx0
    · intro h; apply hfμ; simpa [hx0] using (mul_eq_left₀ hx0).1 h
    · intro h; apply hfν; simpa [hx0] using (mul_eq_left₀ hx0).1 h
  · -- `invFun ∘ toFun = id`: the slopes are recovered
    rintro ⟨l, μ, ν⟩ ⟨hl, hμ, hν, hs, hfμ, hfν⟩
    have hx0 : xx l μ ν ≠ 0 := div_ne_zero hs hl
    have h1μ : f l μ - 1 ≠ 0 := sub_ne_zero.2 hfμ
    have h1ν : f l ν - 1 ≠ 0 := sub_ne_zero.2 hfν
    simp only [toFun, invFun, Prod.mk.injEq]
    refine ⟨by field_simp, ?_, ?_⟩
    · rw [g_eq hμ, div_eq_iff (by rw [← mul_sub_one]; exact mul_ne_zero hx0 h1μ)]; ring
    · rw [g_eq hν, div_eq_iff (by rw [← mul_sub_one]; exact mul_ne_zero hx0 h1ν)]; ring
  · -- `toFun ∘ invFun = id` on the solutions
    rintro ⟨x, y, z, u, v, w⟩ ⟨h1, h2', h3⟩ ⟨hx, hyx, hzx⟩ ⟨hl, hμ, hν, -, -, -⟩
    have hd1 : y - x ≠ 0 := sub_ne_zero.2 hyx
    have hd2 : z - x ≠ 0 := sub_ne_zero.2 hzx
    have fy : f (u / x) ((v - u) / (y - x)) = y / x :=
      f_inv hx hd1 (by linear_combination h2' - h1) hμ
    have fz : f (u / x) ((w - u) / (z - x)) = z / x :=
      f_inv hx hd2 (by linear_combination h3 - h1) hν
    -- the first coordinate is recovered
    have ex : xx (u / x) ((v - u) / (y - x)) ((w - u) / (z - x)) = x := by
      unfold xx
      rw [fy, fz, div_eq_iff hl]
      field_simp
      linear_combination h1
    simp only [invFun, toFun, Prod.mk.injEq, ex]
    refine ⟨trivial, ?_, ?_, ?_, ?_, ?_⟩
    · rw [fy]; field_simp
    · rw [fz]; field_simp
    · field_simp
    · rw [g_eq hμ, fy]; field_simp; ring
    · rw [g_eq hν, fz]; field_simp; ring

/-! ## III.2, III.3, III.4 -/

namespace QuadricParam

/-- The system `δ s² + ε x = u²`, `δ s² + ε y = v²`, `δ s² + ε z = w²` with `s = x + y + z`:
III.2 is `δ = ε = 1`, III.3 is `δ = 1, ε = -1`, III.4 is `δ = -1, ε = 1`. -/
def Sys (δ ε x y z u v w : K) : Prop :=
  δ * (x + y + z) ^ 2 + ε * x = u ^ 2 ∧ δ * (x + y + z) ^ 2 + ε * y = v ^ 2 ∧
    δ * (x + y + z) ^ 2 + ε * z = w ^ 2

/-- The point `t(α, β, γ, 1)` of the quadric `u² + v² + w² = 3δs² + εs` on the line through `0`
in the direction `(α, β, γ, 1)`. -/
def t (δ ε α β γ : K) : K := ε / (α ^ 2 + β ^ 2 + γ ^ 2 - 3 * δ)

/-- The parametrization: `(u, v, w, s) = t(α, β, γ, 1)`, and then `x = (u² - δs²)/ε` etc. -/
def toFun (δ ε : K) : K × K × K → K × K × K × K × K × K
  | (α, β, γ) =>
    (((t δ ε α β γ * α) ^ 2 - δ * t δ ε α β γ ^ 2) / ε,
      ((t δ ε α β γ * β) ^ 2 - δ * t δ ε α β γ ^ 2) / ε,
      ((t δ ε α β γ * γ) ^ 2 - δ * t δ ε α β γ ^ 2) / ε,
      t δ ε α β γ * α, t δ ε α β γ * β, t δ ε α β γ * γ)

/-- The inverse: `(α, β, γ) = (u/s, v/s, w/s)`. -/
def invFun : K × K × K × K × K × K → K × K × K
  | (x, y, z, u, v, w) => (u / (x + y + z), v / (x + y + z), w / (x + y + z))

/-- The solutions of the system. -/
def sol (δ ε : K) : Set (K × K × K × K × K × K) := {(x, y, z, u, v, w) | Sys δ ε x y z u v w}

/-- The directions not on the asymptotic cone. -/
def dom (δ : K) : Set (K × K × K) := {(α, β, γ) | α ^ 2 + β ^ 2 + γ ^ 2 - 3 * δ ≠ 0}

/-- The solutions with `s ≠ 0`. -/
def cod : Set (K × K × K × K × K × K) :=
  {(x, y, z, _u, _v, _w) : K × K × K × K × K × K | x + y + z ≠ 0}

end QuadricParam

open QuadricParam in
/-- Lemma 3.2(b): the system `δ s² + ε x = u²` (etc.) is rational, for `ε ≠ 0`: it is the quadric
`u² + v² + w² = 3δs² + εs` with its point `0`. -/
theorem quadric_ratParam {δ ε : K} (hε : ε ≠ 0) :
    IsRatParam (dom δ) (sol δ ε) (cod ∩ invFun ⁻¹' dom δ) (toFun δ ε) invFun := by
  apply IsRatParam.of_inv
  · rintro ⟨α, β, γ⟩ hd
    change α ^ 2 + β ^ 2 + γ ^ 2 - 3 * δ ≠ 0 at hd
    have ht : t δ ε α β γ * (α ^ 2 + β ^ 2 + γ ^ 2 - 3 * δ) = ε := div_mul_cancel₀ _ hd
    have ht0 : t δ ε α β γ ≠ 0 := div_ne_zero hε hd
    -- the sum of the three numbers is `t`
    have hs : ((t δ ε α β γ * α) ^ 2 - δ * t δ ε α β γ ^ 2) / ε +
        ((t δ ε α β γ * β) ^ 2 - δ * t δ ε α β γ ^ 2) / ε +
        ((t δ ε α β γ * γ) ^ 2 - δ * t δ ε α β γ ^ 2) / ε = t δ ε α β γ := by
      field_simp
      linear_combination ht
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [hs]; field_simp; ring
    · rw [hs]; field_simp; ring
    · rw [hs]; field_simp; ring
    · change _ + _ + _ ≠ 0; rw [hs]; exact ht0
  · rintro ⟨α, β, γ⟩ hd
    change α ^ 2 + β ^ 2 + γ ^ 2 - 3 * δ ≠ 0 at hd
    have ht : t δ ε α β γ * (α ^ 2 + β ^ 2 + γ ^ 2 - 3 * δ) = ε := div_mul_cancel₀ _ hd
    have ht0 : t δ ε α β γ ≠ 0 := div_ne_zero hε hd
    have hs : ((t δ ε α β γ * α) ^ 2 - δ * t δ ε α β γ ^ 2) / ε +
        ((t δ ε α β γ * β) ^ 2 - δ * t δ ε α β γ ^ 2) / ε +
        ((t δ ε α β γ * γ) ^ 2 - δ * t δ ε α β γ ^ 2) / ε = t δ ε α β γ := by
      field_simp
      linear_combination ht
    simp only [toFun, invFun, hs, Prod.mk.injEq]
    exact ⟨by field_simp, by field_simp, by field_simp⟩
  · rintro ⟨x, y, z, u, v, w⟩ ⟨h1, h2, h3⟩ hs hd
    change x + y + z ≠ 0 at hs
    change (u / (x + y + z)) ^ 2 + (v / (x + y + z)) ^ 2 + (w / (x + y + z)) ^ 2 - 3 * δ ≠ 0 at hd
    -- the parameter `t` of the solution is its sum `s`
    have hsum3 : u ^ 2 + v ^ 2 + w ^ 2 = 3 * δ * (x + y + z) ^ 2 + ε * (x + y + z) := by
      linear_combination -(h1 + h2 + h3)
    have hden : (u / (x + y + z)) ^ 2 + (v / (x + y + z)) ^ 2 + (w / (x + y + z)) ^ 2 - 3 * δ =
        ε / (x + y + z) := by
      field_simp
      linear_combination hsum3
    have ht : t δ ε (u / (x + y + z)) (v / (x + y + z)) (w / (x + y + z)) = x + y + z := by
      unfold t
      rw [hden]
      field_simp
    simp only [invFun, toFun, ht, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · field_simp; linear_combination (-1) * h1
    · field_simp; linear_combination (-1) * h2
    · field_simp; linear_combination (-1) * h3
    · field_simp
    · field_simp
    · field_simp

/-- Lemma 3.2(b): III.2 is rational over every field. -/
theorem III2_ratParam :
    IsRatParam (QuadricParam.dom (1 : K)) {(x, y, z, u, v, w) | III2 x y z u v w}
      (QuadricParam.cod ∩ QuadricParam.invFun ⁻¹' QuadricParam.dom 1)
      (QuadricParam.toFun 1 1) QuadricParam.invFun := by
  convert quadric_ratParam (δ := (1 : K)) one_ne_zero using 1
  ext ⟨x, y, z, u, v, w⟩
  simp [III2, QuadricParam.sol, QuadricParam.Sys]

/-- Lemma 3.2(b): III.3 is rational over every field. -/
theorem III3_ratParam :
    IsRatParam (QuadricParam.dom (1 : K)) {(x, y, z, u, v, w) | III3 x y z u v w}
      (QuadricParam.cod ∩ QuadricParam.invFun ⁻¹' QuadricParam.dom 1)
      (QuadricParam.toFun 1 (-1)) QuadricParam.invFun := by
  convert quadric_ratParam (δ := (1 : K)) (neg_ne_zero.2 one_ne_zero) using 1
  ext ⟨x, y, z, u, v, w⟩
  simp [III3, QuadricParam.sol, QuadricParam.Sys, sub_eq_add_neg]

/-- Lemma 3.2(b): III.4 is rational over every field. -/
theorem III4_ratParam :
    IsRatParam (QuadricParam.dom (-1 : K)) {(x, y, z, u, v, w) | III4 x y z u v w}
      (QuadricParam.cod ∩ QuadricParam.invFun ⁻¹' QuadricParam.dom (-1))
      (QuadricParam.toFun (-1) 1) QuadricParam.invFun := by
  convert quadric_ratParam (δ := (-1 : K)) one_ne_zero using 1
  ext ⟨x, y, z, u, v, w⟩
  simp only [III4, QuadricParam.sol, QuadricParam.Sys, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;>
    exact ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3⟩

/-! ## IV.6 and IV.38 -/

namespace IV6Param

/-- The parametrization of IV.6 by `(λ, ν, ρ)`: `x = (λ³ - 1)ν²`, `m = (λ³ - 1)²ν³`, `c = λx`
(the surface `m² = c³ - x³`), and `d ∓ y = ρ, m²/ρ` (the conic `d² - y² = m²`). The order of
the unknowns is that of `IV6 x y m c d`. -/
def toFun : K × K × K → K × K × K × K × K
  | (l, ν, ρ) =>
    ((l ^ 3 - 1) * ν ^ 2, (((l ^ 3 - 1) ^ 2 * ν ^ 3) ^ 2 / ρ - ρ) / 2, (l ^ 3 - 1) ^ 2 * ν ^ 3,
      l * ((l ^ 3 - 1) * ν ^ 2), (((l ^ 3 - 1) ^ 2 * ν ^ 3) ^ 2 / ρ + ρ) / 2)

/-- The inverse `(x, y, m, c, d) ↦ (c/x, x²/m, d - y)`. -/
def invFun : K × K × K × K × K → K × K × K
  | (x, y, m, c, d) => (c / x, x ^ 2 / m, d - y)

/-- The solutions of IV.6. -/
def sol : Set (K × K × K × K × K) := {(x, y, m, c, d) | IV6 x y m c d}

/-- The parameters with `λ³ ≠ 1`, `ν ≠ 0`, `ρ ≠ 0`. -/
def dom : Set (K × K × K) := {(l, ν, ρ) | l ^ 3 - 1 ≠ 0 ∧ ν ≠ 0 ∧ ρ ≠ 0}

/-- The solutions with `x ≠ 0`, `m ≠ 0`, `d ≠ y`. -/
def cod : Set (K × K × K × K × K) :=
  {(x, y, m, _c, d) : K × K × K × K × K | x ≠ 0 ∧ m ≠ 0 ∧ d - y ≠ 0}

end IV6Param

open IV6Param in
/-- Lemma 3.2(d): IV.6 is rational over every field of characteristic not 2. -/
theorem IV6_ratParam (h2 : (2 : K) ≠ 0) :
    IsRatParam (dom (K := K)) sol (cod ∩ invFun ⁻¹' dom) toFun invFun := by
  apply IsRatParam.of_inv
  · rintro ⟨l, ν, ρ⟩ ⟨hl, hν, hρ⟩
    refine ⟨⟨by ring, ?_⟩, ?_, ?_, ?_⟩
    · field_simp; ring
    · exact mul_ne_zero hl (pow_ne_zero 2 hν)
    · exact mul_ne_zero (pow_ne_zero 2 hl) (pow_ne_zero 3 hν)
    · rw [← sub_div, div_ne_zero_iff]
      refine ⟨?_, h2⟩
      ring_nf; exact mul_ne_zero hρ (by norm_num [h2])
  · rintro ⟨l, ν, ρ⟩ ⟨hl, hν, hρ⟩
    simp only [toFun, invFun, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · field_simp
    · field_simp
    · field_simp; ring
  · rintro ⟨x, y, m, c, d⟩ ⟨h1, h2'⟩ ⟨hx, hm, hdy⟩ -
    -- `λ³ - 1 = m²/x³` and `ν = x²/m`
    have hl : (c / x) ^ 3 - 1 = m ^ 2 / x ^ 3 := by
      field_simp; linear_combination -h1
    simp only [invFun, toFun, hl, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · field_simp
    · field_simp; linear_combination h2'
    · field_simp
    · field_simp
    · field_simp; linear_combination h2'

namespace IV38Param

/-- `N = n(n + 1) + 2k³`, twice `n(n + 1)/2 + k³`; on IV.38, `N = 2(s² - m²)`. -/
def N (n k : K) : K := n * (n + 1) + 2 * k ^ 3

/-- The sum `s = (2λ² + N)/(4λ)`, from `s - m = λ` and `s + m = N/(2λ)`. -/
def sP (n k l : K) : K := (2 * l ^ 2 + N n k) / (4 * l)

/-- The square root `m = (N - 2λ²)/(4λ)`. -/
def mP (n k l : K) : K := (N n k - 2 * l ^ 2) / (4 * l)

/-- The parametrization of IV.38 by `(n, k, λ)`: `s ∓ m = λ, N/(2λ)`, then `x = n(n + 1)/(2s)`,
`y = m²/s`, `z = k³/s`. The order of the unknowns is that of `IV38 x y z n m k`. -/
def toFun : K × K × K → K × K × K × K × K × K
  | (n, k, l) =>
    (n * (n + 1) / (2 * sP n k l), mP n k l ^ 2 / sP n k l, k ^ 3 / sP n k l, n, mP n k l, k)

/-- The inverse `(x, y, z, n, m, k) ↦ (n, k, s - m)`. -/
def invFun : K × K × K × K × K × K → K × K × K
  | (x, y, z, n, m, k) => (n, k, x + y + z - m)

/-- The solutions of IV.38. -/
def sol : Set (K × K × K × K × K × K) := {(x, y, z, n, m, k) | IV38 x y z n m k}

/-- The parameters with `λ ≠ 0` and `s ≠ 0`. -/
def dom : Set (K × K × K) := {(n, k, l) : K × K × K | l ≠ 0 ∧ 2 * l ^ 2 + N n k ≠ 0}

/-- The solutions with `s ≠ 0`. -/
def cod : Set (K × K × K × K × K × K) :=
  {(x, y, z, _n, _m, _k) : K × K × K × K × K × K | x + y + z ≠ 0}

/-- If `2(s² - m²) = N`, then `n(n + 1)/(2s) + m²/s + k³/s = s`. -/
theorem sum_eq {n k s m : K} (h2 : (2 : K) ≠ 0) (hs : s ≠ 0) (h : 2 * (s ^ 2 - m ^ 2) = N n k) :
    n * (n + 1) / (2 * s) + m ^ 2 / s + k ^ 3 / s = s := by
  unfold N at h
  field_simp
  linear_combination (-1) * h

/-- `2(s² - m²) = N` for the parametrization. -/
theorem sP_sq_sub_mP_sq {n k l : K} (h2 : (2 : K) ≠ 0) (hl : l ≠ 0) :
    2 * (sP n k l ^ 2 - mP n k l ^ 2) = N n k := by
  have h4 := four_ne_zero_of_two h2
  unfold sP mP
  field_simp
  ring

end IV38Param

open IV38Param in
/-- Lemma 3.2(d): IV.38 is rational over every field of characteristic not 2. -/
theorem IV38_ratParam (h2 : (2 : K) ≠ 0) :
    IsRatParam (dom (K := K)) sol (cod ∩ invFun ⁻¹' dom) toFun invFun := by
  have h4 := four_ne_zero_of_two h2
  apply IsRatParam.of_inv
  · rintro ⟨n, k, l⟩ ⟨hl, hs⟩
    have hs' : sP n k l ≠ 0 := div_ne_zero hs (mul_ne_zero h4 hl)
    have hsum := sum_eq h2 hs' (sP_sq_sub_mP_sq h2 hl)
    refine ⟨?_, ?_⟩
    · change 2 * ((_ + _ + _) * _) = _ ∧ (_ + _ + _) * _ = _ ∧ (_ + _ + _) * _ = _
      rw [hsum]
      exact ⟨by field_simp, by field_simp, by field_simp⟩
    · change _ + _ + _ ≠ 0; rw [hsum]; exact hs'
  · rintro ⟨n, k, l⟩ ⟨hl, hs⟩
    have hs' : sP n k l ≠ 0 := div_ne_zero hs (mul_ne_zero h4 hl)
    have hsum := sum_eq h2 hs' (sP_sq_sub_mP_sq h2 hl)
    simp only [toFun, invFun, Prod.mk.injEq, hsum, true_and]
    unfold sP mP
    field_simp
    ring
  · rintro ⟨x, y, z, n, m, k⟩ ⟨h1, h2', h3⟩ hs ⟨hl, -⟩
    change x + y + z ≠ 0 at hs
    change x + y + z - m ≠ 0 at hl
    -- on IV.38, `N = 2(s - m)(s + m)`
    have hN : N n k = 2 * (x + y + z - m) * (x + y + z + m) := by
      unfold N
      linear_combination (-1) * h1 - 2 * h3 - 2 * h2'
    have es : sP n k (x + y + z - m) = x + y + z := by
      unfold sP; rw [hN]; field_simp; ring
    have em : mP n k (x + y + z - m) = m := by
      unfold mP; rw [hN]; field_simp; ring
    simp only [invFun, toFun, es, em, Prod.mk.injEq, and_true]
    refine ⟨?_, ?_, ?_⟩
    · field_simp; linear_combination (-1) * h1
    · field_simp; linear_combination (-1) * h2'
    · field_simp; linear_combination (-1) * h3

/-! ## III.19 -/

namespace III19Param

/-- `φ(θ) = U(θ)² - V(θ)²`, so that `x_i = s² φ(θ_i)/2`. -/
def φ (θ : K) : K := cU θ ^ 2 - cV θ ^ 2

/-- The parametrization of III.19 by `θ ∈ K⁴`: `s = 2/∑ φ(θ_i)`, `x_i = s² φ(θ_i)/2`,
`u_i = s U(θ_i)`, `v_i = s V(θ_i)`. -/
def toFun (θ : Fin 4 → K) : (Fin 4 → K) × (Fin 4 → K) × (Fin 4 → K) :=
  (fun i => (2 / ∑ j, φ (θ j)) ^ 2 * φ (θ i) / 2, fun i => 2 / (∑ j, φ (θ j)) * cU (θ i),
    fun i => 2 / (∑ j, φ (θ j)) * cV (θ i))

/-- The inverse `θ_i = (v_i - u_i)/(u_i + v_i - 2s)`. -/
def invFun (p : (Fin 4 → K) × (Fin 4 → K) × (Fin 4 → K)) : Fin 4 → K :=
  fun i => (p.2.2 i - p.2.1 i) / (p.2.1 i + p.2.2 i - 2 * ∑ j, p.1 j)

/-- The solutions of III.19. -/
def sol : Set ((Fin 4 → K) × (Fin 4 → K) × (Fin 4 → K)) := {p | III19 p.1 p.2.1 p.2.2}

/-- The parameters with `θ_i² + 1 ≠ 0` and `∑ φ(θ_i) ≠ 0`. -/
def dom : Set (Fin 4 → K) := {θ | (∀ i, θ i ^ 2 + 1 ≠ 0) ∧ ∑ j, φ (θ j) ≠ 0}

/-- The solutions with `s ≠ 0` and `u_i + v_i ≠ 2s`. -/
def cod : Set ((Fin 4 → K) × (Fin 4 → K) × (Fin 4 → K)) :=
  {p | ∑ j, p.1 j ≠ 0 ∧ ∀ i, p.2.1 i + p.2.2 i - 2 * ∑ j, p.1 j ≠ 0}

end III19Param

open III19Param in
/-- Lemma 3.2(e): III.19, a fourfold, is rational over every field of characteristic not 2. -/
theorem III19_ratParam (h2 : (2 : K) ≠ 0) :
    IsRatParam (dom (K := K)) sol (cod ∩ invFun ⁻¹' dom) toFun invFun := by
  apply IsRatParam.of_inv
  · rintro θ ⟨hθ, hS⟩
    -- the sum of the four numbers is `s = 2/∑ φ`
    have hsum : ∑ i, (toFun θ).1 i = 2 / ∑ j, φ (θ j) := by
      simp only [toFun]
      rw [← Finset.sum_div, ← Finset.mul_sum]
      field_simp
    refine ⟨fun i => ?_, ?_, fun i => ?_⟩
    · -- `s² ± x_i = s²(1 ± φ_i/2)`, and `1 ± φ/2` is `U²`, resp. `V²`
      simp only [toFun] at hsum ⊢
      rw [hsum]
      have hU := cU_sq_add_cV_sq (hθ i)
      have hφ : φ (θ i) = cU (θ i) ^ 2 - cV (θ i) ^ 2 := rfl
      constructor
      · linear_combination (-(2 / ∑ j, φ (θ j)) ^ 2 / 2) * hU +
          ((2 / ∑ j, φ (θ j)) ^ 2 / 2) * hφ +
          (-4 * (∑ j, φ (θ j))⁻¹ ^ 2 * (1 - cU (θ i) ^ 2)) * mul_inv_cancel₀ h2
      · linear_combination (-(2 / ∑ j, φ (θ j)) ^ 2 / 2) * hU -
          ((2 / ∑ j, φ (θ j)) ^ 2 / 2) * hφ +
          (-4 * (∑ j, φ (θ j))⁻¹ ^ 2 * (1 - cV (θ i) ^ 2)) * mul_inv_cancel₀ h2
    · rw [hsum]; exact div_ne_zero h2 hS
    · simp only [toFun] at hsum ⊢
      rw [hsum, show ∀ c a b : K, c * a + c * b - 2 * c = c * (a + b - 2) by intros; ring,
        cU_add_cV_sub_two (hθ i)]
      exact mul_ne_zero (div_ne_zero h2 hS)
        (div_ne_zero (neg_ne_zero.2 (four_ne_zero_of_two h2)) (hθ i))
  · rintro θ ⟨hθ, hS⟩
    have hsum : ∑ i, (toFun θ).1 i = 2 / ∑ j, φ (θ j) := by
      simp only [toFun]
      rw [← Finset.sum_div, ← Finset.mul_sum]
      field_simp
    funext i
    simp only [invFun]
    rw [hsum]
    simp only [toFun]
    rw [← mul_sub, ← mul_add, show ∀ c a : K, c * a - 2 * c = c * (a - 2) by intros; ring,
      mul_div_mul_left _ _ (div_ne_zero h2 hS)]
    exact conic_left_inv h2 (hθ i)
  · rintro ⟨x, u, v⟩ hsol ⟨hs, hD⟩ ⟨hθ, hS⟩
    simp only at hs hD hsol
    set s := ∑ j, x j with hs_def
    -- the point `(u_i/s, v_i/s)` lies on `U² + V² = 2`, and `U² - V² = 2 x_i / s²`
    have hc : ∀ i, (u i / s) ^ 2 + (v i / s) ^ 2 = 2 := fun i => by
      field_simp; linear_combination -((hsol i).1 + (hsol i).2)
    have hD' : ∀ i, u i / s + v i / s - 2 ≠ 0 := fun i => by
      rw [← mul_ne_zero_iff_right hs]; field_simp; convert hD i using 1; ring
    have hθi : ∀ i, (v i - u i) / (u i + v i - 2 * s) = (v i / s - u i / s) /
        (u i / s + v i / s - 2) := fun i => by
      rw [div_eq_div_iff (hD i) (hD' i)]; field_simp
    have hinv := fun i => conic_right_inv h2 (hc i) (hD' i)
    have hU : ∀ i, cU (invFun (x, u, v) i) = u i / s := fun i => by
      simp only [invFun, ← hs_def, hθi]; exact (hinv i).2.1
    have hV : ∀ i, cV (invFun (x, u, v) i) = v i / s := fun i => by
      simp only [invFun, ← hs_def, hθi]; exact (hinv i).2.2
    have hφ : ∀ i, φ (invFun (x, u, v) i) = 2 * x i / s ^ 2 := fun i => by
      simp only [φ, hU, hV]; field_simp; linear_combination (hsol i).2 - (hsol i).1
    have hS' : ∑ j, φ (invFun (x, u, v) j) = 2 / s := by
      simp only [hφ]; rw [← Finset.sum_div, ← Finset.mul_sum, ← hs_def]; field_simp
    simp only [toFun, hU, hV, hS', Prod.mk.injEq]
    refine ⟨funext fun i => ?_, funext fun i => ?_, funext fun i => ?_⟩
    · rw [hφ]; field_simp
    · field_simp
    · field_simp

end Arithmetica
