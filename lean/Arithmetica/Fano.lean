import Arithmetica.Twists

/-!
# II.32 and II.33 are rational over `ℚ` (Computation 3.15)

II.32 asks for `x² + y`, `y² + z`, `z² + x` squares. Put `a = u - x`, `b = v - y`, `c = w - z`.
Then `x² + y = u²` says `y = 2ax + a²`, and similarly `z = 2by + b²`, `x = 2cz + c²`: a linear
system in `(x, y, z)` with determinant `1 - 8abc`. Solving it gives the parametrization of II.32
by `(a, b, c)`, over every field. (In the article's homogeneous coordinates the determinant is
`t³ - 8abc`; this is the projection from the plane `t = 0, u = x, v = y, w = z`, one of eight
planes on the projective closure, see `II32_planes`.) II.33 follows by the twist of Lemma 3.1.

* `II32_ratParam`: II.32 is birational to `K³`, for every field `K`.
* `II33_ratParam`: the same for II.33.
-/

namespace Arithmetica

namespace II32Param

variable {K : Type*} [Field K]

/-- The determinant `1 - 8abc` of the linear system. -/
def den (a b c : K) : K := 1 - 8 * a * b * c

/-- The numerator of `x` in the solution of the linear system (`y`, `z`: permute cyclically). -/
def num (a b c : K) : K := c ^ 2 + 2 * b ^ 2 * c + 4 * a ^ 2 * b * c

/-- The parametrization `(a, b, c) ↦ (x, y, z, x + a, y + b, z + c)` of II.32. -/
def toFun : K × K × K → K × K × K × K × K × K
  | (a, b, c) =>
    (num a b c / den a b c, num b c a / den a b c, num c a b / den a b c,
      num a b c / den a b c + a, num b c a / den a b c + b, num c a b / den a b c + c)

/-- The inverse `(x, y, z, u, v, w) ↦ (u - x, v - y, w - z)`. -/
def invFun : K × K × K × K × K × K → K × K × K
  | (x, y, z, u, v, w) => (u - x, v - y, w - z)

/-- The solutions of II.32. -/
def sol : Set (K × K × K × K × K × K) := {(x, y, z, u, v, w) | II32 x y z u v w}

/-- The parameters where the determinant does not vanish. -/
def dom : Set (K × K × K) := {(a, b, c) | den a b c ≠ 0}

/-- The solutions where the determinant does not vanish. -/
def cod : Set (K × K × K × K × K × K) := {(x, y, z, u, v, w) | den (u - x) (v - y) (w - z) ≠ 0}

end II32Param

open II32Param in
/-- Computation 3.15: II.32 is rational over every field `K`. The parametrization `toFun` and
its inverse `invFun` are mutually inverse bijections between the `(a, b, c) ∈ K³` with
`1 - 8abc ≠ 0` and the solutions of II.32 with `1 - 8(u - x)(v - y)(w - z) ≠ 0`. -/
theorem II32_ratParam (K : Type*) [Field K] :
    IsRatParam (dom (K := K)) sol cod toFun invFun := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `toFun` lands on II.32: each equation is `y = 2ax + a²` (cyclically), times `den`
    rintro ⟨a, b, c⟩ ⟨-, hD⟩
    change den a b c ≠ 0 at hD
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [num, den] at hD ⊢; linear_combination a ^ 2 * mul_inv_cancel₀ hD
    · simp only [num, den] at hD ⊢; linear_combination b ^ 2 * mul_inv_cancel₀ hD
    · simp only [num, den] at hD ⊢; linear_combination c ^ 2 * mul_inv_cancel₀ hD
    · change den (_ + a - _) (_ + b - _) (_ + c - _) ≠ 0
      simpa only [add_sub_cancel_left] using hD
  · -- `invFun` lands in the domain: that is the definition of `cod`
    rintro ⟨x, y, z, u, v, w⟩ ⟨-, hD⟩
    exact ⟨trivial, hD⟩
  · -- `invFun ∘ toFun = id`
    rintro ⟨a, b, c⟩ -
    simp only [toFun, invFun, add_sub_cancel_left]
  · -- `toFun ∘ invFun = id`: solve the linear system
    rintro ⟨x, y, z, u, v, w⟩ ⟨⟨h1, h2, h3⟩, hD⟩
    change den (u - x) (v - y) (w - z) ≠ 0 at hD
    -- the three coordinates times the determinant
    have hx : num (u - x) (v - y) (w - z) = x * den (u - x) (v - y) (w - z) := by
      simp only [num, den]
      linear_combination -h3 - 2 * (w - z) * h2 - 4 * (v - y) * (w - z) * h1
    have hy : num (v - y) (w - z) (u - x) = y * den (u - x) (v - y) (w - z) := by
      simp only [num, den]
      linear_combination -h1 - 2 * (u - x) * h3 - 4 * (w - z) * (u - x) * h2
    have hz : num (w - z) (u - x) (v - y) = z * den (u - x) (v - y) (w - z) := by
      simp only [num, den]
      linear_combination -h2 - 2 * (v - y) * h1 - 4 * (u - x) * (v - y) * h3
    have ex : num (u - x) (v - y) (w - z) / den (u - x) (v - y) (w - z) = x := by
      rw [div_eq_iff hD, hx]
    have ey : num (v - y) (w - z) (u - x) / den (u - x) (v - y) (w - z) = y := by
      rw [div_eq_iff hD, hy]
    have ez : num (w - z) (u - x) (v - y) / den (u - x) (v - y) (w - z) = z := by
      rw [div_eq_iff hD, hz]
    simp only [invFun, toFun, ex, ey, ez, add_sub_cancel]

/-- The sign change `(x, y, z, u, v, w) ↦ (-x, -y, -z, u, v, w)` of Lemma 3.1. -/
def negXYZ {K : Type*} [Field K] : K × K × K × K × K × K → K × K × K × K × K × K
  | (x, y, z, u, v, w) => (-x, -y, -z, u, v, w)

/-- The solutions of II.33. -/
def II33sol {K : Type*} [Field K] : Set (K × K × K × K × K × K) :=
  {(x, y, z, u, v, w) | II33 x y z u v w}

open II32Param in
/-- Computation 3.15 and Lemma 3.1: II.33 is rational over every field `K`, by the
parametrization of II.32 followed by the sign change of `x, y, z`. -/
theorem II33_ratParam (K : Type*) [Field K] :
    IsRatParam (dom (K := K)) II33sol (negXYZ ⁻¹' cod) (negXYZ ∘ toFun) (invFun ∘ negXYZ) := by
  refine (II32_ratParam K).comp_iso ?_ ?_ ?_
  · rintro ⟨x, y, z, u, v, w⟩; simp [negXYZ]
  · rintro ⟨x, y, z, u, v, w⟩; simp [negXYZ]
  · rintro ⟨x, y, z, u, v, w⟩; exact II32_iff_II33 x y z u v w

/-- Computation 3.15: the eight planes `t = 0`, `u = ε₁x`, `v = ε₂y`, `w = ε₃z` (`εᵢ = ±1`) lie on
the projective closure `x² + yt = u²`, `y² + zt = v²`, `z² + xt = w²` of II.32. -/
theorem II32_planes {R : Type*} [CommRing R] {ε₁ ε₂ ε₃ : R} (h₁ : ε₁ ^ 2 = 1) (h₂ : ε₂ ^ 2 = 1)
    (h₃ : ε₃ ^ 2 = 1) (x y z : R) :
    x ^ 2 + y * 0 = (ε₁ * x) ^ 2 ∧ y ^ 2 + z * 0 = (ε₂ * y) ^ 2 ∧
      z ^ 2 + x * 0 = (ε₃ * z) ^ 2 :=
  ⟨by linear_combination -x ^ 2 * h₁, by linear_combination -y ^ 2 * h₂,
    by linear_combination -z ^ 2 * h₃⟩

end Arithmetica
