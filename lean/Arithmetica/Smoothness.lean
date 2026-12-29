import Arithmetica.Problems

/-!
# Smoothness of the cubic threefolds V.15–V.17 (Lemma 3.5) and of V.29

* V.15 asks for `s³ + x = u³` etc., so `x = u³ - s³`, and `s = x + y + z` becomes the cubic
  `u³ + v³ + w³ = 3s³ + s`; homogenized, `u³ + v³ + w³ = 3s³ + st²` in `P⁴`. The solution set is
  isomorphic to the cubic (`V15_iso`), and similarly for V.16 (`3s³ - s`) and V.17
  (`s - 3s³`).
* In characteristic not 2 or 3 the partial derivatives of each cubic vanish only at `0`
  (`V15_smooth` etc.), and by Euler's formula `∑ xᵢ ∂F/∂xᵢ = 3F` (`euler_V15`) so the projective
  cubics are smooth. They contain the point `(1 : -1 : 0 : 0 : 1)` (`point_V15` etc.).
* V.29, `w² = x⁴ + y⁴ + z⁴` in `P(1, 1, 1, 2)`: in characteristic not 2 the partial derivatives
  vanish only at `0` (`V29_smooth`), and `x∂ₓ + y∂_y + z∂_z + 2w∂_w = 4F`.

Unirationality (Kollár) and non-rationality (Clemens–Griffiths) stay on paper.
-/

namespace Arithmetica

variable {K : Type*} [Field K]

/-- The homogeneous cubic of V.15: `u³ + v³ + w³ - 3s³ - st²`. -/
def F15 (u v w s t : K) : K := u ^ 3 + v ^ 3 + w ^ 3 - 3 * s ^ 3 - s * t ^ 2

/-- The homogeneous cubic of V.16: `u³ + v³ + w³ - 3s³ + st²`. -/
def F16 (u v w s t : K) : K := u ^ 3 + v ^ 3 + w ^ 3 - 3 * s ^ 3 + s * t ^ 2

/-- The homogeneous cubic of V.17: `u³ + v³ + w³ + 3s³ - st²`. -/
def F17 (u v w s t : K) : K := u ^ 3 + v ^ 3 + w ^ 3 + 3 * s ^ 3 - s * t ^ 2

/-! ## The systems are the cubics -/

/-- `(x, y, z, u, v, w) ↦ (u, v, w, s)` with `s = x + y + z`. -/
def toCubic : K × K × K × K × K × K → K × K × K × K
  | (x, y, z, u, v, w) => (u, v, w, x + y + z)

/-- Lemma 3.5: V.15 is isomorphic to the affine cubic `F15 u v w s 1 = 0` by
`x = u³ - s³`, `y = v³ - s³`, `z = w³ - s³`. -/
theorem V15_iso :
    IsBirat {(x, y, z, u, v, w) : K × K × K × K × K × K | V15 x y z u v w} Set.univ
      {(u, v, w, s) : K × K × K × K | F15 u v w s 1 = 0} Set.univ toCubic
      (fun (u, v, w, s) => (u ^ 3 - s ^ 3, v ^ 3 - s ^ 3, w ^ 3 - s ^ 3, u, v, w)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨x, y, z, u, v, w⟩ ⟨⟨h1, h2, h3⟩, -⟩
    refine ⟨?_, trivial⟩
    change u ^ 3 + v ^ 3 + w ^ 3 - 3 * (x + y + z) ^ 3 - (x + y + z) * 1 ^ 2 = 0
    linear_combination -h1 - h2 - h3
  · rintro ⟨u, v, w, s⟩ ⟨h, -⟩
    change u ^ 3 + v ^ 3 + w ^ 3 - 3 * s ^ 3 - s * 1 ^ 2 = 0 at h
    -- the sum of the three numbers is `s`
    have hs : u ^ 3 - s ^ 3 + (v ^ 3 - s ^ 3) + (w ^ 3 - s ^ 3) = s := by linear_combination h
    refine ⟨⟨?_, ?_, ?_⟩, trivial⟩ <;> simp only [hs] <;> ring
  · rintro ⟨x, y, z, u, v, w⟩ ⟨⟨h1, h2, h3⟩, -⟩
    simp only [toCubic, Prod.mk.injEq, and_true]
    exact ⟨by linear_combination -h1, by linear_combination -h2, by linear_combination -h3⟩
  · rintro ⟨u, v, w, s⟩ ⟨h, -⟩
    change u ^ 3 + v ^ 3 + w ^ 3 - 3 * s ^ 3 - s * 1 ^ 2 = 0 at h
    simp only [toCubic, Prod.mk.injEq, true_and]
    linear_combination h

/-- Lemma 3.5: V.16 is isomorphic to the affine cubic `F16 u v w s 1 = 0` by `x = s³ - u³` etc. -/
theorem V16_iso :
    IsBirat {(x, y, z, u, v, w) : K × K × K × K × K × K | V16 x y z u v w} Set.univ
      {(u, v, w, s) : K × K × K × K | F16 u v w s 1 = 0} Set.univ toCubic
      (fun (u, v, w, s) => (s ^ 3 - u ^ 3, s ^ 3 - v ^ 3, s ^ 3 - w ^ 3, u, v, w)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨x, y, z, u, v, w⟩ ⟨⟨h1, h2, h3⟩, -⟩
    refine ⟨?_, trivial⟩
    change u ^ 3 + v ^ 3 + w ^ 3 - 3 * (x + y + z) ^ 3 + (x + y + z) * 1 ^ 2 = 0
    linear_combination -h1 - h2 - h3
  · rintro ⟨u, v, w, s⟩ ⟨h, -⟩
    change u ^ 3 + v ^ 3 + w ^ 3 - 3 * s ^ 3 + s * 1 ^ 2 = 0 at h
    have hs : s ^ 3 - u ^ 3 + (s ^ 3 - v ^ 3) + (s ^ 3 - w ^ 3) = s := by linear_combination -h
    refine ⟨⟨?_, ?_, ?_⟩, trivial⟩ <;> simp only [hs] <;> ring
  · rintro ⟨x, y, z, u, v, w⟩ ⟨⟨h1, h2, h3⟩, -⟩
    simp only [toCubic, Prod.mk.injEq, and_true]
    exact ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3⟩
  · rintro ⟨u, v, w, s⟩ ⟨h, -⟩
    change u ^ 3 + v ^ 3 + w ^ 3 - 3 * s ^ 3 + s * 1 ^ 2 = 0 at h
    simp only [toCubic, Prod.mk.injEq, true_and]
    linear_combination -h

/-- Lemma 3.5: V.17 is isomorphic to the affine cubic `F17 u v w s 1 = 0` by `x = u³ + s³` etc. -/
theorem V17_iso :
    IsBirat {(x, y, z, u, v, w) : K × K × K × K × K × K | V17 x y z u v w} Set.univ
      {(u, v, w, s) : K × K × K × K | F17 u v w s 1 = 0} Set.univ toCubic
      (fun (u, v, w, s) => (u ^ 3 + s ^ 3, v ^ 3 + s ^ 3, w ^ 3 + s ^ 3, u, v, w)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨x, y, z, u, v, w⟩ ⟨⟨h1, h2, h3⟩, -⟩
    refine ⟨?_, trivial⟩
    change u ^ 3 + v ^ 3 + w ^ 3 + 3 * (x + y + z) ^ 3 - (x + y + z) * 1 ^ 2 = 0
    linear_combination -h1 - h2 - h3
  · rintro ⟨u, v, w, s⟩ ⟨h, -⟩
    change u ^ 3 + v ^ 3 + w ^ 3 + 3 * s ^ 3 - s * 1 ^ 2 = 0 at h
    have hs : u ^ 3 + s ^ 3 + (v ^ 3 + s ^ 3) + (w ^ 3 + s ^ 3) = s := by linear_combination h
    refine ⟨⟨?_, ?_, ?_⟩, trivial⟩ <;> simp only [hs] <;> ring
  · rintro ⟨x, y, z, u, v, w⟩ ⟨⟨h1, h2, h3⟩, -⟩
    simp only [toCubic, Prod.mk.injEq, and_true]
    exact ⟨by linear_combination -h1, by linear_combination -h2, by linear_combination -h3⟩
  · rintro ⟨u, v, w, s⟩ ⟨h, -⟩
    change u ^ 3 + v ^ 3 + w ^ 3 + 3 * s ^ 3 - s * 1 ^ 2 = 0 at h
    simp only [toCubic, Prod.mk.injEq, true_and]
    linear_combination h

/-! ## Smoothness -/

/-- Euler's formula for `F15`: `∑ xᵢ ∂F/∂xᵢ = 3F`. So in characteristic not 3, a common zero
of the partial derivatives lies on the cubic. -/
theorem euler_V15 (u v w s t : K) :
    u * (3 * u ^ 2) + v * (3 * v ^ 2) + w * (3 * w ^ 2) + s * (-9 * s ^ 2 - t ^ 2) +
      t * (-2 * s * t) = 3 * F15 u v w s t := by
  unfold F15; ring

/-- Lemma 3.5: in characteristic not 2 or 3, the partial derivatives
`(3u², 3v², 3w², -9s² - t², -2st)` of `F15` vanish only at `0`: the cubic threefold V.15 is
smooth. -/
theorem V15_smooth {u v w s t : K} (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (hu : 3 * u ^ 2 = 0) (hv : 3 * v ^ 2 = 0) (hw : 3 * w ^ 2 = 0)
    (hs : -9 * s ^ 2 - t ^ 2 = 0) (ht : -2 * s * t = 0) :
    u = 0 ∧ v = 0 ∧ w = 0 ∧ s = 0 ∧ t = 0 := by
  have h9 : (9 : K) ≠ 0 := by
    rw [show (9 : K) = 3 * 3 by norm_num]; exact mul_ne_zero h3 h3
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 hu).resolve_left h3)
  · exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 hv).resolve_left h3)
  · exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 hw).resolve_left h3)
  · -- `st = 0`, and either factor vanishing forces the other by `9s² + t² = 0`
    have hst : s * t = 0 := by
      have := (mul_eq_zero.1 (show (-2) * (s * t) = 0 by linear_combination ht)).resolve_left
        (neg_ne_zero.2 h2)
      exact this
    rcases mul_eq_zero.1 hst with h | h
    · subst h
      exact ⟨rfl, pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination -hs)⟩
    · subst h
      refine ⟨?_, rfl⟩
      exact pow_eq_zero_iff two_ne_zero |>.1
        ((mul_eq_zero.1 (show 9 * s ^ 2 = 0 by linear_combination -hs)).resolve_left h9)

/-- Lemma 3.5: the same for V.16, with partial derivatives `(3u², 3v², 3w², -9s² + t², 2st)`. -/
theorem V16_smooth {u v w s t : K} (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (hu : 3 * u ^ 2 = 0) (hv : 3 * v ^ 2 = 0) (hw : 3 * w ^ 2 = 0)
    (hs : -9 * s ^ 2 + t ^ 2 = 0) (ht : 2 * s * t = 0) :
    u = 0 ∧ v = 0 ∧ w = 0 ∧ s = 0 ∧ t = 0 := by
  have h9 : (9 : K) ≠ 0 := by
    rw [show (9 : K) = 3 * 3 by norm_num]; exact mul_ne_zero h3 h3
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 hu).resolve_left h3)
  · exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 hv).resolve_left h3)
  · exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 hw).resolve_left h3)
  · have hst : s * t = 0 :=
      (mul_eq_zero.1 (show 2 * (s * t) = 0 by linear_combination ht)).resolve_left h2
    rcases mul_eq_zero.1 hst with h | h
    · subst h
      exact ⟨rfl, pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination hs)⟩
    · subst h
      refine ⟨?_, rfl⟩
      exact pow_eq_zero_iff two_ne_zero |>.1
        ((mul_eq_zero.1 (show 9 * s ^ 2 = 0 by linear_combination -hs)).resolve_left h9)

/-- Lemma 3.5: the same for V.17, with partial derivatives `(3u², 3v², 3w², 9s² - t², -2st)`. -/
theorem V17_smooth {u v w s t : K} (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (hu : 3 * u ^ 2 = 0) (hv : 3 * v ^ 2 = 0) (hw : 3 * w ^ 2 = 0)
    (hs : 9 * s ^ 2 - t ^ 2 = 0) (ht : -2 * s * t = 0) :
    u = 0 ∧ v = 0 ∧ w = 0 ∧ s = 0 ∧ t = 0 :=
  V16_smooth h2 h3 hu hv hw (by linear_combination -hs) (by linear_combination -ht)

/-- Lemma 3.5: `(1 : -1 : 0 : 0 : 1)` lies on the three cubics. -/
theorem point_V15_V16_V17 :
    F15 (1 : K) (-1) 0 0 1 = 0 ∧ F16 (1 : K) (-1) 0 0 1 = 0 ∧ F17 (1 : K) (-1) 0 0 1 = 0 := by
  simp only [F15, F16, F17]; norm_num

/-- V.29, `F = x⁴ + y⁴ + z⁴ - w²` in `P(1, 1, 1, 2)`: weighted Euler formula. -/
theorem euler_V29 (x y z w : K) :
    x * (4 * x ^ 3) + y * (4 * y ^ 3) + z * (4 * z ^ 3) + 2 * w * (-2 * w) =
      4 * (x ^ 4 + y ^ 4 + z ^ 4 - w ^ 2) := by
  ring

/-- V.29 is smooth in characteristic not 2: the partial derivatives
`(4x³, 4y³, 4z³, -2w)` vanish only at `0`. -/
theorem V29_smooth {x y z w : K} (h2 : (2 : K) ≠ 0) (hx : 4 * x ^ 3 = 0) (hy : 4 * y ^ 3 = 0)
    (hz : 4 * z ^ 3 = 0) (hw : -2 * w = 0) : x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := by
  have h4 := four_ne_zero_of_two h2
  exact ⟨pow_eq_zero_iff three_ne_zero |>.1 ((mul_eq_zero.1 hx).resolve_left h4),
    pow_eq_zero_iff three_ne_zero |>.1 ((mul_eq_zero.1 hy).resolve_left h4),
    pow_eq_zero_iff three_ne_zero |>.1 ((mul_eq_zero.1 hz).resolve_left h4),
    (mul_eq_zero.1 hw).resolve_left (neg_ne_zero.2 h2)⟩

end Arithmetica
