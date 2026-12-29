import Arithmetica.Problems

/-!
# Twists (Lemma 3.1)

Problems that differ only by "added to" and "subtracted from" usually define isomorphic varieties.
Each statement below is an explicit substitution, visibly invertible (a sign change, or a scaling
by a nonzero constant), that takes the solutions of one system exactly to the solutions of the
other.

* Over every commutative ring, by changing the sign of the original unknowns: II.20/II.21,
  II.22/II.23, II.24/II.25, II.32/II.33, II.34/II.35, III.2/III.3, III.12/III.13, III.17/III.18,
  IV.26/IV.27, VI.12/VI.13, VI.14/VI.15; and V.16/V.17 by changing the sign of the cube roots.
  (In the article's homogeneous coordinates this is the sign change of the homogenizing variable.)
* With an element `i`, `i² = -1`: III.1 ≅ II.35, VI.5 ≅ VI.3 (with `-a`), IV.16 ≅ IV.17,
  V.15 ≅ V.16; with moreover `d² = -i`: IV.22 ≅ IV.23.
* Scaling the given number by a nonzero square: III.10 (so III.10 ≅ III.11 ≅ IV.19 as soon as the
  ratio of the given numbers is a square), V.1 (V.1 ≅ V.2), V.27 (V.27 ≅ V.28) and VI.3
  (VI.3 ≅ VI.4); and III.15, III.16 are III.10 with `a = -1` after `x ↦ x ± 1`.

Not formalized here: III.12 ≅ V.27 (Computation 3.15), which needs an explicit linear change of
coordinates over a number field.
-/

namespace Arithmetica

section Ring

variable {R : Type*} [CommRing R]

/-- Lemma 3.1: II.20 ≅ II.21 by `(x, y) ↦ (-x, -y)`. -/
theorem II20_iff_II21 (x y u v : R) : II20 x y u v ↔ II21 (-x) (-y) u v := by
  unfold II20 II21; constructor <;> rintro ⟨h1, h2⟩ <;>
    exact ⟨by linear_combination h1, by linear_combination h2⟩

/-- Lemma 3.1: II.22 ≅ II.23 by `(x, y) ↦ (-x, -y)`. -/
theorem II22_iff_II23 (x y u v : R) : II22 x y u v ↔ II23 (-x) (-y) u v := by
  unfold II22 II23; constructor <;> rintro ⟨h1, h2⟩ <;>
    exact ⟨by linear_combination h1, by linear_combination h2⟩

/-- Lemma 3.1: II.24 ≅ II.25 by `(x, y) ↦ (-x, -y)`. -/
theorem II24_iff_II25 (x y u v : R) : II24 x y u v ↔ II25 (-x) (-y) u v := by
  unfold II24 II25; constructor <;> rintro ⟨h1, h2⟩ <;>
    exact ⟨by linear_combination h1, by linear_combination h2⟩

/-- Lemma 3.1: II.32 ≅ II.33 by `(x, y, z) ↦ (-x, -y, -z)`. -/
theorem II32_iff_II33 (x y z u v w : R) : II32 x y z u v w ↔ II33 (-x) (-y) (-z) u v w := by
  unfold II32 II33; constructor <;> rintro ⟨h1, h2, h3⟩ <;>
    exact ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3⟩

/-- Lemma 3.1: II.34 ≅ II.35 by `(x, y, z) ↦ (-x, -y, -z)`. -/
theorem II34_iff_II35 (x y z u v w : R) : II34 x y z u v w ↔ II35 (-x) (-y) (-z) u v w := by
  unfold II34 II35; constructor <;> rintro ⟨h1, h2, h3⟩ <;>
    exact ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3⟩

/-- Lemma 3.1: III.2 ≅ III.3 by `(x, y, z) ↦ (-x, -y, -z)`. -/
theorem III2_iff_III3 (x y z u v w : R) : III2 x y z u v w ↔ III3 (-x) (-y) (-z) u v w := by
  unfold III2 III3; constructor <;> rintro ⟨h1, h2, h3⟩ <;>
    exact ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3⟩

/-- Lemma 3.1: III.12 ≅ III.13 by `(x, y, z) ↦ (-x, -y, -z)`. -/
theorem III12_iff_III13 (x y z u v w : R) :
    III12 x y z u v w ↔ III13 (-x) (-y) (-z) u v w := by
  unfold III12 III13; constructor <;> rintro ⟨h1, h2, h3⟩ <;>
    exact ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3⟩

/-- Lemma 3.1: III.17 ≅ III.18 by `(x, y) ↦ (-x, -y)`, with the square roots permuted. -/
theorem III17_iff_III18 (x y u v w : R) : III17 x y u v w ↔ III18 (-x) (-y) v w u := by
  unfold III17 III18; constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linear_combination h2, by linear_combination h3, by linear_combination h1⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linear_combination h3, by linear_combination h1, by linear_combination h2⟩

/-- Lemma 3.1: IV.26 ≅ IV.27 by `(x, y) ↦ (-x, -y)`. (In the article's homogeneous coordinates,
where `t` is the homogenizing variable, this is `t ↦ -t` together with `u, v ↦ -u, -v`.) -/
theorem IV26_iff_IV27 (x y u v : R) : IV26 x y u v ↔ IV27 (-x) (-y) u v := by
  unfold IV26 IV27; constructor <;> rintro ⟨h1, h2⟩ <;>
    exact ⟨by linear_combination h1, by linear_combination h2⟩

/-- Lemma 3.1: VI.12 ≅ VI.13 by `(p, b, h) ↦ (-p, -b, -h)`. -/
theorem VI12_iff_VI13 (p b h u v : R) : VI12 p b h u v ↔ VI13 (-p) (-b) (-h) u v := by
  unfold VI12 VI13; constructor <;> rintro ⟨h1, h2, h3⟩ <;>
    exact ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3⟩

/-- Lemma 3.1: VI.14 ≅ VI.15 by `(p, b, h) ↦ (-p, -b, -h)`. -/
theorem VI14_iff_VI15 (p b h u v : R) : VI14 p b h u v ↔ VI15 (-p) (-b) (-h) u v := by
  unfold VI14 VI15; constructor <;> rintro ⟨h1, h2, h3⟩ <;>
    exact ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3⟩

/-- Lemma 3.1: V.16 ≅ V.17 by changing the signs of the cube roots. -/
theorem V16_iff_V17 (x y z u v w : R) : V16 x y z u v w ↔ V17 x y z (-u) (-v) (-w) := by
  unfold V16 V17; constructor <;> rintro ⟨h1, h2, h3⟩ <;>
    exact ⟨by linear_combination -h1, by linear_combination -h2, by linear_combination -h3⟩

/-- Lemma 3.1: III.1 ≅ II.35 by `u ↦ i u` (and `v`, `w` likewise), where `i² = -1`. -/
theorem III1_iff_II35 {i : R} (hi : i ^ 2 = -1) (x y z u v w : R) :
    III1 x y z u v w ↔ II35 x y z (i * u) (i * v) (i * w) := by
  unfold III1 II35; constructor <;> rintro ⟨h1, h2, h3⟩
  · exact ⟨by linear_combination -h1 - u ^ 2 * hi, by linear_combination -h2 - v ^ 2 * hi,
      by linear_combination -h3 - w ^ 2 * hi⟩
  · exact ⟨by linear_combination -h1 - u ^ 2 * hi, by linear_combination -h2 - v ^ 2 * hi,
      by linear_combination -h3 - w ^ 2 * hi⟩

/-- Lemma 3.1: VI.5 with `a` ≅ VI.3 with `-a` (that is, VI.4 with `a`) by `u ↦ i u`. -/
theorem VI5_iff_VI3 {i : R} (hi : i ^ 2 = -1) (a p b h u : R) :
    VI5 a p b h u ↔ VI3 (-a) p b h (i * u) := by
  unfold VI5 VI3; constructor <;> rintro ⟨h1, h2⟩
  · exact ⟨h1, by linear_combination -h2 - 2 * u ^ 2 * hi⟩
  · exact ⟨h1, by linear_combination -h2 - 2 * u ^ 2 * hi⟩

/-- Lemma 3.1: IV.16 ≅ IV.17 by `(x, y, z) ↦ (-x, -y, -z)` and `r ↦ i r`. -/
theorem IV16_iff_IV17 {i : R} (hi : i ^ 2 = -1) (x y z r u v w : R) :
    IV16 x y z r u v w ↔ IV17 (-x) (-y) (-z) (i * r) u v w := by
  unfold IV16 IV17; constructor <;> rintro ⟨h0, h1, h2, h3⟩
  · exact ⟨by linear_combination -h0 - r ^ 2 * hi, by linear_combination h1,
      by linear_combination h2, by linear_combination h3⟩
  · exact ⟨by linear_combination -h0 - r ^ 2 * hi, by linear_combination h1,
      by linear_combination h2, by linear_combination h3⟩

/-- Lemma 3.1: III.15 is III.10 with `a = -1` in the coordinates `x + 1`, `y + 1`, `z + 1`. -/
theorem III15_iff_III10 (x y z u v w : R) :
    III15 x y z u v w ↔ III10 (-1) (x + 1) (y + 1) (z + 1) u v w := by
  unfold III15 III10; constructor <;> rintro ⟨h1, h2, h3⟩ <;>
    exact ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3⟩

/-- Lemma 3.1: III.16 is III.10 with `a = -1` in the coordinates `x - 1`, `y - 1`, `z - 1`. -/
theorem III16_iff_III10 (x y z u v w : R) :
    III16 x y z u v w ↔ III10 (-1) (x - 1) (y - 1) (z - 1) u v w := by
  unfold III16 III10; constructor <;> rintro ⟨h1, h2, h3⟩ <;>
    exact ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3⟩

end Ring

section Field

variable {K : Type*} [Field K]

/-- Lemma 3.1: scaling all unknowns of III.10 by `c ≠ 0` multiplies the given number by `c²`.
So III.10 with `a` and with `a'` are isomorphic when `a' / a` is a square; in particular III.10,
III.11 and IV.19 (`a = 12`, `-10` and `1`) are isomorphic over `ℚ̄`. -/
theorem III10_scale {c : K} (hc : c ≠ 0) (a x y z u v w : K) :
    III10 a x y z u v w ↔ III10 (c ^ 2 * a) (c * x) (c * y) (c * z) (c * u) (c * v) (c * w) := by
  unfold III10
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  constructor <;> rintro ⟨h1, h2, h3⟩
  · exact ⟨by linear_combination c ^ 2 * h1, by linear_combination c ^ 2 * h2,
      by linear_combination c ^ 2 * h3⟩
  · exact ⟨mul_left_cancel₀ hc2 (by linear_combination h1),
      mul_left_cancel₀ hc2 (by linear_combination h2),
      mul_left_cancel₀ hc2 (by linear_combination h3)⟩

/-- Lemma 3.1: scaling V.1 by `c ≠ 0` (the numbers by `c²`, the square roots by `c`) multiplies
the given number by `c²`. So V.1 with `a` and V.2 with `a'` (that is, V.1 with `-a'`) are
isomorphic when `-a' / a` is a square. -/
theorem V1_scale {c : K} (hc : c ≠ 0) (a x y z u v w : K) :
    V1 a x y z u v w ↔
      V1 (c ^ 2 * a) (c ^ 2 * x) (c ^ 2 * y) (c ^ 2 * z) (c * u) (c * v) (c * w) := by
  unfold V1
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hc4 : c ^ 4 ≠ 0 := pow_ne_zero 4 hc
  constructor <;> rintro ⟨h1, h2, h3, h4⟩
  · exact ⟨by linear_combination c ^ 2 * h1, by linear_combination c ^ 2 * h2,
      by linear_combination c ^ 2 * h3, by linear_combination c ^ 4 * h4⟩
  · exact ⟨mul_left_cancel₀ hc2 (by linear_combination h1),
      mul_left_cancel₀ hc2 (by linear_combination h2),
      mul_left_cancel₀ hc2 (by linear_combination h3),
      mul_left_cancel₀ hc4 (by linear_combination h4)⟩

/-- Lemma 3.1: scaling V.27 by `c ≠ 0` multiplies the given number by `c²`. So V.27 with `a` and
V.28 with `a'` (that is, V.27 with `-a'`) are isomorphic when `-a' / a` is a square. -/
theorem V27_scale {c : K} (hc : c ≠ 0) (a x y z u v w : K) :
    V27 a x y z u v w ↔ V27 (c ^ 2 * a) (c * x) (c * y) (c * z) (c * u) (c * v) (c * w) := by
  unfold V27
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  constructor <;> rintro ⟨h1, h2, h3⟩
  · exact ⟨by linear_combination c ^ 2 * h1, by linear_combination c ^ 2 * h2,
      by linear_combination c ^ 2 * h3⟩
  · exact ⟨mul_left_cancel₀ hc2 (by linear_combination h1),
      mul_left_cancel₀ hc2 (by linear_combination h2),
      mul_left_cancel₀ hc2 (by linear_combination h3)⟩

/-- Lemma 3.1: scaling the triangle of VI.3 by `c ≠ 0` multiplies the given number by `c²`. With
`VI5_iff_VI3` this makes VI.3, VI.4 and VI.5 isomorphic over `ℚ̄`. -/
theorem VI3_scale {c : K} (hc : c ≠ 0) (a p b h u : K) :
    VI3 a p b h u ↔ VI3 (c ^ 2 * a) (c * p) (c * b) (c * h) (c * u) := by
  unfold VI3
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  constructor <;> rintro ⟨h1, h2⟩
  · exact ⟨by linear_combination c ^ 2 * h1, by linear_combination c ^ 2 * h2⟩
  · exact ⟨mul_left_cancel₀ hc2 (by linear_combination h1),
      mul_left_cancel₀ hc2 (by linear_combination h2)⟩

/-- Lemma 3.1: V.15 ≅ V.16 by scaling everything by `i`, `i² = -1`. -/
theorem V15_iff_V16 {i : K} (hi : i ^ 2 = -1) (x y z u v w : K) :
    V15 x y z u v w ↔ V16 (i * x) (i * y) (i * z) (i * u) (i * v) (i * w) := by
  unfold V15 V16
  have hi0 : i ≠ 0 := by rintro rfl; simp at hi
  constructor <;> rintro ⟨h1, h2, h3⟩
  · exact ⟨by linear_combination (-i) * h1 + (x + y + z) ^ 3 * i * hi - u ^ 3 * i * hi,
      by linear_combination (-i) * h2 + (x + y + z) ^ 3 * i * hi - v ^ 3 * i * hi,
      by linear_combination (-i) * h3 + (x + y + z) ^ 3 * i * hi - w ^ 3 * i * hi⟩
  · exact ⟨mul_left_cancel₀ (neg_ne_zero.2 hi0) (by
        linear_combination h1 - (x + y + z) ^ 3 * i * hi + u ^ 3 * i * hi),
      mul_left_cancel₀ (neg_ne_zero.2 hi0) (by
        linear_combination h2 - (x + y + z) ^ 3 * i * hi + v ^ 3 * i * hi),
      mul_left_cancel₀ (neg_ne_zero.2 hi0) (by
        linear_combination h3 - (x + y + z) ^ 3 * i * hi + w ^ 3 * i * hi)⟩

/-- Lemma 3.1: IV.22 ≅ IV.23 by scaling `x, y, z` by `i` and `u, v, w` by `d`, where `i² = -1`
and `d² = -i` (so `d` is a primitive 8th root of unity, as in the article's `t ↦ ζ₈ t`). -/
theorem IV22_iff_IV23 {i d : K} (hi : i ^ 2 = -1) (hd : d ^ 2 = -i) (x y z u v w : K) :
    IV22 x y z u v w ↔ IV23 (i * x) (i * y) (i * z) (d * u) (d * v) (d * w) := by
  unfold IV22 IV23
  have hi0 : i ≠ 0 := by rintro rfl; simp at hi
  constructor <;> rintro ⟨h1, h2, h3⟩
  · exact ⟨by linear_combination (-i) * h1 + x * y * z * i * hi - u ^ 2 * hd,
      by linear_combination (-i) * h2 + x * y * z * i * hi - v ^ 2 * hd,
      by linear_combination (-i) * h3 + x * y * z * i * hi - w ^ 2 * hd⟩
  · exact ⟨mul_left_cancel₀ (neg_ne_zero.2 hi0) (by
        linear_combination h1 - x * y * z * i * hi + u ^ 2 * hd),
      mul_left_cancel₀ (neg_ne_zero.2 hi0) (by
        linear_combination h2 - x * y * z * i * hi + v ^ 2 * hd),
      mul_left_cancel₀ (neg_ne_zero.2 hi0) (by
        linear_combination h3 - x * y * z * i * hi + w ^ 2 * hd)⟩

end Field

end Arithmetica
