import Arithmetica.Problems

/-!
# III.12 ≅ V.27 (Computation 3.15, Lemma 3.1)

III.12, III.13, V.27 and V.28 are one variety `X₂₄` over `ℚ̄`. The article argues through the
seven associated points of the two nets of diagonal quadrics, which form a complete quadrangle with
its diagonal points in both cases. This file gives the isomorphism explicitly.

In `A = x + y + z + t`, `B = x + y - z - t`, `C = x - y + z - t`, `D = x - y - z + t` the
quadrics of III.12 are diagonal (`III12_diag` in `Identities.lean`). The quadrangle vertices
`A, B, C, D` of III.12 correspond to the vertices `t, u, v, w` of V.27, and the diagonal points
`u, v, w` to `z, y, x`. The matching projectivity of the nets is
`½[[0, 1, 1], [1, 1, 0], [1, 0, 1]]`, and matching the scalings needs `√a` and `i`. The result is
the linear map (`isoX24`)

  `(x', y', z', t', u', v', w') = (-2iw, -2iv, -2iu, A/r, B, C, D)`,  `r² = a`, `i² = -1`,

which takes the quadrics of V.27 to `4(Q₂ + Q₃)`, `4(Q₁ + Q₂)`, `4(Q₁ + Q₃)` (`isoX24_quadrics`).
`III12_iso_V27`: over every field of characteristic not 2 containing such `i` and `r` (so over `ℚ̄`
for every `a ≠ 0`), it is a linear bijection of `K⁷` (`isoX24_add`, `isoX24_smul`, inverse
`isoX24inv`) mapping the projective closure of III.12 (`III12cone`) onto that of V.27
(`V27cone a`); `III12_iff_cone`, `V27_iff_cone` identify the affine charts `t = 1` with the systems.
With the twists of Lemma 3.1 (`III12_iff_III13`, `V27_scale`) this covers III.13 and V.28.

The finite part of the article's argument is checked too: each set of seven points has exactly six
collinear triples, with the stated incidences (`collinear_III12`, `collinear_V27`).
-/

namespace Arithmetica

variable {K : Type*} [Field K]

/-- The projective closure of III.12 in `ℙ⁶`: `xy + zt = u²`, `yz + xt = v²`, `zx + yt = w²`,
coordinates `(x, y, z, t, u, v, w)`. -/
def III12cone : Set (K × K × K × K × K × K × K) :=
  {(x, y, z, t, u, v, w) | x * y + z * t = u ^ 2 ∧ y * z + x * t = v ^ 2 ∧ z * x + y * t = w ^ 2}

/-- The projective closure of V.27 in `ℙ⁶`: `x² + y² + at² = u²`, `y² + z² + at² = v²`,
`z² + x² + at² = w²`. -/
def V27cone (a : K) : Set (K × K × K × K × K × K × K) :=
  {(x, y, z, t, u, v, w) | x ^ 2 + y ^ 2 + a * t ^ 2 = u ^ 2 ∧ y ^ 2 + z ^ 2 + a * t ^ 2 = v ^ 2 ∧
    z ^ 2 + x ^ 2 + a * t ^ 2 = w ^ 2}

/-- III.12 is the affine chart `t = 1` of `III12cone`. -/
theorem III12_iff_cone (x y z u v w : K) :
    III12 x y z u v w ↔ (x, y, z, 1, u, v, w) ∈ III12cone := by
  simp only [III12, III12cone, Set.mem_ofPred_eq, mul_one]

/-- V.27 is the affine chart `t = 1` of `V27cone a`. -/
theorem V27_iff_cone (a x y z u v w : K) :
    V27 a x y z u v w ↔ (x, y, z, 1, u, v, w) ∈ V27cone a := by
  simp only [V27, V27cone, Set.mem_ofPred_eq, one_pow, mul_one]

/-- The isomorphism `III12cone → V27cone a`, for `i² = -1` and `r² = a`: with
`A = x + y + z + t`, `B = x + y - z - t`, `C = x - y + z - t`, `D = x - y - z + t`, it is
`(x', y', z', t', u', v', w') = (-2iw, -2iv, -2iu, A/r, B, C, D)`. -/
def isoX24 (i r : K) : K × K × K × K × K × K × K → K × K × K × K × K × K × K
  | (x, y, z, t, u, v, w) =>
    (-2 * i * w, -2 * i * v, -2 * i * u, (x + y + z + t) / r, x + y - z - t, x - y + z - t,
      x - y - z + t)

/-- The inverse of `isoX24 i r`: `A = rt'`, `B = u'`, `C = v'`, `D = w'`, `u = iz'/2`,
`v = iy'/2`, `w = ix'/2`, and `x = (A + B + C + D)/4` etc. -/
def isoX24inv (i r : K) : K × K × K × K × K × K × K → K × K × K × K × K × K × K
  | (x', y', z', t', u', v', w') =>
    ((r * t' + u' + v' + w') / 4, (r * t' + u' - v' - w') / 4, (r * t' - u' + v' - w') / 4,
      (r * t' - u' - v' + w') / 4, i * z' / 2, i * y' / 2, i * x' / 2)

/-- `isoX24 i r` is additive. -/
theorem isoX24_add (i r : K) (p q : K × K × K × K × K × K × K) :
    isoX24 i r (p + q) = isoX24 i r p + isoX24 i r q := by
  obtain ⟨x, y, z, t, u, v, w⟩ := p
  obtain ⟨x', y', z', t', u', v', w'⟩ := q
  simp only [isoX24, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- `isoX24 i r` is homogeneous: with `isoX24_add`, it is a linear map. -/
theorem isoX24_smul (i r c : K) (p : K × K × K × K × K × K × K) :
    isoX24 i r (c • p) = c • isoX24 i r p := by
  obtain ⟨x, y, z, t, u, v, w⟩ := p
  simp only [isoX24, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- The quadrics of V.27 at `isoX24 i r p` are combinations of those of III.12 at `p`:
`Q'₁ = 4(Q₂ + Q₃)`, `Q'₂ = 4(Q₁ + Q₂)`, `Q'₃ = 4(Q₁ + Q₃)`, where `Q₁ = xy + zt - u²` etc. -/
theorem isoX24_quadrics {i r a : K} (hi : i ^ 2 = -1) (hr : r ^ 2 = a) (hr0 : r ≠ 0)
    (x y z t u v w : K) :
    let q := isoX24 i r (x, y, z, t, u, v, w)
    let Q₁ := x * y + z * t - u ^ 2
    let Q₂ := y * z + x * t - v ^ 2
    let Q₃ := z * x + y * t - w ^ 2
    q.1 ^ 2 + q.2.1 ^ 2 + a * q.2.2.2.1 ^ 2 - q.2.2.2.2.1 ^ 2 = 4 * (Q₂ + Q₃) ∧
      q.2.1 ^ 2 + q.2.2.1 ^ 2 + a * q.2.2.2.1 ^ 2 - q.2.2.2.2.2.1 ^ 2 = 4 * (Q₁ + Q₂) ∧
      q.2.2.1 ^ 2 + q.1 ^ 2 + a * q.2.2.2.1 ^ 2 - q.2.2.2.2.2.2 ^ 2 = 4 * (Q₁ + Q₃) := by
  simp only [isoX24]
  have ha : a * ((x + y + z + t) / r) ^ 2 = (x + y + z + t) ^ 2 := by
    rw [← hr]; field_simp
  refine ⟨?_, ?_, ?_⟩
  · linear_combination ha + (4 * w ^ 2 + 4 * v ^ 2) * hi
  · linear_combination ha + (4 * v ^ 2 + 4 * u ^ 2) * hi
  · linear_combination ha + (4 * u ^ 2 + 4 * w ^ 2) * hi

/-- Computation 3.15 and Lemma 3.1: III.12 ≅ V.27 over every field of characteristic not 2
containing `i` and `r` with `i² = -1`, `r² = a ≠ 0` (so over `ℚ̄` for every `a ≠ 0`, and with
`a ↦ -a` for V.28). `isoX24 i r` is a linear bijection of `K⁷` with inverse `isoX24inv i r`, and
it maps the projective closure of III.12 onto that of V.27. -/
theorem III12_iso_V27 {i r a : K} (h2 : (2 : K) ≠ 0) (hi : i ^ 2 = -1) (hr : r ^ 2 = a)
    (hr0 : r ≠ 0) :
    (∀ p, isoX24inv i r (isoX24 i r p) = p) ∧ (∀ q, isoX24 i r (isoX24inv i r q) = q) ∧
      ∀ p, isoX24 i r p ∈ V27cone a ↔ p ∈ III12cone := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, y, z, t, u, v, w⟩
    simp only [isoX24, isoX24inv, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · field_simp; ring
    · field_simp; ring
    · field_simp; ring
    · field_simp; ring
    · field_simp; linear_combination (-u) * hi
    · field_simp; linear_combination (-v) * hi
    · field_simp; linear_combination (-w) * hi
  · rintro ⟨x, y, z, t, u, v, w⟩
    simp only [isoX24, isoX24inv, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · field_simp; linear_combination (-x) * hi
    · field_simp; linear_combination (-y) * hi
    · field_simp; linear_combination (-z) * hi
    · field_simp; ring
    · field_simp; ring
    · field_simp; ring
    · field_simp; ring
  · rintro ⟨x, y, z, t, u, v, w⟩
    obtain ⟨e1, e2, e3⟩ := isoX24_quadrics hi hr hr0 x y z t u v w
    simp only [isoX24] at e1 e2 e3
    simp only [V27cone, III12cone, Set.mem_ofPred_eq, isoX24]
    constructor
    · rintro ⟨h1, h2', h3⟩
      have q1 : 4 * ((y * z + x * t - v ^ 2) + (z * x + y * t - w ^ 2)) = 0 := by
        rw [← e1]; linear_combination h1
      have q2 : 4 * ((x * y + z * t - u ^ 2) + (y * z + x * t - v ^ 2)) = 0 := by
        rw [← e2]; linear_combination h2'
      have q3 : 4 * ((x * y + z * t - u ^ 2) + (z * x + y * t - w ^ 2)) = 0 := by
        rw [← e3]; linear_combination h3
      have p1 := (mul_eq_zero.1 q1).resolve_left h4
      have p2 := (mul_eq_zero.1 q2).resolve_left h4
      have p3 := (mul_eq_zero.1 q3).resolve_left h4
      refine ⟨?_, ?_, ?_⟩
      · apply mul_left_cancel₀ h2; linear_combination p2 + p3 - p1
      · apply mul_left_cancel₀ h2; linear_combination p1 + p2 - p3
      · apply mul_left_cancel₀ h2; linear_combination p1 + p3 - p2
    · rintro ⟨h1, h2', h3⟩
      refine ⟨?_, ?_, ?_⟩
      · linear_combination e1 + 4 * h2' + 4 * h3
      · linear_combination e2 + 4 * h1 + 4 * h2'
      · linear_combination e3 + 4 * h1 + 4 * h3


/-! ## The seven associated points (the argument of the article) -/

/-- The determinant of three points of `ℤ³`. -/
def det3 (p q r : ℤ × ℤ × ℤ) : ℤ :=
  p.1 * (q.2.1 * r.2.2 - q.2.2 * r.2.1) - p.2.1 * (q.1 * r.2.2 - q.2.2 * r.1) +
    p.2.2 * (q.1 * r.2.1 - q.2.1 * r.1)

/-- The collinear triples `{j < k < l}` of seven points of `ℙ²`. -/
def collinearTriples (P : Fin 7 → ℤ × ℤ × ℤ) : Finset (Fin 7 × Fin 7 × Fin 7) :=
  Finset.univ.filter fun s => s.1 < s.2.1 ∧ s.2.1 < s.2.2 ∧ det3 (P s.1) (P s.2.1) (P s.2.2) = 0

/-- The associated points of III.12 in the diagonal coordinates `A, B, C, D, u, v, w`: the columns
`(a₁ⱼ : a₂ⱼ : a₃ⱼ)` of `8Q₁ = A² + B² - C² - D² - 8u²`, `8Q₂ = A² - B² - C² + D² - 8v²`,
`8Q₃ = A² - B² + C² - D² - 8w²` (the last three scaled by `-1/8`). -/
def pointsIII12 : Fin 7 → ℤ × ℤ × ℤ :=
  ![(1, 1, 1), (1, -1, -1), (-1, -1, 1), (-1, 1, -1), (1, 0, 0), (0, 1, 0), (0, 0, 1)]

/-- The associated points of V.27 in the coordinates `x, y, z, t, u, v, w` (the point of `t`,
`(a : a : a)`, scaled to `(1 : 1 : 1)` for `a ≠ 0`; those of `u, v, w` by `-1`). -/
def pointsV27 : Fin 7 → ℤ × ℤ × ℤ :=
  ![(1, 0, 1), (1, 1, 0), (0, 1, 1), (1, 1, 1), (1, 0, 0), (0, 1, 0), (0, 0, 1)]

/-- Computation 3.15: the seven points of III.12 have exactly six collinear triples. `A, B, C, D`
(`0, 1, 2, 3`) lie on three each, `u, v, w` (`4, 5, 6`) on two: the vertices and the diagonal
points of a complete quadrangle. -/
theorem collinear_III12 : collinearTriples pointsIII12 =
    {(0, 1, 4), (2, 3, 4), (0, 3, 5), (1, 2, 5), (0, 2, 6), (1, 3, 6)} := by
  decide

/-- Computation 3.15: the seven points of V.27 have exactly six collinear triples, with
`t, u, v, w` (`3, 4, 5, 6`) the vertices and `x, y, z` (`0, 1, 2`) the diagonal points. -/
theorem collinear_V27 : collinearTriples pointsV27 =
    {(0, 3, 5), (0, 4, 6), (1, 3, 6), (1, 4, 5), (2, 3, 4), (2, 5, 6)} := by
  decide

end Arithmetica
