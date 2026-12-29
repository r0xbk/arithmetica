import Arithmetica.Conic
import Arithmetica.EllipticRuled

/-!
# Small identities in the Conventions and the Computations

* Conventions: swapping the legs of a right triangle (`tri_swap`), and its perimeter
  (`tri_perim`).
* Computation 3.7 (V.3, V.4): `F(r, q) = (r² - a)(q² - a) + a`. The node at
  `(r, q, o) = (0, s, 0)`, `s² = a + 1` (`V3_node_point`); near it `u² - v² = F(r, q) - F(o, q)`
  is exactly `(r² - o²)(q² - a)` (`F3_sub`), with `q² - a = 1` at `q = s`; the article's
  elimination of `ε` (`V3_node_local`).
* Computation 3.15: the diagonal form of III.12 (`III12_diag`); for `X₂₄`, the quadric
  `Q₁ - Q₂` and the `P⁴`s `Λ_λ` (`X24_Q12`, `X24_Lambda`), the planes of the cone `Q₁ ∩ Λ_λ`
  (`X24_planes`), and the degenerate conic `A = (p + λq)²/4` over `μ = (1 + λ)/2`
  (`X24_degenerate`).
* Computation 3.13 (IV.20): the two fibrations (`IV20_x1sq`, `IV20_Dm`, `IV20_fibre`,
  `IV20_V3`) and the linearization `z = (x - i)/(x + i)` (`IV20_lin`).
* Computation 3.14 (V.5): the coordinates `P = xy/z`, `Q = yz/x`, `R = zx/y` (`V5_PQR`).
-/

namespace Arithmetica

variable {K : Type*} [Field K]

/-! ## Conventions: right triangles -/

/-- Conventions: swapping the legs is `(k, t) ↦ (k(t - 1)²/2, (t + 1)/(t - 1))`. -/
theorem tri_swap {k t : K} (h2 : (2 : K) ≠ 0) (ht : t - 1 ≠ 0) :
    tri (k * (t - 1) ^ 2 / 2) ((t + 1) / (t - 1)) =
      ((tri k t).2.1, (tri k t).1, (tri k t).2.2) := by
  simp only [tri, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- Conventions: the perimeter is `P = 2kt(t + 1)`. -/
theorem tri_perim (k t : K) :
    (tri k t).1 + (tri k t).2.1 + (tri k t).2.2 = 2 * k * t * (t + 1) := by
  simp only [tri]; ring

/-! ## Computation 3.7: the nodes of V.3 -/

/-- `F(r, q) = (r² - a)(q² - a) + a`: V.3 is `u² = F(r, q)`, `v² = F(q, o)`, `w² = F(o, r)`
after `x = r² - a` etc. -/
def F3 (a r q : K) : K := (r ^ 2 - a) * (q ^ 2 - a) + a

/-- Computation 3.7: with `x = r² - a`, `y = q² - a`: `x + a = r²` and `xy + a = F(r, q)`. -/
theorem V3_subst (a r q : K) :
    (r ^ 2 - a) + a = r ^ 2 ∧ (r ^ 2 - a) * (q ^ 2 - a) + a = F3 a r q :=
  ⟨by ring, rfl⟩

/-- `F` is symmetric. -/
theorem F3_symm (a r q : K) : F3 a r q = F3 a q r := by unfold F3; ring

/-- Computation 3.7: `F(r, q) - F(o, q) = (r² - o²)(q² - a)`. So near a point with `u = v = 0`
the cover is `u² - v² = (r² - o²)(q² - a)`, and where `q² - a ≠ 0` this is a node. -/
theorem F3_sub (a r o q : K) : F3 a r q - F3 a o q = (r ^ 2 - o ^ 2) * (q ^ 2 - a) := by
  unfold F3; ring

/-- Computation 3.7: at `(r, q, o) = (0, s, 0)` with `s² = a + 1` both `u² = F(r, q)` and
`v² = F(q, o)` vanish, and `q² - a = 1` there. -/
theorem V3_node_point {a s : K} (hs : s ^ 2 = a + 1) :
    F3 a 0 s = 0 ∧ F3 a s 0 = 0 ∧ s ^ 2 - a = 1 := by
  unfold F3
  exact ⟨by linear_combination (-a) * hs, by linear_combination (-a) * hs,
    by linear_combination hs⟩

/-- Computation 3.7: eliminating `ε` from `u² = r² - cε`, `v² = o² - cε` gives
`u² - r² = v² - o²`. -/
theorem V3_node_local {c ε r o u v : K} (hu : u ^ 2 = r ^ 2 - c * ε) (hv : v ^ 2 = o ^ 2 - c * ε) :
    u ^ 2 - r ^ 2 = v ^ 2 - o ^ 2 := by
  linear_combination hu - hv

/-! ## Computation 3.15: III.12 and `X₂₄` -/

/-- Computation 3.15: in `A = x + y + z + t`, `B = x + y - z - t`, `C = x - y + z - t`,
`D = x - y - z + t` the quadrics of III.12 are diagonal. -/
theorem III12_diag (x y z t : K) :
    8 * (x * y + z * t) =
        (x + y + z + t) ^ 2 + (x + y - z - t) ^ 2 - (x - y + z - t) ^ 2 - (x - y - z + t) ^ 2 ∧
      8 * (x * z + y * t) =
        (x + y + z + t) ^ 2 - (x + y - z - t) ^ 2 + (x - y + z - t) ^ 2 - (x - y - z + t) ^ 2 ∧
      8 * (x * t + y * z) =
        (x + y + z + t) ^ 2 - (x + y - z - t) ^ 2 - (x - y + z - t) ^ 2 + (x - y - z + t) ^ 2 :=
  ⟨by ring, by ring, by ring⟩

/-- Computation 3.15: for V.27 with `a = 1`, `Q₁ - Q₂ = (x - z)(x + z) - (u - v)(u + v)`. -/
theorem X24_Q12 (x y z t u v : K) :
    (x ^ 2 + y ^ 2 + t ^ 2 - u ^ 2) - (y ^ 2 + z ^ 2 + t ^ 2 - v ^ 2) =
      (x - z) * (x + z) - (u - v) * (u + v) := by
  ring

/-- Computation 3.15: the coordinates `(p, q, y, t, w)` on `Λ_λ`:
`x = (p + λq)/2`, `z = (p - λq)/2`, `u = (λp + q)/2`, `v = (λp - q)/2`. These satisfy the equations
of `Λ_λ`, and there `Q₁ = c(p² - q²) + y² + t²` with `c = (1 - λ²)/4`, `Q₁ = Q₂`, and
`Q₃ = (p² + λ²q²)/2 + t² - w²`. -/
theorem X24_Lambda (h2 : (2 : K) ≠ 0) (l p q y t w : K) :
    (p + l * q) / 2 - (p - l * q) / 2 = l * ((l * p + q) / 2 - (l * p - q) / 2) ∧
      l * ((p + l * q) / 2 + (p - l * q) / 2) = (l * p + q) / 2 + (l * p - q) / 2 ∧
      ((p + l * q) / 2) ^ 2 + y ^ 2 + t ^ 2 - ((l * p + q) / 2) ^ 2 =
        (1 - l ^ 2) / 4 * (p ^ 2 - q ^ 2) + y ^ 2 + t ^ 2 ∧
      y ^ 2 + ((p - l * q) / 2) ^ 2 + t ^ 2 - ((l * p - q) / 2) ^ 2 =
        (1 - l ^ 2) / 4 * (p ^ 2 - q ^ 2) + y ^ 2 + t ^ 2 ∧
      ((p - l * q) / 2) ^ 2 + ((p + l * q) / 2) ^ 2 + t ^ 2 - w ^ 2 =
        (p ^ 2 + l ^ 2 * q ^ 2) / 2 + t ^ 2 - w ^ 2 := by
  have h4 := four_ne_zero_of_two h2
  refine ⟨by ring, by ring, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- Computation 3.15: the planes `y + it = μ(p - q)`, `μ(y - it) = -c(p + q)` (`μ ≠ 0`) lie on
the cone `Q₁ = c(p² - q²) + y² + t² = 0`. -/
theorem X24_planes {i c μ p q y t : K} (hi : i ^ 2 = -1) (hμ : μ ≠ 0)
    (h₁ : y + i * t = μ * (p - q)) (h₂ : μ * (y - i * t) = -c * (p + q)) :
    c * (p ^ 2 - q ^ 2) + y ^ 2 + t ^ 2 = 0 := by
  apply mul_left_cancel₀ hμ
  linear_combination μ * (y - i * t) * h₁ + μ * (p - q) * h₂ + μ * t ^ 2 * hi

/-- Computation 3.15: over `μ = (1 + λ)/2` (with `c = (1 - λ²)/4`) the conic
`w² = (p² + λ²q²)/2 + t²` of the conic bundle on `S_λ` is `w² = (p + λq)²/4`, a pair of lines.
Stated with the denominators cleared: `2(p² + λ²q²) + 4t² = (p + λq)²`. -/
theorem X24_degenerate {i l c μ p q y t : K} (hi : i ^ 2 = -1) (h2 : (2 : K) ≠ 0)
    (hl : 1 + l ≠ 0) (hμ : 2 * μ = 1 + l) (hc : 4 * c = 1 - l ^ 2)
    (h₁ : y + i * t = μ * (p - q)) (h₂ : μ * (y - i * t) = -c * (p + q)) :
    2 * (p ^ 2 + l ^ 2 * q ^ 2) + 4 * t ^ 2 = (p + l * q) ^ 2 := by
  -- `2it = p - λq` on the plane
  have e : 2 * (1 + l) * (2 * i * t) = 2 * (1 + l) * (p - l * q) := by
    linear_combination 4 * μ * h₁ - 4 * h₂ - (4 * i * t - (p - q) * (2 * μ + 1 + l)) * hμ +
      (p + q) * hc
  have h2it := mul_left_cancel₀ (mul_ne_zero h2 hl) e
  linear_combination (-(p - l * q + 2 * i * t)) * h2it + 4 * t ^ 2 * hi

/-! ## Computation 3.13: IV.20 -/

/-- Computation 3.13: `x₁² = (x₁x₂)(x₁x₃)(x₁x₄)/m` with `m = x₁x₂x₃x₄`. -/
theorem IV20_x1sq {x₁ x₂ x₃ x₄ : K} (h : x₁ * x₂ * x₃ * x₄ ≠ 0) :
    x₁ ^ 2 = x₁ * x₂ * (x₁ * x₃) * (x₁ * x₄) / (x₁ * x₂ * x₃ * x₄) := by
  rw [eq_div_iff h]; ring

/-- Computation 3.13: the pairing `(x₁x₂, x₃x₄)` gives a point `(t₁₂, t₃₄)` of
`D_m : (x² - 1)(y² - 1) = m`. -/
theorem IV20_Dm {x₁ x₂ x₃ x₄ t₁₂ t₃₄ : K} (h₁₂ : x₁ * x₂ + 1 = t₁₂ ^ 2)
    (h₃₄ : x₃ * x₄ + 1 = t₃₄ ^ 2) : (t₁₂ ^ 2 - 1) * (t₃₄ ^ 2 - 1) = x₁ * x₂ * x₃ * x₄ := by
  rw [← h₁₂, ← h₃₄]; ring

/-- Computation 3.13: fixing `x₁ = a` and writing `x_j = (s_j² - 1)/a`: `x₁x_j + 1 = s_j²` and
`a²(x_jx_k + 1) = (s_j² - 1)(s_k² - 1) + a²`. -/
theorem IV20_fibre {a : K} (ha : a ≠ 0) (s₁ s₂ : K) :
    a * ((s₁ ^ 2 - 1) / a) + 1 = s₁ ^ 2 ∧
      a ^ 2 * ((s₁ ^ 2 - 1) / a * ((s₂ ^ 2 - 1) / a) + 1) =
        (s₁ ^ 2 - 1) * (s₂ ^ 2 - 1) + a ^ 2 := by
  constructor
  · field_simp; ring
  · field_simp

/-- Computation 3.13: after `s ↦ s/√A` (`s = aS`), the condition is V.3 with parameter
`A = 1/a²`: `((aS)² - 1)((aT)² - 1) + a² = a⁴ F_A(S, T)`. -/
theorem IV20_V3 {a : K} (ha : a ≠ 0) (S T : K) :
    ((a * S) ^ 2 - 1) * ((a * T) ^ 2 - 1) + a ^ 2 = a ^ 4 * F3 (1 / a ^ 2) S T := by
  unfold F3; field_simp

/-- Computation 3.13: in the coordinate `z = (x - i)/(x + i)`, i.e. `x = i(1 + z)/(1 - z)`,
`x_i x_j + 1 = -2(z_i + z_j)/((1 - z_i)(1 - z_j))`. -/
theorem IV20_lin {i z w : K} (hi : i ^ 2 = -1) (hz : 1 - z ≠ 0) (hw : 1 - w ≠ 0) :
    i * (1 + z) / (1 - z) * (i * (1 + w) / (1 - w)) + 1 = -2 * (z + w) / ((1 - z) * (1 - w)) := by
  rw [div_mul_div_comm, div_add_one (mul_ne_zero hz hw)]
  congr 1
  linear_combination (1 + z) * (1 + w) * hi

/-- Computation 3.13: `z = (x - i)/(x + i)` inverts `x = i(1 + z)/(1 - z)`. -/
theorem IV20_lin_inv {i z : K} (hi : i ^ 2 = -1) (h2 : (2 : K) ≠ 0) (hz : 1 - z ≠ 0) :
    (i * (1 + z) / (1 - z) - i) / (i * (1 + z) / (1 - z) + i) = z := by
  have hi0 : i ≠ 0 := by rintro rfl; norm_num at hi
  have hd : i * (1 + z) / (1 - z) + i = 2 * i / (1 - z) := by field_simp; ring
  rw [hd, div_eq_iff (div_ne_zero (mul_ne_zero h2 hi0) hz)]
  field_simp
  ring

/-! ## Computation 3.14: V.5 -/

/-- Computation 3.14: with `P = xy/z`, `Q = yz/x`, `R = zx/y`: `PQ = y²`, `QR = z²`, `RP = x²`,
`x = Pz/y`, so `K(x, y, z) = K(P, Q, R)(√(PQ), √(QR))`; and `x²y² + z² = z²(P² + 1)`,
`x²y² + x² + y² = x²y²(PQR + Q + R)/(PQR)`. -/
theorem V5_PQR {x y z : K} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    x * y / z * (y * z / x) = y ^ 2 ∧ y * z / x * (z * x / y) = z ^ 2 ∧
      z * x / y * (x * y / z) = x ^ 2 ∧ x = x * y / z * z / y ∧
      x ^ 2 * y ^ 2 + z ^ 2 = z ^ 2 * ((x * y / z) ^ 2 + 1) ∧
      x ^ 2 * y ^ 2 + x ^ 2 + y ^ 2 =
        x ^ 2 * y ^ 2 * (x * y / z * (y * z / x) * (z * x / y) + y * z / x + z * x / y) /
          (x * y / z * (y * z / x) * (z * x / y)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp
  ring

end Arithmetica
