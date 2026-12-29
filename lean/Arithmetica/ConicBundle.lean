import Arithmetica.Twists

/-!
# III.10, III.11, III.15, III.16 and IV.19 are rational (Lemma 3.2(c))

III.10 with given number `a` asks for `xy + a`, `yz + a`, `zx + a` squares; III.11 is the case
`-a`, IV.19 the case `a = 1`, and III.15, III.16 are the case `a = -1` after `x ↦ x ± 1`
(Lemma 3.1). The proof is that of `arithmetica-rationality-threefolds.typ`, Theorem 1:

* Forgetting the third number maps the threefold to the surface `xy + a = u²`, which is rational
  (`(x, u)` are coordinates, `y = (u² - a)/x`). Over a pair `(x, y, u)` the fibre is the conic
  `x v² - y w² = a(x - y)` in the `(v, w)`-plane, and then `z = (v² - a)/y`.
* The conic has the point `(v₀, w₀) = (-(u + y), -(u + x))`, which comes from Euler's third
  number `z = x + y + 2u` (`euler_third`).
* The lines `v = v₀ + σ`, `w = w₀ + λσ` through that point parametrize the conic.

So `(x, u, λ)` are rational coordinates on the threefold (`III10_ratParam`).

The theorem holds for every `a`, but the article assumes `a ≠ 0`: for `a = 0` the system implies
`(xyz)² = (uvw)²`, the variety is reducible, and the parametrization covers one component.
-/

namespace Arithmetica

variable {K : Type*} [Field K]

/-- Euler's third number (Heath's note to III.10): if `xy + a = u²`, then `z = x + y + 2u` makes
`yz + a = (u + y)²` and `zx + a = (u + x)²`. It holds over every commutative ring. -/
theorem euler_third {R : Type*} [CommRing R] {a x y u : R} (h : x * y + a = u ^ 2) :
    y * (x + y + 2 * u) + a = (u + y) ^ 2 ∧ (x + y + 2 * u) * x + a = (u + x) ^ 2 :=
  ⟨by linear_combination h, by linear_combination h⟩

namespace III10Param

/-- The second number `y = (u² - a)/x` of a pair. -/
def y0 (a x u : K) : K := (u ^ 2 - a) / x

/-- The quadratic coefficient `x - yλ²` of the conic along the line of slope `λ`. -/
def A (a x u l : K) : K := x - y0 a x u * l ^ 2

/-- Half the linear coefficient, `x v₀ - y λ w₀` with `v₀ = -(u + y)`, `w₀ = -(u + x)`. -/
def B (a x u l : K) : K := x * (-(u + y0 a x u)) - y0 a x u * l * (-(u + x))

/-- The parameter `σ = -2B/A` of the second intersection point of the line with the conic. -/
def σ (a x u l : K) : K := -2 * B a x u l / A a x u l

/-- The parametrization `(x, u, λ) ↦ (x, y, z, u, v, w)` of III.10 with given number `a`. -/
def toFun (a : K) : K × K × K → K × K × K × K × K × K
  | (x, u, l) =>
    (x, y0 a x u, ((-(u + y0 a x u) + σ a x u l) ^ 2 - a) / y0 a x u, u,
      -(u + y0 a x u) + σ a x u l, -(u + x) + l * σ a x u l)

/-- The inverse `(x, y, z, u, v, w) ↦ (x, u, (w - w₀)/(v - v₀))`. -/
def invFun : K × K × K × K × K × K → K × K × K
  | (x, y, _z, u, v, w) => (x, u, (w + u + x) / (v + u + y))

/-- The solutions of III.10. -/
def sol (a : K) : Set (K × K × K × K × K × K) := {(x, y, z, u, v, w) | III10 a x y z u v w}

/-- The parameters where the construction makes sense. -/
def dom (a : K) : Set (K × K × K) :=
  {(x, u, l) : K × K × K | x ≠ 0 ∧ u ^ 2 - a ≠ 0 ∧ A a x u l ≠ 0 ∧ B a x u l ≠ 0}

/-- The solutions with `x ≠ 0`, `y ≠ 0` and `(v, w) ≠ (v₀, w₀)`. -/
def cod₀ : Set (K × K × K × K × K × K) :=
  {(x, y, _z, u, v, _w) : K × K × K × K × K × K | x ≠ 0 ∧ y ≠ 0 ∧ v + u + y ≠ 0}

/-- The point of the line of slope `λ` with parameter `σ` lies on the conic
`x v² - y w² = a(x - y)` over the pair `(x, y, u)`. -/
theorem conic_eq {a x u l : K} (hx : x ≠ 0) (hA : A a x u l ≠ 0) :
    x * (-(u + y0 a x u) + σ a x u l) ^ 2 - y0 a x u * (-(u + x) + l * σ a x u l) ^ 2 =
      a * (x - y0 a x u) := by
  have hxy : x * y0 a x u = u ^ 2 - a := mul_div_cancel₀ _ hx
  have hσ : σ a x u l * A a x u l = -2 * B a x u l := div_mul_cancel₀ _ hA
  simp only [A, B] at hσ
  linear_combination (-(x - y0 a x u)) * hxy + σ a x u l * hσ

end III10Param

open III10Param in
/-- Lemma 3.2(c): III.10 with given number `a` is rational over every field of characteristic
not 2, with rational coordinates `(x, u, λ)`. With `-a` this is III.11, with `a = 1` IV.19. -/
theorem III10_ratParam (a : K) (h2 : (2 : K) ≠ 0) :
    IsRatParam (dom a) (sol a) (cod₀ ∩ invFun ⁻¹' dom a) (toFun a) invFun := by
  apply IsRatParam.of_inv
  · -- the parametrization lands on III.10
    rintro ⟨x, u, l⟩ ⟨hx, hu, hA, hB⟩
    have hy : y0 a x u ≠ 0 := div_ne_zero hu hx
    have hσ0 : σ a x u l ≠ 0 := div_ne_zero (mul_ne_zero (neg_ne_zero.2 h2) hB) hA
    have hc := conic_eq hx hA (l := l)
    refine ⟨⟨?_, ?_, ?_⟩, hx, hy, ?_⟩
    · simp only [y0]; field_simp; ring
    · field_simp; ring
    · field_simp
      linear_combination hc
    · ring_nf; exact hσ0
  · -- `invFun ∘ toFun = id`: `w - w₀ = λσ` and `v - v₀ = σ`
    rintro ⟨x, u, l⟩ ⟨hx, hu, hA, hB⟩
    have hσ0 : σ a x u l ≠ 0 := div_ne_zero (mul_ne_zero (neg_ne_zero.2 h2) hB) hA
    simp only [toFun, invFun, Prod.mk.injEq, true_and]
    rw [div_eq_iff (by ring_nf; exact hσ0)]
    ring
  · -- `toFun ∘ invFun = id` on the solutions
    rintro ⟨x, y, z, u, v, w⟩ ⟨h1, h2', h3⟩ ⟨hx, hy, hD⟩ ⟨-, -, hA, -⟩
    -- `y` is recovered
    have ey : y0 a x u = y := by
      unfold y0; rw [div_eq_iff hx]; linear_combination (-1) * h1
    simp only [invFun] at hA ⊢
    -- the slope `λ` of the line from `(v₀, w₀)` to `(v, w)`
    set l := (w + u + x) / (v + u + y) with hl
    have hsl : l * (v + u + y) = w + u + x := div_mul_cancel₀ _ hD
    -- the conic over the pair
    have hconic : x * v ^ 2 - y * w ^ 2 = a * (x - y) := by
      linear_combination (-x) * h2' + y * h3
    -- `σ' = v - v₀` satisfies `σ'(σ' A + 2B) = 0`, so `σ' = σ`
    have hkey : (v + u + y) * ((v + u + y) * A a x u l + 2 * B a x u l) = 0 := by
      simp only [A, B, ey]
      linear_combination hconic + (x - y) * h1 +
        (-y * (l * (v + u + y) + (w + u + x)) + 2 * y * (u + x)) * hsl
    have eσ : σ a x u l = v + u + y := by
      have h0 := (mul_eq_zero.1 hkey).resolve_left hD
      unfold σ; rw [div_eq_iff hA]; linear_combination (-1) * h0
    simp only [toFun, ey, eσ, Prod.mk.injEq, true_and]
    refine ⟨?_, ?_, ?_⟩
    · field_simp; linear_combination (-1) * h2'
    · ring
    · linear_combination hsl

/-- The translation `(x, y, z, u, v, w) ↦ (x + c, y + c, z + c, u, v, w)`. -/
def transl (c : K) : K × K × K × K × K × K → K × K × K × K × K × K
  | (x, y, z, u, v, w) => (x + c, y + c, z + c, u, v, w)

open III10Param in
/-- Lemma 3.2(c) and Lemma 3.1: III.15 is rational over every field of characteristic not 2: it is
III.10 with `a = -1` after `x ↦ x + 1`. -/
theorem III15_ratParam (h2 : (2 : K) ≠ 0) :
    IsRatParam (dom (K := K) (-1)) {(x, y, z, u, v, w) : K × K × K × K × K × K | III15 x y z u v w}
      (transl 1 ⁻¹' (cod₀ ∩ invFun ⁻¹' dom (-1))) (transl (-1) ∘ toFun (-1))
      (invFun ∘ transl 1) := by
  refine (III10_ratParam (-1) h2).comp_iso ?_ ?_ ?_
  · rintro ⟨x, y, z, u, v, w⟩; simp [transl]
  · rintro ⟨x, y, z, u, v, w⟩; simp [transl]
  · rintro ⟨x, y, z, u, v, w⟩
    simp only [transl, sol, Set.mem_ofPred_eq]
    rw [III15_iff_III10]; simp

open III10Param in
/-- Lemma 3.2(c) and Lemma 3.1: III.16 is rational over every field of characteristic not 2: it is
III.10 with `a = -1` after `x ↦ x - 1`. -/
theorem III16_ratParam (h2 : (2 : K) ≠ 0) :
    IsRatParam (dom (K := K) (-1)) {(x, y, z, u, v, w) : K × K × K × K × K × K | III16 x y z u v w}
      (transl (-1) ⁻¹' (cod₀ ∩ invFun ⁻¹' dom (-1))) (transl 1 ∘ toFun (-1))
      (invFun ∘ transl (-1)) := by
  refine (III10_ratParam (-1) h2).comp_iso ?_ ?_ ?_
  · rintro ⟨x, y, z, u, v, w⟩; simp [transl]
  · rintro ⟨x, y, z, u, v, w⟩; simp [transl]
  · rintro ⟨x, y, z, u, v, w⟩
    simp only [transl, sol, Set.mem_ofPred_eq]
    rw [III16_iff_III10]; simp [sub_eq_add_neg]

end Arithmetica
