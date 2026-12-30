import Arithmetica.Basic
import Arithmetica.Fano
import Arithmetica.Twists
import Arithmetica.X24

/-!
# X₂₄ is rational (Computation 3.15, plan item 14)

Take V.27 with `a = 1` in `ℙ⁶`: `Q₁ = x² + y² + t² - u²`, `Q₂ = y² + z² + t² - v²`,
`Q₃ = z² + x² + t² - w²`. The article fibres `X₂₄` over `ℙ¹_λ` by the `ℙ⁴`s
`Λ_λ = {x - z = λ(u - v), λ(x + z) = u + v}` of `Q₁ - Q₂`, into quartic del Pezzo surfaces
`S_λ = Λ_λ ∩ Q₁ ∩ Q₃`. Over `μ = (1 + λ)/2`, its conic bundle on `S_λ` has a fibre that splits into
two lines over `K(λ)`. One of them is `ℓ_λ = Λ_λ ∩ Γ` with `Γ = {z = it, w = x, v = y}`, and
projection from a line of a quartic del Pezzo surface is birational onto `ℙ²`. So `X₂₄` is
birational to `ℙ¹ × ℙ²` by

  `(x : y : z : t : u : v : w) ↦ ((x - z : u - v), (z - it : w - x : v - y))`,

over every field of characteristic not 2 containing `i`, with no del Pezzo surface of degree 5.
In the chart `(λ, 1, m, n)` this is `proj`. The inverse `pt`: on the plane `Π` through `ℓ_λ` in the
direction `(1 : m : n)`, with coordinates `(p, q, s)` (`lin`), the quadrics are `Q₁ = Q₂ = s (c₁·v)`
and `Q₃ = s (c₃·v)` (`lin_quads`), so the third point of `X₂₄` on `Π` is `(p, q, s) = c₁ × c₃`. A
point of `X₂₄` with `s ≠ 0` has `v ⊥ c₁, c₃`, so `v × (c₁ × c₃) = 0`, and by Binet–Cauchy it is a
multiple of `pt (proj X)` (`pt_proj`).

`chart_ratParam` turns this into rational parametrizations of the affine chart `t = 1` of any
variety that a linear isomorphism takes to this model: `V27_ratParam` (scale `t` by `√a`),
`III12_ratParam` (`isoX24 i 1` of `X24.lean`) and `III13_ratParam` (Lemma 3.1).
-/

namespace Arithmetica

variable {K : Type*} [Field K]

namespace X24Rat

/-! ### Dot and cross product -/

/-- The dot product on `K³`. -/
def dot (a b : K × K × K) : K := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

/-- The cross product on `K³`. -/
def cross (a b : K × K × K) : K × K × K :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1, a.2.2 * b.1 - a.1 * b.2.2, a.1 * b.2.1 - a.2.1 * b.1)

/-- `a × b` is orthogonal to `a` and to `b`. -/
theorem dot_cross (a b : K × K × K) : dot a (cross a b) = 0 ∧ dot b (cross a b) = 0 := by
  simp only [dot, cross]; constructor <;> ring

/-- `v × (a × b) = (v·b) a - (v·a) b`: it vanishes if `v` is orthogonal to `a` and `b`. -/
theorem cross_cross_eq_zero {a b v : K × K × K} (ha : dot a v = 0) (hb : dot b v = 0) :
    cross v (cross a b) = 0 := by
  obtain ⟨a₁, a₂, a₃⟩ := a
  obtain ⟨b₁, b₂, b₃⟩ := b
  obtain ⟨v₁, v₂, v₃⟩ := v
  simp only [dot, cross] at ha hb ⊢
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Prod.fst_zero, Prod.snd_zero]
  · linear_combination a₁ * hb - b₁ * ha
  · linear_combination a₂ * hb - b₂ * ha
  · linear_combination a₃ * hb - b₃ * ha

/-- Binet–Cauchy: if `v × w = 0`, then `(e·v)(f·w) = (f·v)(e·w)` for all `e`, `f`. -/
theorem dot_mul_comm_of_cross {v w : K × K × K} (h : cross v w = 0) (e f : K × K × K) :
    dot e v * dot f w = dot f v * dot e w := by
  obtain ⟨v₁, v₂, v₃⟩ := v
  obtain ⟨w₁, w₂, w₃⟩ := w
  obtain ⟨e₁, e₂, e₃⟩ := e
  obtain ⟨f₁, f₂, f₃⟩ := f
  simp only [cross, Prod.mk_eq_zero] at h
  obtain ⟨h₁, h₂, h₃⟩ := h
  simp only [dot]
  linear_combination (e₂ * f₃ - e₃ * f₂) * h₁ + (e₃ * f₁ - e₁ * f₃) * h₂ +
    (e₁ * f₂ - e₂ * f₁) * h₃

/-! ### The model: V.27 with `a = 1` -/

/-- The quadrics `(Q₁, Q₂, Q₃)` of V.27 with `a = 1` at `(x, y, z, t, u, v, w)`. -/
def quads : K × K × K × K × K × K × K → K × K × K
  | (x, y, z, t, u, v, w) =>
    (x ^ 2 + y ^ 2 + t ^ 2 - u ^ 2, y ^ 2 + z ^ 2 + t ^ 2 - v ^ 2, z ^ 2 + x ^ 2 + t ^ 2 - w ^ 2)

/-- The projective closure of V.27 with `a = 1` is the zero set of `quads`. -/
theorem mem_V27cone_one (X : K × K × K × K × K × K × K) : X ∈ V27cone 1 ↔ quads X = 0 := by
  obtain ⟨x, y, z, t, u, v, w⟩ := X
  simp only [V27cone, quads, Set.mem_ofPred_eq, one_mul, Prod.mk_eq_zero, sub_eq_zero]

/-- The quadrics are homogeneous of degree 2. -/
theorem quads_smul (c : K) (X : K × K × K × K × K × K × K) : quads (c • X) = c ^ 2 • quads X := by
  obtain ⟨x, y, z, t, u, v, w⟩ := X
  simp only [quads, Prod.smul_mk, smul_eq_mul]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring

/-! ### The plane through `ℓ_λ` -/

/-- `Q₁` and `Q₂` on the plane `Π`, divided by `s`: the coefficients of `(p, q, s)`. -/
def c₁ (l n : K) : K × K × K := (2 - 2 * n * l, 2 * n - 2 * l, n ^ 2 - 1)

/-- `Q₃` on the plane `Π`, divided by `s`: the coefficients of `(p, q, s)`. -/
def c₃ (l m : K) : K × K × K := (2 - 2 * m, -2 * l * (m + 1), -(m ^ 2 + 1))

/-- The point with coordinates `v = (p, q, s)` on the plane `Π` through the line `ℓ_λ` in the
direction `(1 : m : n)`: `x = p + λq`, `z = p - λq`, `u = λp + q`, `v = λp - q` (so the point lies
on `Λ_λ`), and `z - it = s`, `w - x = ms`, `v - y = ns`. -/
def lin (i l m n : K) (v : K × K × K) : K × K × K × K × K × K × K :=
  (dot (1, l, 0) v, dot (l, -1, -n) v, dot (1, -l, 0) v, dot (-i, i * l, i) v, dot (l, 1, 0) v,
    dot (l, -1, 0) v, dot (1, l, m) v)

/-- On `Π`, `Q₁ = Q₂ = s (c₁·v)` and `Q₃ = s (c₃·v)`: the line `s = 0`, which is `ℓ_λ`, lies on
all three quadrics. -/
theorem lin_quads {i : K} (hi : i ^ 2 = -1) (l m n : K) (v : K × K × K) :
    quads (lin i l m n v) = (v.2.2 * dot (c₁ l n) v, v.2.2 * dot (c₁ l n) v,
      v.2.2 * dot (c₃ l m) v) := by
  obtain ⟨p, q, s⟩ := v
  simp only [lin, quads, dot, c₁, c₃]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only
  · linear_combination (s - p + l * q) ^ 2 * hi
  · linear_combination (s - p + l * q) ^ 2 * hi
  · linear_combination (s - p + l * q) ^ 2 * hi

/-- If `v × w = 0` and `f·v = c ≠ 0`, the points of `Π` with coordinates `w` and `v` are
proportional: `lin w = ((f·w)/c) • lin v`, where `f` gives the coordinate `t`. -/
theorem lin_prop {i l m n c : K} {v w : K × K × K} (h : cross v w = 0)
    (hc : dot (-i, i * l, i) v = c) (hc0 : c ≠ 0) :
    lin i l m n w = (dot (-i, i * l, i) w / c) • lin i l m n v := by
  have key : ∀ e, dot e w = dot (-i, i * l, i) w / c * dot e v := fun e => by
    rw [div_mul_eq_mul_div, eq_div_iff hc0, ← hc]
    linear_combination -(dot_mul_comm_of_cross h e (-i, i * l, i))
  simp only [lin, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  exact ⟨key _, key _, key _, key _, key _, key _, key _⟩

/-! ### The birational map `X₂₄ ⇢ K³` and its inverse -/

/-- The parametrization in `ℙ⁶`: the third point of `X₂₄` on `Π`, `(p, q, s) = c₁ × c₃`. -/
def pt (i : K) : K × K × K → K × K × K × K × K × K × K
  | (l, m, n) => lin i l m n (cross (c₁ l n) (c₃ l m))

/-- The projection `X₂₄ ⇢ K³`: `(λ, m, n) = ((x - z)/(u - v), (w - x)/(z - it), (v - y)/(z - it))`,
the chart `α = 1` of `((x - z : u - v), (z - it : w - x : v - y))`. -/
def proj (i : K) : K × K × K × K × K × K × K → K × K × K
  | (x, y, z, t, u, v, w) => ((x - z) / (u - v), (w - x) / (z - i * t), (v - y) / (z - i * t))

/-- The parameters where `pt` lies off `u = v` and `z = it`. -/
def dom : Set (K × K × K) :=
  {(l, m, n) | (cross (c₁ l n) (c₃ l m)).2.1 ≠ 0 ∧ (cross (c₁ l n) (c₃ l m)).2.2 ≠ 0}

/-- `pt` lands on `X₂₄`. -/
theorem pt_mem {i : K} (hi : i ^ 2 = -1) (p : K × K × K) : pt i p ∈ V27cone 1 := by
  obtain ⟨l, m, n⟩ := p
  rw [mem_V27cone_one, pt, lin_quads hi, (dot_cross _ _).1, (dot_cross _ _).2]
  simp

/-- `proj` is constant on lines through the origin. -/
theorem proj_smul (i : K) {c : K} (hc : c ≠ 0) (X : K × K × K × K × K × K × K) :
    proj i (c • X) = proj i X := by
  obtain ⟨x, y, z, t, u, v, w⟩ := X
  simp only [proj, Prod.smul_mk, smul_eq_mul]
  rw [show c * x - c * z = c * (x - z) by ring, show c * u - c * v = c * (u - v) by ring,
    show c * w - c * x = c * (w - x) by ring, show c * z - i * (c * t) = c * (z - i * t) by ring,
    show c * v - c * y = c * (v - y) by ring, mul_div_mul_left _ _ hc, mul_div_mul_left _ _ hc,
    mul_div_mul_left _ _ hc]

/-- `proj ∘ pt` is the identity on `dom`. -/
theorem proj_pt {i : K} (h2 : (2 : K) ≠ 0) (hi : i ^ 2 = -1) {p : K × K × K} (hp : p ∈ dom) :
    proj i (pt i p) = p := by
  obtain ⟨l, m, n⟩ := p
  obtain ⟨hw₂, hw₃⟩ := hp
  simp only [pt, lin, proj]
  generalize cross (c₁ l n) (c₃ l m) = W at hw₂ hw₃ ⊢
  obtain ⟨w₁, w₂, w₃⟩ := W
  simp only [dot] at hw₂ hw₃ ⊢
  have huv : l * w₁ + 1 * w₂ + 0 * w₃ - (l * w₁ + -1 * w₂ + 0 * w₃) ≠ 0 := fun h =>
    hw₂ ((mul_eq_zero.1 (by linear_combination h : (2 : K) * w₂ = 0)).resolve_left h2)
  have hzt : 1 * w₁ + -l * w₂ + 0 * w₃ - i * (-i * w₁ + i * l * w₂ + i * w₃) ≠ 0 := fun h =>
    hw₃ (by linear_combination h + (w₃ - w₁ + l * w₂) * hi)
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only
  · rw [div_eq_iff huv]; ring
  · rw [div_eq_iff hzt]; linear_combination (-m * (w₁ - l * w₂ - w₃)) * hi
  · rw [div_eq_iff hzt]; linear_combination (-n * (w₁ - l * w₂ - w₃)) * hi

/-- The coordinate `t` of a point of `ℙ⁶`. -/
def tc : K × K × K × K × K × K × K → K
  | (_, _, _, t, _, _, _) => t

/-- The points with `t ≠ 0`, `u ≠ v` and `z ≠ it`, where `proj` is defined and `pt ∘ proj` is
inverse to it. -/
def good (i : K) : K × K × K × K × K × K × K → Prop
  | (_, _, z, t, u, v, _) => t ≠ 0 ∧ u - v ≠ 0 ∧ z - i * t ≠ 0

/-- A good point has `t ≠ 0`. -/
theorem good_tc {i : K} {X : K × K × K × K × K × K × K} (hX : good i X) : tc X ≠ 0 := by
  obtain ⟨x, y, z, t, u, v, w⟩ := X
  exact hX.1

/-- Being good does not change under scaling. -/
theorem good_smul {i c : K} (hc : c ≠ 0) {X : K × K × K × K × K × K × K} (hX : good i X) :
    good i (c • X) := by
  obtain ⟨x, y, z, t, u, v, w⟩ := X
  obtain ⟨ht, huv, hzt⟩ := hX
  simp only [good, Prod.smul_mk, smul_eq_mul]
  refine ⟨mul_ne_zero hc ht, ?_, ?_⟩
  · rw [show c * u - c * v = c * (u - v) by ring]; exact mul_ne_zero hc huv
  · rw [show c * z - i * (c * t) = c * (z - i * t) by ring]; exact mul_ne_zero hc hzt

/-- On `dom`, `pt` is good where its coordinate `t` does not vanish: `u - v = 2 w₂` and
`z - it = w₃` for `w = c₁ × c₃`. -/
theorem pt_good {i : K} (h2 : (2 : K) ≠ 0) (hi : i ^ 2 = -1) {p : K × K × K} (hp : p ∈ dom)
    (hT : tc (pt i p) ≠ 0) : good i (pt i p) := by
  obtain ⟨l, m, n⟩ := p
  obtain ⟨hw₂, hw₃⟩ := hp
  simp only [pt, lin, tc, good] at hT ⊢
  generalize cross (c₁ l n) (c₃ l m) = W at hw₂ hw₃ hT ⊢
  obtain ⟨w₁, w₂, w₃⟩ := W
  simp only [dot] at hw₂ hw₃ hT ⊢
  refine ⟨hT, fun h => hw₂ ?_, fun h => hw₃ ?_⟩
  · exact (mul_eq_zero.1 (by linear_combination h : (2 : K) * w₂ = 0)).resolve_left h2
  · linear_combination h + (w₃ - w₁ + l * w₂) * hi

/-- Every point `X` of `X₂₄` with `u ≠ v`, `z ≠ it` and `t ≠ 0` is the third point of its plane:
`pt (proj X)` is a multiple of `X`. -/
theorem pt_proj {i : K} (h2 : (2 : K) ≠ 0) (hi : i ^ 2 = -1) {X : K × K × K × K × K × K × K}
    (hX : X ∈ V27cone 1) (hg : good i X) :
    pt i (proj i X) = (tc (pt i (proj i X)) / tc X) • X := by
  obtain ⟨x, y, z, t, u, v, w⟩ := X
  rw [mem_V27cone_one] at hX
  simp only [quads, Prod.mk_eq_zero] at hX
  obtain ⟨hX₁, hX₂, hX₃⟩ := hX
  obtain ⟨ht, huv, hzt⟩ := hg
  simp only [tc]
  simp only [proj]
  set l := (x - z) / (u - v) with hl
  set m := (w - x) / (z - i * t) with hm
  set n := (v - y) / (z - i * t) with hn
  have hlq : l * (u - v) = x - z := div_mul_cancel₀ _ huv
  have hlp : l * (x + z) = u + v := by
    rw [hl, div_mul_eq_mul_div, div_eq_iff huv]; linear_combination hX₁ - hX₂
  have hmq : m * (z - i * t) = w - x := div_mul_cancel₀ _ hzt
  have hnq : n * (z - i * t) = v - y := div_mul_cancel₀ _ hzt
  -- the point on `Π` with coordinates `V`, twice `X`
  set V : K × K × K := (x + z, u - v, 2 * (z - i * t)) with hV
  have hlin : lin i l m n V = (2 : K) • (x, y, z, t, u, v, w) := by
    simp only [lin, dot, hV, Prod.smul_mk, smul_eq_mul]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))))
      <;> simp only
    · linear_combination hlq
    · linear_combination hlp - 2 * hnq
    · linear_combination -hlq
    · linear_combination i * hlq - 2 * t * hi
    · linear_combination hlp
    · linear_combination hlp
    · linear_combination hlq + 2 * hmq
  have hq := lin_quads hi l m n V
  rw [hlin, quads_smul] at hq
  simp only [quads, hX₁, hX₂, hX₃, hV] at hq
  have hs : 2 * (z - i * t) ≠ 0 := mul_ne_zero h2 hzt
  have h₁ : dot (c₁ l n) V = 0 := by
    have := congrArg Prod.fst hq
    simp only [Prod.smul_mk, smul_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hs
  have h₃ : dot (c₃ l m) V = 0 := by
    have := congrArg (fun q => q.2.2) hq
    simp only [Prod.smul_mk, smul_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hs
  have hVt : dot (-i, i * l, i) V = 2 * t := by
    have := congrArg (fun X => X.2.2.2.1) hlin
    simpa only [lin, Prod.smul_mk, smul_eq_mul] using this
  have h2t : (2 : K) * t ≠ 0 := mul_ne_zero h2 ht
  change lin i l m n (cross (c₁ l n) (c₃ l m)) = _
  rw [lin_prop (cross_cross_eq_zero h₁ h₃) hVt h2t, hlin, smul_smul]
  congr 1
  simp only [pt, lin]
  field_simp

/-! ### Affine charts -/

/-- The affine chart `t = 1`: `(x, y, z, u, v, w) ↦ (x, y, z, 1, u, v, w)`. -/
def hom : K × K × K × K × K × K → K × K × K × K × K × K × K
  | (x, y, z, u, v, w) => (x, y, z, 1, u, v, w)

/-- Dehomogenization: `(x/t, y/t, z/t, u/t, v/t, w/t)`. -/
def dehom : K × K × K × K × K × K × K → K × K × K × K × K × K
  | (x, y, z, t, u, v, w) => (x / t, y / t, z / t, u / t, v / t, w / t)

/-- `dehom ∘ hom` is the identity. -/
theorem dehom_hom (X : K × K × K × K × K × K) : dehom (hom X) = X := by
  obtain ⟨x, y, z, u, v, w⟩ := X
  simp only [hom, dehom, div_one]

/-- `hom ∘ dehom` rescales to `t = 1`. -/
theorem hom_dehom {Y : K × K × K × K × K × K × K} (ht : tc Y ≠ 0) :
    hom (dehom Y) = (tc Y)⁻¹ • Y := by
  obtain ⟨x, y, z, t, u, v, w⟩ := Y
  simp only [tc] at ht
  simp only [hom, dehom, tc, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, (inv_mul_cancel₀ ht).symm, ?_, ?_, ?_⟩ <;> rw [div_eq_inv_mul]

/-- `dehom` is constant on lines through the origin. -/
theorem dehom_smul {c : K} (hc : c ≠ 0) (Y : K × K × K × K × K × K × K) :
    dehom (c • Y) = dehom Y := by
  obtain ⟨x, y, z, t, u, v, w⟩ := Y
  simp only [dehom, Prod.smul_mk, smul_eq_mul, mul_div_mul_left _ _ hc]

/-- The parameters of the chart `t = 1` of `G(X₂₄)`: `pt p` is good, and its image under `G` has
`t ≠ 0`. -/
def chartDom (i : K) (G : K × K × K × K × K × K × K → K × K × K × K × K × K × K) :
    Set (K × K × K) :=
  {p | p ∈ dom ∧ tc (pt i p) ≠ 0 ∧ tc (G (pt i p)) ≠ 0}

/-- The points of the chart `t = 1` whose image under `F` is good. -/
def chartCod (i : K) (F : K × K × K × K × K × K × K → K × K × K × K × K × K × K) :
    Set (K × K × K × K × K × K) :=
  {X | good i (F (hom X))}

/-- Computation 3.15, in a chart: if a linear bijection `F` (inverse `G`) of `K⁷` takes the cone
`C` onto the cone of `X₂₄`, the chart `t = 1` of `C` is rational: `dehom ∘ G ∘ pt` and
`proj ∘ F ∘ hom` are inverse bijections between `chartDom` and the solutions in `chartCod` whose
image lies in `chartDom`. -/
theorem chart_ratParam {i : K} (h2 : (2 : K) ≠ 0) (hi : i ^ 2 = -1)
    {C : Set (K × K × K × K × K × K × K)}
    {F G : K × K × K × K × K × K × K → K × K × K × K × K × K × K}
    (hGF : ∀ p, G (F p) = p) (hFG : ∀ q, F (G q) = q) (hG : ∀ (c : K) q, G (c • q) = c • G q)
    (hC : ∀ p, F p ∈ V27cone 1 ↔ p ∈ C) :
    IsRatParam (chartDom i G) (hom ⁻¹' C) (chartCod i F ∩ (proj i ∘ F ∘ hom) ⁻¹' chartDom i G)
      (dehom ∘ G ∘ pt i) (proj i ∘ F ∘ hom) := by
  refine IsBirat.of_inv ?_ ?_ (fun _ _ _ _ => Set.mem_univ _) ?_
  · rintro p - ⟨hp, hT, hY⟩
    have hFP : F (hom (dehom (G (pt i p)))) = (tc (G (pt i p)))⁻¹ • pt i p := by
      rw [hom_dehom hY, ← hG, hFG]
    refine ⟨?_, ?_⟩
    · change hom (dehom (G (pt i p))) ∈ C
      rw [← hC, hFP, mem_V27cone_one, quads_smul, (mem_V27cone_one _).1 (pt_mem hi p), smul_zero]
    · change good i (F (hom (dehom (G (pt i p)))))
      rw [hFP]
      exact good_smul (inv_ne_zero hY) (pt_good h2 hi hp hT)
  · rintro p - ⟨hp, hT, hY⟩
    change proj i (F (hom (dehom (G (pt i p))))) = p
    rw [hom_dehom hY, ← hG, hFG, proj_smul i (inv_ne_zero hY), proj_pt h2 hi hp]
  · rintro X hX hg ⟨-, hT, -⟩
    change tc (pt i (proj i (F (hom X)))) ≠ 0 at hT
    change dehom (G (pt i (proj i (F (hom X))))) = X
    have hX' : F (hom X) ∈ V27cone 1 := (hC _).2 hX
    have ht : tc (F (hom X)) ≠ 0 := good_tc hg
    rw [pt_proj h2 hi hX' hg, hG, hGF, dehom_smul (div_ne_zero hT ht), dehom_hom]

/-! ### V.27, III.12 and III.13 -/

/-- Scaling of the coordinate `t` by `r`. -/
def scaleT (r : K) : K × K × K × K × K × K × K → K × K × K × K × K × K × K
  | (x, y, z, t, u, v, w) => (x, y, z, r * t, u, v, w)

/-- The solutions of V.27. -/
def V27sol (a : K) : Set (K × K × K × K × K × K) := {(x, y, z, u, v, w) | V27 a x y z u v w}

/-- The solutions of III.12. -/
def III12sol : Set (K × K × K × K × K × K) := {(x, y, z, u, v, w) | III12 x y z u v w}

/-- The solutions of III.13. -/
def III13sol : Set (K × K × K × K × K × K) := {(x, y, z, u, v, w) | III13 x y z u v w}

/-- Computation 3.15: V.27 is rational over every field of characteristic not 2 that contains `i`
and `r` with `i² = -1`, `r² = a ≠ 0`. The point of `X₂₄` over `(λ, m, n)` is `pt i (λ, m, n)`, a
polynomial of degree 2 in `λ` and 3 in `(m, n)`; with `t` scaled to `r` it is the solution
`dehom (scaleT r⁻¹ (pt i (λ, m, n)))`. The inverse is
`(λ, m, n) = ((x - z)/(u - v), (w - x)/(z - ir), (v - y)/(z - ir))`. -/
theorem V27_ratParam {i r a : K} (h2 : (2 : K) ≠ 0) (hi : i ^ 2 = -1) (hr : r ^ 2 = a)
    (hr0 : r ≠ 0) :
    IsRatParam (chartDom i (scaleT r⁻¹)) (V27sol a)
      (chartCod i (scaleT r) ∩ (proj i ∘ scaleT r ∘ hom) ⁻¹' chartDom i (scaleT r⁻¹))
      (dehom ∘ scaleT r⁻¹ ∘ pt i) (proj i ∘ scaleT r ∘ hom) := by
  have hsol : V27sol a = hom ⁻¹' V27cone a := by
    ext ⟨x, y, z, u, v, w⟩; exact V27_iff_cone a x y z u v w
  rw [hsol]
  refine chart_ratParam h2 hi ?_ ?_ ?_ ?_
  · rintro ⟨x, y, z, t, u, v, w⟩
    simp only [scaleT, inv_mul_cancel_left₀ hr0]
  · rintro ⟨x, y, z, t, u, v, w⟩
    simp only [scaleT, mul_inv_cancel_left₀ hr0]
  · rintro c ⟨x, y, z, t, u, v, w⟩
    simp only [scaleT, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq, true_and, and_true]
    ring
  · rintro ⟨x, y, z, t, u, v, w⟩
    simp only [scaleT, V27cone, Set.mem_ofPred_eq, one_mul, mul_pow, hr]

/-- Computation 3.15: III.12 is rational over every field of characteristic not 2 that contains
`i` with `i² = -1`, through the isomorphism `isoX24 i 1` with V.27 for `a = 1`. -/
theorem III12_ratParam {i : K} (h2 : (2 : K) ≠ 0) (hi : i ^ 2 = -1) :
    IsRatParam (chartDom i (isoX24inv i 1)) III12sol
      (chartCod i (isoX24 i 1) ∩ (proj i ∘ isoX24 i 1 ∘ hom) ⁻¹' chartDom i (isoX24inv i 1))
      (dehom ∘ isoX24inv i 1 ∘ pt i) (proj i ∘ isoX24 i 1 ∘ hom) := by
  obtain ⟨hGF, hFG, hC⟩ := III12_iso_V27 h2 hi (one_pow 2) (one_ne_zero (α := K))
  have hsol : III12sol (K := K) = hom ⁻¹' III12cone := by
    ext ⟨x, y, z, u, v, w⟩; exact III12_iff_cone x y z u v w
  rw [hsol]
  refine chart_ratParam h2 hi hGF hFG (fun c q => ?_) hC
  rw [← hGF (c • isoX24inv i 1 q), isoX24_smul, hFG]

/-- Computation 3.15 and Lemma 3.1: III.13 is rational over every field of characteristic not 2
that contains `i`, by the parametrization of III.12 followed by the sign change of `x, y, z`. -/
theorem III13_ratParam {i : K} (h2 : (2 : K) ≠ 0) (hi : i ^ 2 = -1) :
    IsRatParam (chartDom i (isoX24inv i 1)) III13sol
      (negXYZ ⁻¹' (chartCod i (isoX24 i 1) ∩
        (proj i ∘ isoX24 i 1 ∘ hom) ⁻¹' chartDom i (isoX24inv i 1)))
      (negXYZ ∘ dehom ∘ isoX24inv i 1 ∘ pt i) ((proj i ∘ isoX24 i 1 ∘ hom) ∘ negXYZ) := by
  refine (III12_ratParam h2 hi).comp_iso ?_ ?_ ?_
  · rintro ⟨x, y, z, u, v, w⟩; simp [negXYZ]
  · rintro ⟨x, y, z, u, v, w⟩; simp [negXYZ]
  · rintro ⟨x, y, z, u, v, w⟩; exact III12_iff_III13 x y z u v w

end X24Rat

end Arithmetica
