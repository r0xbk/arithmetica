import Arithmetica.Basic

/-!
# The lattices of Computation 3.12 (V.1 and III.17)

Computation 3.12 determines the transcendental lattices `T(V.1) ≅ ⟨2⟩ ⊕ ⟨4⟩` and
`T(III.17) ≅ ⟨2⟩ ⊕ ⟨8⟩`. Shioda–Tate, the height formula and Nikulin's theory connect the
surfaces to lattices and stay on paper; this file formalizes the finite and elementary lattice
theory that the computation uses.

* Even binary lattices, as forms `ax² + bxy + cy²` (`BinForm`), up to isometry (`Isom`, a change of
  variables in `GL₂(ℤ)`). No even binary lattice has determinant 1 or 2 (`det_ne_one`,
  `det_ne_two`: `4ac - b² ≡ 0, 3 (mod 4)`). Gauss reduction (`exists_reduced`) gives the
  classification: determinant 8 only `⟨2⟩ ⊕ ⟨4⟩` (`det_eight`), determinant 16 only
  `⟨2⟩ ⊕ ⟨8⟩` and `⟨4⟩ ⊕ ⟨4⟩` (`det_sixteen`), which are not isometric (`not_isom_sixteen`) and
  have non-isomorphic discriminant groups `ℤ/2 × ℤ/8` and `ℤ/4 × ℤ/4` (`disc_groups_ne`).
* The discriminant form of `D₅² + A₇ + A₁` on `ℤ/4 × ℤ/4 × ℤ/8 × ℤ/2`: the class
  `h = (1, 1, 2, 0)` of the section `P` of III.17 is isotropic (`discQ_h`), and
  `h^⊥/⟨h⟩ ≅ ℤ/2 × ℤ/8` (`hPerp_quot`), with `(1, 0, 1, 0)` of order 8 (`order_eight`).
* The heights: `4 = Σ contr_v(P)` leaves exactly the two cases of the article (`height_cases`), and
  the component-group facts that exclude the second case and a section of order 8.
* The arithmetic `2⁹ = d · |MW|²`, `2⁸ = d · |MW|²` (`mw_V1`, `mw_III17_le`).

The discriminant group of a diagonal Gram matrix `diag(d₁, d₂)` is read off as `ℤ/d₁ × ℤ/d₂`;
that it is an isometry invariant is standard and not formalized here.
-/

namespace Arithmetica

/-- An even binary lattice, given by its Gram matrix `[[2a, b], [b, 2c]]`, i.e. by the integral
binary quadratic form `ax² + bxy + cy²` (half the norm). -/
structure BinForm where
  a : ℤ
  b : ℤ
  c : ℤ
deriving DecidableEq

namespace BinForm

/-- The value `ax² + bxy + cy²` (half the norm of `(x, y)`). -/
def eval (f : BinForm) (x y : ℤ) : ℤ := f.a * x ^ 2 + f.b * x * y + f.c * y ^ 2

/-- The determinant of the Gram matrix `[[2a, b], [b, 2c]]`. -/
def det (f : BinForm) : ℤ := 4 * f.a * f.c - f.b ^ 2

/-- Isometry of lattices: `f(px + qy, rx + sy) = g(x, y)` for a matrix in `GL₂(ℤ)`. -/
def Isom (f g : BinForm) : Prop :=
  ∃ p q r s : ℤ, (p * s - q * r = 1 ∨ p * s - q * r = -1) ∧
    ∀ x y, f.eval (p * x + q * y) (r * x + s * y) = g.eval x y

/-- Isometry is reflexive. -/
theorem Isom.refl (f : BinForm) : Isom f f :=
  ⟨1, 0, 0, 1, Or.inl (by ring), fun x y => by simp⟩

/-- Isometry is transitive (product of the matrices). -/
theorem Isom.trans {f g h : BinForm} (hfg : Isom f g) (hgh : Isom g h) : Isom f h := by
  obtain ⟨p, q, r, s, hd, hf⟩ := hfg
  obtain ⟨p', q', r', s', hd', hg⟩ := hgh
  refine ⟨p * p' + q * r', p * q' + q * s', r * p' + s * r', r * q' + s * s', ?_, fun x y => ?_⟩
  · have e : (p * p' + q * r') * (r * q' + s * s') - (p * q' + q * s') * (r * p' + s * r') =
        (p * s - q * r) * (p' * s' - q' * r') := by ring
    rw [e]
    rcases hd with hd | hd <;> rcases hd' with hd' | hd' <;> rw [hd, hd'] <;> norm_num
  · rw [← hg, ← hf]; congr 1 <;> ring

/-- The determinant is an isometry invariant. -/
theorem Isom.det_eq {f g : BinForm} (h : Isom f g) : g.det = f.det := by
  obtain ⟨p, q, r, s, hd, hf⟩ := h
  have ha : g.a = f.eval p r := by simpa [eval] using (hf 1 0).symm
  have hc : g.c = f.eval q s := by simpa [eval] using (hf 0 1).symm
  have hb : g.b = f.eval (p + q) (r + s) - f.eval p r - f.eval q s := by
    have := (hf 1 1).symm; simp only [eval] at this ha hc ⊢; linear_combination this - ha - hc
  have h1 : (p * s - q * r) ^ 2 = 1 := by rcases hd with hd | hd <;> rw [hd] <;> norm_num
  simp only [det, ha, hb, hc, eval]
  linear_combination (4 * f.a * f.c - f.b ^ 2) * h1

/-- The determinant of an even binary lattice is `0` or `3` modulo 4. -/
theorem det_emod_four (f : BinForm) : f.det % 4 = 0 ∨ f.det % 4 = 3 := by
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' f.b
  · left; simp only [det, hk]; ring_nf; omega
  · right; simp only [det, hk]; ring_nf; omega

/-- No even binary lattice has determinant `1`. -/
theorem det_ne_one (f : BinForm) : f.det ≠ 1 := by
  rcases det_emod_four f with h | h <;> intro h' <;> rw [h'] at h <;> norm_num at h

/-- No even binary lattice has determinant `2` (used for `|MW| ≠ 16` on V.1). -/
theorem det_ne_two (f : BinForm) : f.det ≠ 2 := by
  rcases det_emod_four f with h | h <;> intro h' <;> rw [h'] at h <;> norm_num at h

/-- Isometry is symmetric (inverse matrix). -/
theorem Isom.symm {f g : BinForm} (h : Isom f g) : Isom g f := by
  obtain ⟨p, q, r, s, hd, hf⟩ := h
  set d := p * s - q * r with hd_def
  have h1 : d ^ 2 = 1 := by rcases hd with hd | hd <;> rw [hd] <;> norm_num
  refine ⟨d * s, -(d * q), -(d * r), d * p, ?_, fun x y => ?_⟩
  · have e : d * s * (d * p) - -(d * q) * -(d * r) = d ^ 2 * d := by rw [hd_def]; ring
    rw [e, h1, one_mul]; exact hd
  · rw [← hf]; congr 1
    · linear_combination x * h1
    · linear_combination y * h1

/-- Values are preserved: if `f ≅ g`, every value of `g` is a value of `f`. -/
theorem Isom.eval_mem {f g : BinForm} (h : Isom f g) (x y : ℤ) :
    ∃ x' y', f.eval x' y' = g.eval x y := by
  obtain ⟨p, q, r, s, -, hf⟩ := h
  exact ⟨_, _, hf x y⟩

/-- Gauss reduction: every positive definite form is isometric to one with `|b| ≤ a ≤ c`. -/
theorem exists_reduced (f : BinForm) (ha : 0 < f.a) (hd : 0 < f.det) :
    ∃ g, Isom f g ∧ |g.b| ≤ g.a ∧ g.a ≤ g.c := by
  induction hn : f.a.toNat using Nat.strong_induction_on generalizing f with
  | _ n ih =>
  -- translate `x ↦ x + ky` to bring `b` into `[-a, a)`
  set k := -((f.b + f.a) / (2 * f.a)) with hk
  set g₁ : BinForm := ⟨f.a, f.b + 2 * f.a * k, f.eval k 1⟩ with hg₁
  have h₁ : Isom f g₁ := ⟨1, k, 0, 1, Or.inl (by ring), fun x y => by simp only [eval, hg₁]; ring⟩
  have hb₁ : |g₁.b| ≤ g₁.a := by
    have e : g₁.b = (f.b + f.a) % (2 * f.a) - f.a := by
      simp only [hg₁, hk]; rw [Int.emod_def]; ring
    have h0 := Int.emod_nonneg (f.b + f.a) (by omega : 2 * f.a ≠ 0)
    have h2 := Int.emod_lt_of_pos (f.b + f.a) (by omega : 0 < 2 * f.a)
    rw [abs_le, e]; simp only [hg₁]; constructor <;> omega
  have hd₁ : 0 < g₁.det := by rw [h₁.det_eq]; exact hd
  by_cases hac : g₁.a ≤ g₁.c
  · exact ⟨g₁, h₁, hb₁, hac⟩
  -- otherwise swap `(x, y) ↦ (-y, x)`: the new `a` is the old `c < a`
  push Not at hac
  set g₂ : BinForm := ⟨g₁.c, -g₁.b, g₁.a⟩ with hg₂
  have h₂ : Isom g₁ g₂ := ⟨0, -1, 1, 0, Or.inl (by ring), fun x y => by simp only [eval, hg₂]; ring⟩
  have hc₁ : 0 < g₁.c := by
    have : 0 < 4 * g₁.a * g₁.c := by have := sq_nonneg g₁.b; simp only [det] at hd₁; linarith
    have ha₁ : 0 < g₁.a := ha
    nlinarith
  have hd₂ : 0 < g₂.det := by rw [h₂.det_eq]; exact hd₁
  have e₂ : g₂.a = g₁.c := rfl
  have e₁ : g₁.a = f.a := rfl
  obtain ⟨g, hg, hgb, hgac⟩ := ih g₂.a.toNat (by omega) g₂ (by omega) hd₂ rfl
  exact ⟨g, h₁.trans (h₂.trans hg), hgb, hgac⟩

/-- For a reduced positive definite form, `3a² ≤ det`. -/
theorem three_sq_le_det {g : BinForm} (hb : |g.b| ≤ g.a) (hac : g.a ≤ g.c) :
    3 * g.a ^ 2 ≤ g.det := by
  have h1 : g.b ^ 2 ≤ g.a ^ 2 := sq_le_sq' (abs_le.1 hb).1 (abs_le.1 hb).2
  have h0 : 0 ≤ g.a := le_trans (abs_nonneg _) hb
  simp only [det]; nlinarith

/-- Computation 3.12: every even positive definite binary lattice of determinant 8 is
`⟨2⟩ ⊕ ⟨4⟩` (the form `x² + 2y²`). -/
theorem det_eight {f : BinForm} (ha : 0 < f.a) (hd : f.det = 8) : Isom f ⟨1, 0, 2⟩ := by
  obtain ⟨g, hfg, hb, hac⟩ := exists_reduced f ha (by omega)
  have hg : g.det = 8 := by rw [hfg.det_eq, hd]
  have h3 := three_sq_le_det hb hac
  have h0 : 0 ≤ g.a := le_trans (abs_nonneg _) hb
  have hle : g.a ≤ 1 := by nlinarith
  obtain ⟨b1, b2⟩ := abs_le.1 hb
  have hb0 : g.b = 0 := by
    interval_cases hga : g.a <;> interval_cases hgb : g.b <;>
      simp only [det, hga, hgb] at hg <;> omega
  have ha1 : g.a = 1 := by
    interval_cases hga : g.a <;> simp only [det, hga, hb0] at hg <;> omega
  have hc2 : g.c = 2 := by simp only [det, ha1, hb0] at hg; omega
  have : g = ⟨1, 0, 2⟩ := by cases g; simp_all
  exact this ▸ hfg

/-- Computation 3.12: every even positive definite binary lattice of determinant 16 is
`⟨2⟩ ⊕ ⟨8⟩` (`x² + 4y²`) or `⟨4⟩ ⊕ ⟨4⟩` (`2x² + 2y²`). -/
theorem det_sixteen {f : BinForm} (ha : 0 < f.a) (hd : f.det = 16) :
    Isom f ⟨1, 0, 4⟩ ∨ Isom f ⟨2, 0, 2⟩ := by
  obtain ⟨g, hfg, hb, hac⟩ := exists_reduced f ha (by omega)
  have hg : g.det = 16 := by rw [hfg.det_eq, hd]
  have h3 := three_sq_le_det hb hac
  have h0 : 0 ≤ g.a := le_trans (abs_nonneg _) hb
  have hle : g.a ≤ 2 := by nlinarith
  obtain ⟨b1, b2⟩ := abs_le.1 hb
  have hb0 : g.b = 0 := by
    interval_cases hga : g.a <;> interval_cases hgb : g.b <;>
      simp only [det, hga, hgb] at hg <;> omega
  have ha12 : g.a = 1 ∨ g.a = 2 := by
    interval_cases hga : g.a <;> simp only [det, hga, hb0] at hg <;> omega
  rcases ha12 with ha1 | ha2
  · left
    have hc : g.c = 4 := by simp only [det, ha1, hb0] at hg; omega
    have : g = ⟨1, 0, 4⟩ := by cases g; simp_all
    exact this ▸ hfg
  · right
    have hc : g.c = 2 := by simp only [det, ha2, hb0] at hg; omega
    have : g = ⟨2, 0, 2⟩ := by cases g; simp_all
    exact this ▸ hfg

/-- `⟨2⟩ ⊕ ⟨8⟩` and `⟨4⟩ ⊕ ⟨4⟩` are not isometric: the first represents `1`, the second only even
numbers. -/
theorem not_isom_sixteen : ¬ Isom (⟨2, 0, 2⟩ : BinForm) ⟨1, 0, 4⟩ := by
  intro h
  obtain ⟨x, y, hxy⟩ := h.eval_mem 1 0
  simp only [eval] at hxy
  omega

end BinForm

/-! ## The discriminant form of `D₅² + A₇ + A₁` -/

/-- The discriminant group `ℤ/4 × ℤ/4 × ℤ/8 × ℤ/2` of `D₅ ⊕ D₅ ⊕ A₇ ⊕ A₁`. -/
abbrev DiscA := ZMod 4 × ZMod 4 × ZMod 8 × ZMod 2

/-- The discriminant bilinear form, with values in `(1/8)ℤ/ℤ` written as multiples of `1/8`:
`b = 5/4 ≡ 2/8` on each `ℤ/4` (`D₅`), `7/8` on `ℤ/8` (`A₇`), `1/2 = 4/8` on `ℤ/2` (`A₁`),
for the generators (positive definite convention; the signs do not matter below). -/
def discB (x y : DiscA) : ZMod 8 :=
  2 * ((x.1.val * y.1.val : ℕ) : ZMod 8) + 2 * ((x.2.1.val * y.2.1.val : ℕ) : ZMod 8) +
    7 * x.2.2.1 * y.2.2.1 + 4 * ((x.2.2.2.val * y.2.2.2.val : ℕ) : ZMod 8)

/-- The discriminant quadratic form, with values in `(1/8)ℤ/2ℤ` written as multiples of `1/8`:
`5/4 = 10/8`, `7/8`, `1/2 = 4/8` on the generators. -/
def discQ (x : DiscA) : ZMod 16 :=
  10 * ((x.1.val ^ 2 : ℕ) : ZMod 16) + 10 * ((x.2.1.val ^ 2 : ℕ) : ZMod 16) +
    7 * ((x.2.2.1.val ^ 2 : ℕ) : ZMod 16) + 4 * ((x.2.2.2.val ^ 2 : ℕ) : ZMod 16)

/-- The class of the torsion section `P` of III.17: `h = (1, 1, 2, 0)`. -/
def discH : DiscA := (1, 1, 2, 0)

/-- `h` is isotropic: `q(h) = 0` in `ℚ/2ℤ`. -/
theorem discQ_h : discQ discH = 0 := by decide

/-- `b(h, ·) : DiscA → ℤ/8`. -/
def bh : DiscA →+ ZMod 8 where
  toFun x := discB discH x
  map_zero' := by decide
  map_add' x y := by
    obtain ⟨x1, x2, x3, x4⟩ := x
    obtain ⟨y1, y2, y3, y4⟩ := y
    have h4 : ∀ a b : ZMod 4, (2 * (((1 : ZMod 4).val * (a + b).val : ℕ) : ZMod 8)) =
        2 * (((1 : ZMod 4).val * a.val : ℕ) : ZMod 8) +
          2 * (((1 : ZMod 4).val * b.val : ℕ) : ZMod 8) := by
      decide
    have h2 : ∀ a b : ZMod 2, (4 * (((0 : ZMod 2).val * (a + b).val : ℕ) : ZMod 8)) =
        4 * (((0 : ZMod 2).val * a.val : ℕ) : ZMod 8) +
          4 * (((0 : ZMod 2).val * b.val : ℕ) : ZMod 8) := by
      decide
    simp only [discB, discH, Prod.mk_add_mk, h4, h2]
    ring

/-- `h^⊥`, the elements orthogonal to `h`. -/
def hPerp : AddSubgroup DiscA := bh.ker

/-- `⟨h⟩`, inside `h^⊥` since `h` is isotropic. -/
def hSpan : AddSubgroup DiscA := AddSubgroup.zmultiples discH

/-- `⟨h⟩ ⊆ h^⊥`: `b(h, h) = 0`. -/
theorem hSpan_le_hPerp : hSpan ≤ hPerp := by
  rw [hSpan, AddSubgroup.zmultiples_le, hPerp, AddMonoidHom.mem_ker]; decide

/-- The map `x ↦ (x₄, 6x₂ + x₃)` to `ℤ/2 × ℤ/8`; on `h^⊥` its kernel is `⟨h⟩`. -/
def discφ : DiscA →+ ZMod 2 × ZMod 8 where
  toFun x := (x.2.2.2, 6 * ((x.2.1.val : ℕ) : ZMod 8) + x.2.2.1)
  map_zero' := by decide
  map_add' x y := by
    obtain ⟨x1, x2, x3, x4⟩ := x
    obtain ⟨y1, y2, y3, y4⟩ := y
    have h6 : ∀ a b : ZMod 4, (6 * (((a + b).val : ℕ) : ZMod 8)) =
        6 * ((a.val : ℕ) : ZMod 8) + 6 * ((b.val : ℕ) : ZMod 8) := by decide
    simp only [Prod.mk_add_mk, h6, Prod.mk.injEq, true_and]
    ring

/-- `⟨h⟩ = {0, h, 2h, 3h}`, since `4h = 0`. -/
theorem mem_hSpan_iff (x : DiscA) :
    x ∈ hSpan ↔ x = 0 ∨ x = discH ∨ x = 2 • discH ∨ x = 3 • discH := by
  constructor
  · rintro ⟨k, rfl⟩
    have h4 : (4 : ℤ) • discH = 0 := by decide
    have e : k • discH = (k % 4) • discH := by
      conv_lhs => rw [← Int.emod_add_ediv_mul k 4]
      rw [add_zsmul, mul_zsmul, h4, zsmul_zero, add_zero]
    have h0 := Int.emod_nonneg k (by norm_num : (4 : ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos k (by norm_num : (0 : ℤ) < 4)
    simp only [e]
    interval_cases (k % 4) <;> decide
  · rintro (rfl | rfl | rfl | rfl)
    · exact zero_mem _
    · exact AddSubgroup.mem_zmultiples _
    · exact _root_.nsmul_mem (AddSubgroup.mem_zmultiples _) 2
    · exact _root_.nsmul_mem (AddSubgroup.mem_zmultiples _) 3

/-- Computation 3.12: `h^⊥/⟨h⟩ ≅ ℤ/2 × ℤ/8`, so `A_NS(III.17) ≅ ℤ/2 × ℤ/8`. The element
`(1, 0, 1, 0)` is orthogonal to `h`, and its image has order 8. -/
theorem hPerp_quot :
    Nonempty (hPerp ⧸ hSpan.addSubgroupOf hPerp ≃+ ZMod 2 × ZMod 8) := by
  let ψ : hPerp →+ ZMod 2 × ZMod 8 := discφ.comp hPerp.subtype
  have hsurj : Function.Surjective ψ := by
    have key : ∀ y : ZMod 2 × ZMod 8, ∃ x : DiscA, bh x = 0 ∧ discφ x = y := by decide
    intro y
    obtain ⟨x, hx, hxy⟩ := key y
    exact ⟨⟨x, hx⟩, hxy⟩
  have hker : ψ.ker = hSpan.addSubgroupOf hPerp := by
    have key₁ : ∀ x : DiscA, bh x = 0 → discφ x = 0 →
        x = 0 ∨ x = discH ∨ x = 2 • discH ∨ x = 3 • discH := by decide +kernel
    have key₂ : discφ 0 = 0 ∧ discφ discH = 0 ∧ discφ (2 • discH) = 0 ∧
        discφ (3 • discH) = 0 := by decide
    ext ⟨x, hx⟩
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, mem_hSpan_iff]
    refine ⟨key₁ x hx, ?_⟩
    rintro (rfl | rfl | rfl | rfl)
    exacts [key₂.1, key₂.2.1, key₂.2.2.1, key₂.2.2.2]
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj)⟩

/-- The element `(1, 0, 1, 0)` lies in `h^⊥`, and no multiple `k(1, 0, 1, 0)` with `0 < k < 8`
lies in `⟨h⟩`: its image in `h^⊥/⟨h⟩` has order 8. -/
theorem order_eight : bh (1, 0, 1, 0) = 0 ∧ (8 : ℕ) • ((1, 0, 1, 0) : DiscA) = 0 ∧
    ∀ k : Fin 8, k ≠ 0 → (k : ℕ) • ((1, 0, 1, 0) : DiscA) ∉ hSpan := by
  refine ⟨by decide, by decide, fun k hk => ?_⟩
  rw [mem_hSpan_iff]; revert k; decide

/-- The two candidates are distinguished by their discriminant groups: `ℤ/2 × ℤ/8` (for
`⟨2⟩ ⊕ ⟨8⟩`) has an element of order 8, while `4x = 0` in `ℤ/4 × ℤ/4` (for `⟨4⟩ ⊕ ⟨4⟩`). -/
theorem disc_groups_ne : IsEmpty (ZMod 2 × ZMod 8 ≃+ ZMod 4 × ZMod 4) := by
  refine ⟨fun e => ?_⟩
  have h1 : ∀ z : ZMod 4 × ZMod 4, (4 : ℕ) • z = 0 := by decide
  have h2 : (4 : ℕ) • ((0, 1) : ZMod 2 × ZMod 8) ≠ 0 := by decide
  apply h2
  apply e.injective
  rw [map_nsmul, h1, map_zero]

/-! ## Heights of the torsion section of III.17 -/

/-- The contribution `contr_v` of a component of an `I₁*` fibre, its component group `ℤ/4`:
`0` the identity component, `2` the near component (`1`), `1` and `3` the far ones (`5/4`). -/
def contrI1s (c : ZMod 4) : ℚ := if c = 0 then 0 else if c = 2 then 1 else 5 / 4

/-- The contribution of component `i` of an `I₈` fibre: `i(8 - i)/8`. -/
def contrI8 (i : ZMod 8) : ℚ := (i.val * (8 - i.val) : ℕ) / 8

/-- Computation 3.12: if `P` meets non-identity components of the fibres at `m = 1`, `m = -1`
(`I₁*`) and `m = 0` (`I₈`), then `4 = Σ contr_v(P)` leaves exactly two cases: the far
components of both `I₁*` and component `±2` of `I₈`, or the near components and component 4. -/
theorem height_cases : ∀ c₁ c₂ : ZMod 4, ∀ i : ZMod 8, c₁ ≠ 0 → c₂ ≠ 0 → i ≠ 0 →
    (contrI1s c₁ + contrI1s c₂ + contrI8 i = 4 ↔
      ((c₁ = 1 ∨ c₁ = 3) ∧ (c₂ = 1 ∨ c₂ = 3) ∧ (i = 2 ∨ i = 6)) ∨ (c₁ = 2 ∧ c₂ = 2 ∧ i = 4)) := by
  unfold contrI1s contrI8; decide +kernel

/-- In the second case `2P` meets only identity components, so it would have height `4 ≠ 0`. -/
theorem height_second_case : (2 : ℕ) • (2 : ZMod 4) = 0 ∧ (2 : ℕ) • (4 : ZMod 8) = 0 := by decide

/-- A section `R` of order 8 with `2R = P` would give `4R = 2P` on the near components (`2`) of the
`I₁*` fibres, which is impossible since `4 • (ℤ/4) = 0`. -/
theorem no_order_eight : (∀ c : ZMod 4, c = 1 ∨ c = 3 → (2 : ℕ) • c = 2) ∧
    ∀ c : ZMod 4, (4 : ℕ) • c = 0 := by decide

/-! ## The order of the Mordell–Weil group -/

/-- V.1, Shioda–Tate arithmetic: `2⁹ = d · m²` with `d` the determinant of the transcendental
lattice (an even positive definite binary lattice, so `d ≠ 2`) and `8 ∣ m = |MW|` (the section `R`
of order 8) force `m = 8` and `d = 8`. -/
theorem mw_V1 {m d : ℕ} (h : 2 ^ 9 = d * m ^ 2) (hd : d ≠ 2) (hm : 8 ∣ m) : m = 8 ∧ d = 8 := by
  have hd0 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with rfl | h'
    · norm_num at h
    · exact h'
  have hle : m ≤ 22 := by
    by_contra hc
    have h23 : 23 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have := Nat.mul_le_mul hd0 h23
    omega
  obtain ⟨j, rfl⟩ := hm
  have : j ≤ 2 := by omega
  interval_cases j <;> simp at h ⊢ <;> omega

/-- III.17, Shioda–Tate arithmetic: `2⁸ = d · m²` with `d ≠ 1, 2` gives `m ≤ 8`. -/
theorem mw_III17_le {m d : ℕ} (h : 2 ^ 8 = d * m ^ 2) (hd1 : d ≠ 1) (hd2 : d ≠ 2) : m ≤ 8 := by
  have hd0 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with rfl | h'
    · norm_num at h
    · exact h'
  have hle : m ≤ 16 := by
    by_contra hc
    have h17 : 17 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have := Nat.mul_le_mul hd0 h17
    omega
  interval_cases m <;> simp at h ⊢ <;> omega

end Arithmetica
