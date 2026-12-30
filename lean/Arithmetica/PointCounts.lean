import Arithmetica.Problems

/-!
# Point counts of V.1 and III.17 over `𝔽₁₁` and `𝔽₅` (remark after Computation 3.12)

Comp. G7 counts the points of the models of V.1 and III.17 over `𝔽₁₁` and `𝔽₅`:
`#V.1(𝔽₁₁) = 141 ≡ 9`, `#III.17(𝔽₁₁) = 155 ≡ 1 (mod 11)`, `#V.1(𝔽₅) = 41 ≡ 1`,
`#III.17(𝔽₅) = 45 ≡ 0 (mod 5)`. The models are the quartic `V1cone 12` in `ℙ³` and the
intersection of three quadrics `III17cone` in `ℙ⁵`; `V1_iff` and `III17_iff` show that they are
the closures of the systems `V1 12` (with `x, y, z` eliminated) and `III17`.

A projective variety is given by its affine cone `S` (`IsCone`), and its points are the points `p`
of Mathlib's projective space `ℙ k V` with `p.rep ∈ S` (`projVar`). `card_cone` relates the two
counts: `#S = #ℙ(S) · (#k - 1) + 1`. The affine cones are counted by kernel computation
(`decide +kernel`, no extra axioms): V.1 by enumerating `𝔽₁₁⁴`, III.17 by fibres over
`(x, y, z)`, where the number of `(u, v, w)` is a product of numbers of square roots
(`card_III17cone`).

That these counts decide the question needs Ekedahl's theorem and Matsusaka–Mumford, which stay on
paper: the formal theorems are the counts.
-/

namespace Arithmetica

open scoped LinearAlgebra.Projectivization

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-! ## Projective varieties given by cones -/

/-- A cone: closed under multiplication by nonzero scalars, as the affine cone over a projective
variety is. -/
def IsCone (k : Type*) {V : Type*} [Field k] [AddCommGroup V] [Module k V] (S : Set V) : Prop :=
  ∀ (c : k) (v : V), c ≠ 0 → (c • v ∈ S ↔ v ∈ S)

/-- The projective variety of a cone `S`: the points whose representatives lie in `S`. -/
def projVar (k : Type*) {V : Type*} [Field k] [AddCommGroup V] [Module k V] (S : Set V) :
    Set (ℙ k V) := {p | p.rep ∈ S}

/-- The points of a cone `S ∋ 0` in a finite vector space: `#S = #ℙ(S) · (#k - 1) + 1`. -/
theorem card_cone [Finite k] [Finite V] {S : Set V} (hS : IsCone k S)
    (h0 : (0 : V) ∈ S) :
    Nat.card S = Nat.card (projVar k S) * (Nat.card k - 1) + 1 := by
  classical
  -- `(p, a) ↦ a • rep p` is a bijection from `projVar S × kˣ` to the nonzero points of `S`
  let φ : projVar k S × kˣ → {v : V // v ∈ S ∧ v ≠ 0} := fun q =>
    ⟨(q.2 : k) • q.1.1.rep, (hS _ _ q.2.ne_zero).2 q.1.2,
      smul_ne_zero q.2.ne_zero q.1.1.rep_ne_zero⟩
  have hφ : Function.Bijective φ := by
    constructor
    · rintro ⟨⟨p, hp⟩, a⟩ ⟨⟨q, hq⟩, b⟩ h
      have h' : (a : k) • p.rep = (b : k) • q.rep := congrArg Subtype.val h
      have hpq : p = q := by
        rw [← p.mk_rep, ← q.mk_rep,
          Projectivization.mk_eq_mk_iff' k _ _ p.rep_ne_zero q.rep_ne_zero]
        refine ⟨(a : k)⁻¹ * b, ?_⟩
        rw [mul_smul, ← h', smul_smul, inv_mul_cancel₀ a.ne_zero, one_smul]
      subst hpq
      have hab : (a : k) = b := smul_left_injective k p.rep_ne_zero h'
      simp only [Prod.mk.injEq, true_and]
      exact Units.ext hab
    · rintro ⟨v, hv, hv0⟩
      obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep k v hv0
      refine ⟨(⟨Projectivization.mk k v hv0, ?_⟩, a⁻¹), ?_⟩
      · change (Projectivization.mk k v hv0).rep ∈ S
        rw [← ha]; exact (hS _ _ a.ne_zero).2 hv
      · apply Subtype.ext
        change ((a⁻¹ : kˣ) : k) • (Projectivization.mk k v hv0).rep = v
        rw [← ha, Units.smul_def, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          one_smul]
  have h1 := Nat.card_congr (Equiv.ofBijective φ hφ)
  rw [Nat.card_prod, Nat.card_units] at h1
  -- the zero vector is the one point of `S` that is missing
  have h2 : Nat.card S = Nat.card {v : V // v ∈ S ∧ v ≠ 0} + 1 := by
    have e : S ≃ {v : V // v ∈ S ∧ v ≠ 0} ⊕ Unit :=
      { toFun := fun v => if h : v.1 = 0 then Sum.inr () else Sum.inl ⟨v.1, v.2, h⟩
        invFun := Sum.elim (fun v => ⟨v.1, v.2.1⟩) (fun _ => ⟨0, h0⟩)
        left_inv := by rintro ⟨v, hv⟩; by_cases h : v = 0 <;> simp [h]
        right_inv := by
          rintro (⟨v, hv, hv0⟩ | ⟨⟩)
          · simp [hv0]
          · simp }
    rw [Nat.card_congr e, Nat.card_sum, Nat.card_unique (α := Unit)]
  rw [h2, ← h1]


/-! ## The models -/

/-- The model of V.1 counted by Comp. G7: `(u² + at²)(w² + at²) = (v² + at²)²` in `ℙ³`,
coordinates `(u, v, w, t)`. -/
def V1cone (a : k) : Set (k × k × k × k) :=
  {(u, v, w, t) | (u ^ 2 + a * t ^ 2) * (w ^ 2 + a * t ^ 2) = (v ^ 2 + a * t ^ 2) ^ 2}

/-- The model of III.17 counted by Comp. G7: `xy + xz + yz = u²`, `xy + xz = v²`,
`xy + yz = w²` in `ℙ⁵`, coordinates `(x, y, z, u, v, w)`. -/
def III17cone : Set (k × k × k × k × k × k) :=
  {(x, y, z, u, v, w) | u ^ 2 = x * y + x * z + y * z ∧ v ^ 2 = x * y + x * z ∧
    w ^ 2 = x * y + y * z}

/-- Membership in `V1cone a` is decidable. -/
instance (a : k) [DecidableEq k] : DecidablePred (· ∈ V1cone a) := fun c => by
  rcases c with ⟨u, v, w, t⟩; exact inferInstanceAs (Decidable (_ = _))

/-- Membership in `III17cone` is decidable. -/
instance [DecidableEq k] : DecidablePred (· ∈ III17cone (k := k)) := fun c => by
  rcases c with ⟨x, y, z, u, v, w⟩; exact inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- V.1 is the affine chart `t = 1` of `V1cone a`, with `x, y, z` eliminated. -/
theorem V1_iff (a x y z u v w : k) :
    V1 a x y z u v w ↔
      x = u ^ 2 + a ∧ y = v ^ 2 + a ∧ z = w ^ 2 + a ∧ (u, v, w, 1) ∈ V1cone a := by
  simp only [V1, V1cone, Set.mem_ofPred_eq, one_pow, mul_one]
  constructor
  · rintro ⟨rfl, rfl, rfl, h⟩; exact ⟨rfl, rfl, rfl, h⟩
  · rintro ⟨rfl, rfl, rfl, h⟩; exact ⟨rfl, rfl, rfl, h⟩

/-- III.17 is the affine chart `z = 1` of `III17cone`. -/
theorem III17_iff (x y u v w : k) : III17 x y u v w ↔ (x, y, 1, u, v, w) ∈ III17cone := by
  simp only [III17, III17cone, Set.mem_ofPred_eq, mul_one]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1.symm, h2.symm, h3.symm⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1.symm, h2.symm, h3.symm⟩

/-- `V1cone a` is a cone (the equation is homogeneous of degree 4). -/
theorem V1cone_isCone (a : k) : IsCone k (V1cone a) := by
  rintro c ⟨u, v, w, t⟩ hc
  simp only [V1cone, Set.mem_ofPred_eq, Prod.smul_mk, smul_eq_mul]
  have h4 : c ^ 4 ≠ 0 := pow_ne_zero 4 hc
  constructor
  · intro h; apply mul_left_cancel₀ h4; linear_combination h
  · intro h; linear_combination c ^ 4 * h

/-- `0 ∈ V1cone a`. -/
theorem zero_mem_V1cone (a : k) : (0 : k × k × k × k) ∈ V1cone a := by
  simp [V1cone]

/-- `III17cone` is a cone (the equations are homogeneous of degree 2). -/
theorem III17cone_isCone : IsCone k (III17cone (k := k)) := by
  rintro c ⟨x, y, z, u, v, w⟩ hc
  simp only [III17cone, Set.mem_ofPred_eq, Prod.smul_mk, smul_eq_mul]
  have h2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  constructor
  · rintro ⟨h1, h2', h3⟩
    refine ⟨?_, ?_, ?_⟩ <;> apply mul_left_cancel₀ h2
    · linear_combination h1
    · linear_combination h2'
    · linear_combination h3
  · rintro ⟨h1, h2', h3⟩
    exact ⟨by linear_combination c ^ 2 * h1, by linear_combination c ^ 2 * h2',
      by linear_combination c ^ 2 * h3⟩

/-- `0 ∈ III17cone`. -/
theorem zero_mem_III17cone : (0 : k × k × k × k × k × k) ∈ III17cone (k := k) := by
  simp [III17cone]

/-! ## Counting by fibres -/

/-- The number of square roots of `a` in a finite ring. -/
def nsq {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] (a : R) : ℕ :=
  (Finset.univ.filter (fun u : R => u ^ 2 = a)).card

/-- Three independent square roots:
`#{(u, v, w) | u² = a, v² = b, w² = c} = nsq a · nsq b · nsq c`. -/
theorem sum_sqrt3 {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] (a b c : R) :
    (∑ u : R, ∑ v : R, ∑ w : R, if u ^ 2 = a ∧ v ^ 2 = b ∧ w ^ 2 = c then 1 else 0) =
      nsq a * nsq b * nsq c := by
  simp only [nsq, Finset.card_filter]
  rw [mul_assoc, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs <;> simp_all

/-- The points of the affine cone of III.17, counted by fibres over `(x, y, z)`. -/
theorem card_III17cone [Fintype k] [DecidableEq k] :
    Nat.card (III17cone (k := k)) = ∑ q : k × k × k,
      nsq (q.1 * q.2.1 + q.1 * q.2.2 + q.2.1 * q.2.2) * nsq (q.1 * q.2.1 + q.1 * q.2.2) *
        nsq (q.1 * q.2.1 + q.2.1 * q.2.2) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => ?_
  exact sum_sqrt3 _ _ _

/-! ## The counts -/

/-- `5` is prime, so `ZMod 5` is a field. -/
instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩
/-- `11` is prime, so `ZMod 11` is a field. -/
instance fact_prime_eleven : Fact (Nat.Prime 11) := ⟨by norm_num⟩

/-- The affine cone of `V1cone 12` over `𝔽₁₁` has `1 + 10 · 141` points (kernel computation,
by enumeration). -/
theorem card_V1cone_11 : Nat.card (V1cone (12 : ZMod 11)) = 1 + 10 * 141 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide +kernel

/-- The affine cone of `V1cone 12` over `𝔽₅` has `1 + 4 · 41` points. -/
theorem card_V1cone_5 : Nat.card (V1cone (12 : ZMod 5)) = 1 + 4 * 41 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide +kernel

/-- The affine cone of `III17cone` over `𝔽₁₁` has `1 + 10 · 155` points (by fibres, kernel
computation). -/
theorem card_III17cone_11 : Nat.card (III17cone (k := ZMod 11)) = 1 + 10 * 155 := by
  rw [card_III17cone]
  decide +kernel

/-- The affine cone of `III17cone` over `𝔽₅` has `1 + 4 · 45` points. -/
theorem card_III17cone_5 : Nat.card (III17cone (k := ZMod 5)) = 1 + 4 * 45 := by
  rw [card_III17cone]
  decide +kernel

/-- Comp. G7: `#V.1(𝔽₁₁) = 141`, for the model `V1cone 12` in `ℙ³`. -/
theorem V1_card_11 : Nat.card (projVar (ZMod 11) (V1cone (12 : ZMod 11))) = 141 := by
  have h := card_cone (V1cone_isCone (12 : ZMod 11)) (zero_mem_V1cone _)
  rw [card_V1cone_11, Nat.card_zmod] at h
  omega

/-- Comp. G7: `#V.1(𝔽₅) = 41`. -/
theorem V1_card_5 : Nat.card (projVar (ZMod 5) (V1cone (12 : ZMod 5))) = 41 := by
  have h := card_cone (V1cone_isCone (12 : ZMod 5)) (zero_mem_V1cone _)
  rw [card_V1cone_5, Nat.card_zmod] at h
  omega

/-- Comp. G7: `#III.17(𝔽₁₁) = 155`, for the model `III17cone` in `ℙ⁵`. -/
theorem III17_card_11 : Nat.card (projVar (ZMod 11) (III17cone (k := ZMod 11))) = 155 := by
  have h := card_cone (III17cone_isCone (k := ZMod 11)) zero_mem_III17cone
  rw [card_III17cone_11, Nat.card_zmod] at h
  omega

/-- Comp. G7: `#III.17(𝔽₅) = 45`. -/
theorem III17_card_5 : Nat.card (projVar (ZMod 5) (III17cone (k := ZMod 5))) = 45 := by
  have h := card_cone (III17cone_isCone (k := ZMod 5)) zero_mem_III17cone
  rw [card_III17cone_5, Nat.card_zmod] at h
  omega

end Arithmetica
