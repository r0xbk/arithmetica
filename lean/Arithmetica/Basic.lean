import Mathlib

/-!
# Birational maps at the level of points

The inventory (`arithmetica-inventory.typ`) proves most of its rationality and birationality
claims by explicit maps given by rational functions. This file fixes how such a claim is stated.

`IsBirat S U T V φ ψ` says that `φ` and `ψ` are mutually inverse bijections between `S ∩ U` and
`T ∩ V`. In the applications, `S` and `T` are solution sets of polynomial systems over a field
`K`, `U` and `V` are the loci where certain explicit polynomials do not vanish (there the rational
functions defining `φ` and `ψ` are defined), and the proofs are `field_simp`, `ring` and
`linear_combination`. A rational parametrization is the case `S = Set.univ`: `IsRatParam`.

The statements hold for every field `K`, sometimes under hypotheses such as `(2 : K) ≠ 0` or the
existence of an element `i` with `i ^ 2 = -1`; so they hold over `ℚ`, over number fields and over
`ℚ̄` at once. They are the explicit content of the birationality claims of the article. What is
not formalized is that the excluded loci are small (proper closed subsets of irreducible
varieties); this is evident from the formulas.
-/

namespace Arithmetica

/-- `IsBirat S U T V φ ψ`: the maps `φ` and `ψ` are mutually inverse bijections between `S ∩ U`
and `T ∩ V`. -/
structure IsBirat {X Y : Type*} (S U : Set X) (T V : Set Y) (φ : X → Y) (ψ : Y → X) :
    Prop where
  /-- `φ` maps `S ∩ U` into `T ∩ V`. -/
  mapsTo : Set.MapsTo φ (S ∩ U) (T ∩ V)
  /-- `ψ` maps `T ∩ V` into `S ∩ U`. -/
  mapsTo_inv : Set.MapsTo ψ (T ∩ V) (S ∩ U)
  /-- `ψ ∘ φ` is the identity on `S ∩ U`. -/
  left_inv : Set.LeftInvOn ψ φ (S ∩ U)
  /-- `φ ∘ ψ` is the identity on `T ∩ V`. -/
  right_inv : Set.LeftInvOn φ ψ (T ∩ V)

/-- `IsRatParam U T V φ ψ`: the parameters in `U` correspond bijectively, by `φ` and its inverse
`ψ`, to the solutions in `T ∩ V`. -/
abbrev IsRatParam {P X : Type*} (U : Set P) (T V : Set X) (φ : P → X) (ψ : X → P) : Prop :=
  IsBirat Set.univ U T V φ ψ

namespace IsBirat

variable {X Y Z : Type*} {S U : Set X} {T V : Set Y} {φ : X → Y} {ψ : Y → X}

/-- The underlying bijection between `S ∩ U` and `T ∩ V`. -/
theorem bijOn (h : IsBirat S U T V φ ψ) : Set.BijOn φ (S ∩ U) (T ∩ V) :=
  Set.InvOn.bijOn ⟨h.left_inv, h.right_inv⟩ h.mapsTo h.mapsTo_inv

/-- The inverse correspondence. -/
theorem symm (h : IsBirat S U T V φ ψ) : IsBirat T V S U ψ φ :=
  ⟨h.mapsTo_inv, h.mapsTo, h.right_inv, h.left_inv⟩

/-- Composition with an isomorphism `f` (inverse `g`) that takes the solution set `T` to `T'`. -/
theorem comp_iso {T' : Set Z} {f : Y → Z} {g : Z → Y} (h : IsBirat S U T V φ ψ)
    (hgf : ∀ y, g (f y) = y) (hfg : ∀ z, f (g z) = z) (hT : ∀ y, y ∈ T ↔ f y ∈ T') :
    IsBirat S U T' (g ⁻¹' V) (f ∘ φ) (ψ ∘ g) := by
  refine ⟨fun x hx => ?_, fun z hz => ?_, fun x hx => ?_, fun z hz => ?_⟩
  · -- `φ x` lies in `T ∩ V`, so `f (φ x)` lies in `T'` and goes back into `V`
    obtain ⟨hT1, hV1⟩ := h.mapsTo hx
    exact ⟨(hT _).1 hT1, by simpa [Set.mem_preimage, hgf] using hV1⟩
  · -- `g z` lies in `T ∩ V`
    have hz' : g z ∈ T ∩ V := ⟨(hT _).2 (by simpa [hfg] using hz.1), hz.2⟩
    exact h.mapsTo_inv hz'
  · simp only [Function.comp_apply, hgf]
    exact h.left_inv hx
  · have hz' : g z ∈ T ∩ V := ⟨(hT _).2 (by simpa [hfg] using hz.1), hz.2⟩
    simp only [Function.comp_apply, h.right_inv hz', hfg]

/-- Composition. The open sets of the composite are those points where both maps are defined:
`U ∩ φ⁻¹(V')` on the source, `W ∩ ψ'⁻¹(V)` on the target. -/
theorem trans {R : Set Z} {V' : Set Y} {W' : Set Z} {φ' : Y → Z} {ψ' : Z → Y}
    (h : IsBirat S U T V φ ψ) (h' : IsBirat T V' R W' φ' ψ') :
    IsBirat S (U ∩ φ ⁻¹' V') R (W' ∩ ψ' ⁻¹' V) (φ' ∘ φ) (ψ ∘ ψ') := by
  refine ⟨fun x hx => ?_, fun z hz => ?_, fun x hx => ?_, fun z hz => ?_⟩
  · obtain ⟨hT, hV⟩ := h.mapsTo ⟨hx.1, hx.2.1⟩
    obtain ⟨hR, hW⟩ := h'.mapsTo ⟨hT, hx.2.2⟩
    refine ⟨hR, hW, ?_⟩
    simpa [Set.mem_preimage, h'.left_inv ⟨hT, hx.2.2⟩] using hV
  · obtain ⟨hT, hV'⟩ := h'.mapsTo_inv ⟨hz.1, hz.2.1⟩
    obtain ⟨hS, hU⟩ := h.mapsTo_inv ⟨hT, hz.2.2⟩
    refine ⟨hS, hU, ?_⟩
    simpa [Set.mem_preimage, h.right_inv ⟨hT, hz.2.2⟩] using hV'
  · obtain ⟨hT, -⟩ := h.mapsTo ⟨hx.1, hx.2.1⟩
    simp only [Function.comp_apply, h'.left_inv ⟨hT, hx.2.2⟩, h.left_inv ⟨hx.1, hx.2.1⟩]
  · obtain ⟨hT, -⟩ := h'.mapsTo_inv ⟨hz.1, hz.2.1⟩
    simp only [Function.comp_apply, h.right_inv ⟨hT, hz.2.2⟩, h'.right_inv ⟨hz.1, hz.2.1⟩]

/-- Constructing a birational correspondence when the open set `V` of the target is described as
"`ψ` is defined and lands in `U`", as in `IsRatParam.of_inv`, but with a source `S` that need not
be everything: then also `ψ` has to land in `S`. -/
theorem of_inv {U' : Set X} {V₀ : Set Y} (h1 : ∀ p ∈ S, p ∈ U' → φ p ∈ T ∧ φ p ∈ V₀)
    (h2 : ∀ p ∈ S, p ∈ U' → ψ (φ p) = p) (h3 : ∀ x ∈ T, x ∈ V₀ → ψ x ∈ U' → ψ x ∈ S)
    (h4 : ∀ x ∈ T, x ∈ V₀ → ψ x ∈ U' → φ (ψ x) = x) :
    IsBirat S U' T (V₀ ∩ ψ ⁻¹' U') φ ψ := by
  refine ⟨fun p hp => ?_, fun x hx => ⟨h3 x hx.1 hx.2.1 hx.2.2, hx.2.2⟩,
    fun p hp => h2 p hp.1 hp.2, fun x hx => h4 x hx.1 hx.2.1 hx.2.2⟩
  obtain ⟨hT, hV⟩ := h1 p hp.1 hp.2
  exact ⟨hT, hV, by simpa [Set.mem_preimage, h2 p hp.1 hp.2] using hp.2⟩

end IsBirat

/-- Constructing a rational parametrization when the open set `V` of solutions is described as
"`ψ` is defined and lands in `U`": it suffices that `φ` maps `U` to solutions in `V₀`, that
`ψ ∘ φ = id` on `U`, and that `φ ∘ ψ = id` on the solutions in `V₀` that `ψ` maps into `U`. -/
theorem IsRatParam.of_inv {P X : Type*} {U : Set P} {T V₀ : Set X} {φ : P → X} {ψ : X → P}
    (h1 : ∀ p ∈ U, φ p ∈ T ∧ φ p ∈ V₀) (h2 : ∀ p ∈ U, ψ (φ p) = p)
    (h3 : ∀ x ∈ T, x ∈ V₀ → ψ x ∈ U → φ (ψ x) = x) :
    IsRatParam U T (V₀ ∩ ψ ⁻¹' U) φ ψ := by
  refine ⟨fun p hp => ?_, fun x hx => ⟨trivial, hx.2.2⟩, fun p hp => h2 p hp.2,
    fun x hx => h3 x hx.1 hx.2.1 hx.2.2⟩
  obtain ⟨hT, hV⟩ := h1 p hp.2
  exact ⟨hT, hV, by simpa [Set.mem_preimage, h2 p hp.2] using hp.2⟩

/-- `4 ≠ 0` in a field of characteristic not 2. -/
theorem four_ne_zero_of_two {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) : (4 : K) ≠ 0 := by
  have : (4 : K) = 2 * 2 := by norm_num
  rw [this]; exact mul_ne_zero h2 h2

end Arithmetica
