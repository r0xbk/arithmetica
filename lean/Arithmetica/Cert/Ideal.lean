import Arithmetica.Cert.Strata

/-!
# Vanishing certificates (plan item 15, Cert. C–G)

The certificates for the singular loci that are not finite, and for the naive models, are made of
one kind of identity: `D · g^e = Σ cⱼ Tⱼ` with an integer `D ≠ 0` (a `PowCert`), which shows that
`g` vanishes wherever all `Tⱼ` do. This file has

* `PowCert` and `PowCert.eq_zero`;
* `choices` and `exists_forall_eq_zero_of_choices`: if every product of one element from each
  list `Lᵢ` vanishes, then all elements of one list vanish (in a domain); `prodsOk` checks a
  `PowCert` for each such product, which shows `V(T) ⊆ ⋃ᵢ V(Lᵢ)`;
* `memOk`: a multiple `D · T` of every `T` is a combination of the `Pₗ`, which shows
  `V(P) ⊆ V(T)`;
* `Model.exists_stratum_of_isSing`: a nonzero singular point is a nonzero multiple of a singular
  point on one of the strata `x₀ = ⋯ = x_{k-1} = 0`, `x_k = 1`.

All identities hold over `ℤ`; they are checked by the kernel (`idCheck`) and used over fields of
characteristic 0.
-/

open Lean.Grind.CommRing

namespace Arithmetica.Cert

variable {K : Type*}

/-! ### Lists of certificates -/

/-- `f aᵢ bᵢ` for all pairs, and the lists have the same length. -/
def allTwo {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => f a b && allTwo f as bs
  | _, _ => false

/-- `allTwo` gives each element of the first list a partner in the second. -/
theorem exists_of_allTwo {α β : Type} {f : α → β → Bool} :
    ∀ {as : List α} {bs : List β}, allTwo f as bs = true → ∀ a ∈ as, ∃ b ∈ bs, f a b = true
  | [], [], _, a, ha => by simp at ha
  | a :: as, b :: bs, h, a', ha' => by
    simp only [allTwo, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ha' with rfl | ha'
    · exact ⟨b, List.mem_cons_self .., h.1⟩
    · obtain ⟨b', hb', h'⟩ := exists_of_allTwo h.2 a' ha'
      exact ⟨b', List.mem_cons_of_mem _ hb', h'⟩
  | [], _ :: _, h, _, _ => by simp [allTwo] at h
  | _ :: _, [], h, _, _ => by simp [allTwo] at h

/-- `allTwo` gives each element of the second list a partner in the first. -/
theorem exists_of_allTwo' {α β : Type} {f : α → β → Bool} :
    ∀ {as : List α} {bs : List β}, allTwo f as bs = true → ∀ b ∈ bs, ∃ a ∈ as, f a b = true
  | [], [], _, b, hb => by simp at hb
  | a :: as, b :: bs, h, b', hb' => by
    simp only [allTwo, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hb' with rfl | hb'
    · exact ⟨a, List.mem_cons_self .., h.1⟩
    · obtain ⟨a', ha', h'⟩ := exists_of_allTwo' h.2 b' hb'
      exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩
  | [], _ :: _, h, _, _ => by simp [allTwo] at h
  | _ :: _, [], h, _, _ => by simp [allTwo] at h

/-! ### Powers in an ideal -/

/-- A certificate that `g` vanishes on the common zeros of generators `T`:
`D · g^e = Σ cofsⱼ Tⱼ` with `D ≠ 0`. With `g = 1` it shows that the `T` have no common zero. -/
structure PowCert where
  /-- The exponent. -/
  e : ℕ
  /-- The nonzero constant. -/
  D : ℤ
  /-- The cofactors, one for each generator. -/
  cofs : List Expr

/-- The identity `D · g^e = Σ cofsⱼ Tⱼ`, and `D ≠ 0`. -/
noncomputable def PowCert.ok (C : PowCert) (g : Expr) (Ts : List Expr) : Bool :=
  (C.D != 0) && idCheck (.mul (.num C.D) (.pow g C.e)) (sumProd C.cofs Ts)

/-- A checked `PowCert`: `g` vanishes where all `T` vanish (characteristic 0). -/
theorem PowCert.eq_zero [CommRing K] [IsDomain K] [CharZero K] {C : PowCert} {g : Expr}
    {Ts : List Expr} (h : C.ok g Ts = true) {ctx : Context K}
    (hT : ∀ T ∈ Ts, T.denote ctx = 0) : g.denote ctx = 0 := by
  simp only [PowCert.ok, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  have h1 := eq_of_idCheck h.2 ctx
  rw [denote_sumProd _ _ _ hT, denote_mul, denote_num, denote_pow] at h1
  exact (pow_eq_zero_iff'.1 ((mul_eq_zero.1 h1).resolve_left (by exact_mod_cast h.1))).1

/-- A checked `PowCert` for `g = 1`: the generators `T` have no common zero. -/
theorem PowCert.not_forall [CommRing K] [IsDomain K] [CharZero K] {C : PowCert}
    {Ts : List Expr} (h : C.ok (.num 1) Ts = true) (ctx : Context K) :
    ¬ ∀ T ∈ Ts, T.denote ctx = 0 := fun hT => by
  have := PowCert.eq_zero h hT
  simp at this

/-! ### Unions -/

/-- All lists that take one element from each list of `Ls`, in order. -/
def choices {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | L :: Ls => L.flatMap fun a => (choices Ls).map (a :: ·)

/-- Prepending an element of `L` to a choice from `Ls` gives a choice from `L :: Ls`. -/
theorem cons_mem_choices {α : Type} {a : α} {L : List α} {Ls : List (List α)} {c : List α}
    (ha : a ∈ L) (hc : c ∈ choices Ls) : a :: c ∈ choices (L :: Ls) := by
  simp only [choices, List.mem_flatMap, List.mem_map]
  exact ⟨a, ha, c, hc, rfl⟩

/-- If every product of one element from each list of `Ls` vanishes, then all elements of one
of the lists vanish (in a domain). -/
theorem exists_forall_eq_zero_of_choices [CommRing K] [IsDomain K] (ctx : Context K) :
    ∀ Ls : List (List Expr), (∀ c ∈ choices Ls, (prodE c).denote ctx = 0) →
      ∃ L ∈ Ls, ∀ g ∈ L, g.denote ctx = 0
  | [], h => by
    have := h [] (by simp [choices])
    simp [prodE] at this
  | L :: Ls, h => by
    by_cases hL : ∀ g ∈ L, g.denote ctx = 0
    · exact ⟨L, List.mem_cons_self .., hL⟩
    · push Not at hL
      obtain ⟨g, hg, hg0⟩ := hL
      obtain ⟨L', hL', h'⟩ := exists_forall_eq_zero_of_choices ctx Ls fun c hc => by
        have := h (g :: c) (cons_mem_choices hg hc)
        change g.denote ctx * (prodE c).denote ctx = 0 at this
        exact (mul_eq_zero.1 this).resolve_left hg0
      exact ⟨L', List.mem_cons_of_mem _ hL', h'⟩

/-- A `PowCert` relative to `Ts` for each product of one element from each list of `Ls`, in the
order of `choices Ls`. -/
noncomputable def prodsOk (Ls : List (List Expr)) (Ts : List Expr) (Cs : List PowCert) : Bool :=
  allTwo (fun c C => C.ok (prodE c) Ts) (choices Ls) Cs

/-- Checked product certificates: where all `T` vanish, all elements of one of the lists of `Ls`
vanish. So `V(T) ⊆ ⋃ V(Lᵢ)`. -/
theorem exists_of_prodsOk [CommRing K] [IsDomain K] [CharZero K] {Ls : List (List Expr)}
    {Ts : List Expr} {Cs : List PowCert} (h : prodsOk Ls Ts Cs = true) {ctx : Context K}
    (hT : ∀ T ∈ Ts, T.denote ctx = 0) : ∃ L ∈ Ls, ∀ g ∈ L, g.denote ctx = 0 :=
  exists_forall_eq_zero_of_choices ctx Ls fun c hc => by
    obtain ⟨C, -, hC⟩ := exists_of_allTwo h c hc
    exact PowCert.eq_zero hC hT

/-- Every `T` is in the ideal of the `P`: a `PowCert` relative to the `P` for each `T` (with
`e = 1`, `D · T = Σ cofsₗ Pₗ`). -/
noncomputable def memOk (Ts Ps : List Expr) (Cs : List PowCert) : Bool :=
  allTwo (fun T C => C.ok T Ps) Ts Cs

/-- Checked memberships: where all `P` vanish, all `T` vanish. So `V(P) ⊆ V(T)`. -/
theorem forall_eq_zero_of_memOk [CommRing K] [IsDomain K] [CharZero K] {Ts Ps : List Expr}
    {Cs : List PowCert} (h : memOk Ts Ps Cs = true) {ctx : Context K}
    (hP : ∀ P ∈ Ps, P.denote ctx = 0) : ∀ T ∈ Ts, T.denote ctx = 0 := fun T hT => by
  obtain ⟨C, -, hC⟩ := exists_of_allTwo h T hT
  exact PowCert.eq_zero hC hP

/-! ### Strata -/

namespace Model

/-- The generators of the singular locus on the stratum `k`. -/
noncomputable def sgens (M : Model) (k : ℕ) : List Expr := M.gens.map (subst (stratumSub k))

/-- A nonzero point is a nonzero multiple of a point on one of the strata. -/
theorem exists_stratum [Field K] {l : List K} (h0 : ∃ i, ∃ hi : i < l.length, l[i] ≠ 0) :
    ∃ k < l.length, ∃ c : K, c ≠ 0 ∧ OnStratum k (ctxOf (l.map (c * ·))) := by
  classical
  let k := Nat.find h0
  obtain ⟨hkl, hk0⟩ := Nat.find_spec h0
  have hlt : ∀ j < k, ∀ hj : j < l.length, l[j] = 0 := fun j hj hjl => by
    by_contra h; exact Nat.find_min h0 hj ⟨hjl, h⟩
  have hget : ∀ j (hj : j < l.length), Var.denote (ctxOf (l.map (l[k]⁻¹ * ·))) j =
      l[k]⁻¹ * l[j] := fun j hj => by
    rw [var_denote_ctxOf _ j (by simpa using hj)]; simp
  refine ⟨k, hkl, l[k]⁻¹, inv_ne_zero hk0,
    fun j hj => by rw [hget j (by omega), hlt j hj (by omega), mul_zero], ?_⟩
  rw [hget k hkl]; exact inv_mul_cancel₀ hk0

/-- At a nonzero singular point, the generators of a stratum vanish at a nonzero multiple, and so
do the substituted homogeneous expressions `E` that vanish at the point. -/
theorem exists_stratum_of_isSing [Field K] {M : Model} (hM : M.ok = true) {Es : List Expr}
    (hE : ∀ e ∈ Es, isHomog (toPolyK e) = true) {l : List K} (hl : l.length = M.n)
    (h0 : ∃ i, ∃ hi : i < l.length, l[i] ≠ 0) (hS : M.IsSing (ctxOf l))
    (hEs : ∀ e ∈ Es, e.denote (ctxOf l) = 0) :
    ∃ k < M.n, ∃ c : K, c ≠ 0 ∧ OnStratum k (ctxOf (l.map (c * ·))) ∧
      ∀ T ∈ M.sgens k ++ Es.map (subst (stratumSub k)), T.denote (ctxOf (l.map (c * ·))) = 0 := by
  obtain ⟨k, hk, c, hc, hs⟩ := exists_stratum h0
  refine ⟨k, hl ▸ hk, c, hc, hs, fun T hT => ?_⟩
  rcases List.mem_append.1 hT with hT | hT
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hT
    rw [denote_subst _ (denote_stratumSub hs)]
    exact (isSing_map_iff hM hc l).2 hS g hg
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hT
    rw [denote_subst _ (denote_stratumSub hs)]
    exact (denote_scale_eq_zero (hE e he) hc l).2 (hEs e he)

end Model

end Arithmetica.Cert
