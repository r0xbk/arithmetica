import Arithmetica.Cert.Model

/-!
# Singularity certificates, stratum by stratum (plan item 15)

A `StratumCert` for the stratum `x₀ = ⋯ = x_{k-1} = 0`, `x_k = 1` of a model `M` consists of

* an *eliminant identity* `D · ∏ₒ qₒ(L)^{eₒ} = Σ cⱼ Tⱼ`, where `L` is a linear form, the `qₒ` are
  polynomials in one variable `a` (one for each orbit `o`), and the `Tⱼ` are the generators of the
  singular locus with `x₀, …, x_{k-1} = 0` and `x_k = 1` substituted; so at a singular point of the
  stratum some `qₒ` vanishes at `a = L(x)`;
* for each orbit, a point `P(a)` with polynomial coordinates (`P_i = 0` for `i < k`, `P_k = dd`),
  *coordinate identities* `D_i (dd · x_i - P_i(a))^{e_i} = Σ cⱼ Tⱼ + c (L - a) + q(a) R_i` for the
  free coordinates, which force `x = P(a)/dd`, and *membership identities* `g(P(a)) = R_g(a) q(a)`
  for every generator `g`, which show that `P(α)` is singular for every root `α` of `q`.

An empty stratum is the case without orbits: then the eliminant identity reads `D = Σ cⱼ Tⱼ`.
All identities are checked by the kernel (`idCheckP`), modulo the characteristic `M.p` of the
model (`0` except for Cert. J). The constants `D`, `D_i`, `dd` must not be divisible by `M.p`.
`StratumCert.isSing_iff` describes the singular points of a stratum, and
`Model.isSing_iff_of_certs` all singular points of `V(F) ⊆ ℙ^{n-1}`, over every field of
characteristic `M.p`: they are the points `c · P(α)` with `q(α) = 0`.
-/

open Lean.Grind.CommRing
open Lean (RArray)

namespace Arithmetica.Cert

variable {K : Type*}

/-! ### Sums and products of expressions -/

/-- `Σ cⱼ gⱼ`, each product with the (small) generator first. -/
noncomputable def sumProd : List Expr → List Expr → Expr
  | c :: cs, g :: gs => .add (.mul g c) (sumProd cs gs)
  | _, _ => .num 0

/-- `Σ cⱼ gⱼ` vanishes where all `gⱼ` vanish. -/
theorem denote_sumProd [CommRing K] (ctx : Context K) :
    ∀ (cs gs : List Expr), (∀ g ∈ gs, g.denote ctx = 0) → (sumProd cs gs).denote ctx = 0
  | c :: cs, g :: gs, h => by
    change g.denote ctx * c.denote ctx + (sumProd cs gs).denote ctx = 0
    rw [h g (by simp), denote_sumProd ctx cs gs fun g' hg' => h g' (by simp [hg'])]; simp
  | [], _, _ => by simp [sumProd]
  | _ :: _, [], _ => by simp [sumProd]

/-- The product of a list of expressions. -/
noncomputable def prodE : List Expr → Expr
  | [] => .num 1
  | e :: es => .mul e (prodE es)

/-- In a domain a product vanishes only if a factor does. -/
theorem exists_of_prodE [CommRing K] [IsDomain K] (ctx : Context K) :
    ∀ (es : List Expr), (prodE es).denote ctx = 0 → ∃ e ∈ es, e.denote ctx = 0
  | [], h => by simp [prodE] at h
  | e :: es, h => by
    change e.denote ctx * (prodE es).denote ctx = 0 at h
    rcases mul_eq_zero.1 h with h | h
    · exact ⟨e, by simp, h⟩
    · obtain ⟨e', he', h'⟩ := exists_of_prodE ctx es h
      exact ⟨e', by simp [he'], h'⟩

/-- `f gᵢ Rᵢ` for all pairs, and the lists have the same length. -/
def allPairs (f : Expr → Expr → Bool) : List Expr → List Expr → Bool
  | [], [] => true
  | g :: gs, R :: Rs => f g R && allPairs f gs Rs
  | _, _ => false

/-- `allPairs` gives each generator its quotient. -/
theorem exists_of_allPairs {f : Expr → Expr → Bool} :
    ∀ {gs Rs : List Expr}, allPairs f gs Rs = true → ∀ g ∈ gs, ∃ R, f g R = true
  | [], [], _, g, hg => by simp at hg
  | g :: gs, R :: Rs, h, g', hg' => by
    simp only [allPairs, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hg' with rfl | hg'
    · exact ⟨R, h.1⟩
    · exact exists_of_allPairs h.2 g' hg'
  | [], _ :: _, h, _, _ => by simp [allPairs] at h
  | _ :: _, [], h, _, _ => by simp [allPairs] at h

/-! ### Polynomials in one variable -/

/-- The value of `p` at `a = α`: every variable of `p` stands for `a`. -/
noncomputable def ev1 [CommRing K] (p : Expr) (α : K) : K := p.denote (.leaf α)

/-- `p(a)` with `a` the variable `n`. -/
noncomputable def lift (n : ℕ) (p : Expr) : Expr := subst (fun _ => .var n) p

/-- `lift n p` is `p` evaluated at the variable `n`. -/
theorem denote_lift [CommRing K] (n : ℕ) (p : Expr) (ctx : Context K) :
    (lift n p).denote ctx = ev1 p (Var.denote ctx n) :=
  denote_subst _ (fun _ => rfl) p

/-- `p(L)`. -/
theorem denote_subst_const [CommRing K] (L p : Expr) (ctx : Context K) :
    (subst (fun _ => L) p).denote ctx = ev1 p (L.denote ctx) :=
  denote_subst _ (fun _ => rfl) p

/-! ### Characteristic -/

/-- In characteristic `p`, an integer that `p` does not divide is nonzero. -/
theorem intCast_ne_zero_of_emod [AddGroupWithOne K] {p : ℕ} [CharP K p] {D : ℤ}
    (h : D % (p : ℤ) ≠ 0) : (D : K) ≠ 0 := by
  rwa [Ne, CharP.intCast_eq_zero_iff K p, Int.dvd_iff_emod_eq_zero]

/-- In characteristic `p`, `p = 0`. -/
theorem intCast_char_eq_zero [AddGroupWithOne K] (p : ℕ) [CharP K p] : ((p : ℤ) : K) = 0 := by
  rw [Int.cast_natCast]; exact CharP.cast_eq_zero K p

/-! ### Certificates -/

/-- The certificate that pins down the free coordinate `x_i` of an orbit:
`D (dd · x_i - P_i(a))^e = Σ cofsⱼ Tⱼ + cofs_last (L - a) + q(a) R`. -/
structure CoordCert where
  /-- The exponent. -/
  e : ℕ
  /-- The nonzero constant. -/
  D : ℤ
  /-- The cofactors of the stratum generators and of `L - a`. -/
  cofs : List Expr
  /-- The quotient by `q(a)`. -/
  R : Expr

/-- An orbit of singular points `P(α)`, `q(α) = 0`. -/
structure Orbit where
  /-- The minimal polynomial `q(a)` (all variables stand for `a`). -/
  q : Expr
  /-- The exponent of `q` in the eliminant. -/
  e : ℕ
  /-- The coordinate `x_k` of `P`. -/
  dd : ℤ
  /-- The coordinates `x_{k+1}, …, x_{n-1}` of `P`, polynomials in `a`. -/
  pf : List Expr
  /-- The coordinate certificates, for `x_{k+1}, …, x_{n-1}`. -/
  coords : List CoordCert
  /-- The quotients `R_g` with `g(P(a)) = R_g(a) q(a)`, one for each generator `g`. -/
  memR : List Expr

/-- The certificate for the stratum `k`. -/
structure StratumCert where
  /-- The stratum `x₀ = ⋯ = x_{k-1} = 0`, `x_k = 1`. -/
  k : ℕ
  /-- The linear form `L` (`.num 0` for an empty stratum). -/
  L : Expr
  /-- The nonzero constant of the eliminant identity. -/
  D : ℤ
  /-- The cofactors of the eliminant identity, one for each generator. -/
  cofs : List Expr
  /-- The orbits of singular points (none for an empty stratum). -/
  orbits : List Orbit

/-- The default coordinate certificate, which never checks. -/
def CoordCert.none : CoordCert := ⟨0, 0, [], .num 0⟩

namespace Model

/-- The model is checkable: its generators are in the variables `x₀, …, x_{n-1}` and homogeneous. -/
noncomputable def ok (M : Model) : Bool :=
  M.gens.all fun g => varsLt M.n g && isHomog (toPolyK g)

end Model

namespace StratumCert

variable (M : Model) (C : StratumCert)

/-- The generators on the stratum. -/
noncomputable def sgens : List Expr := M.gens.map (subst (stratumSub C.k))

/-- The coordinate `x_i` of the points `P(a)` of an orbit. -/
noncomputable def ptE (o : Orbit) (i : ℕ) : Expr :=
  if i < C.k then .num 0 else if i = C.k then .num o.dd else o.pf.getD (i - C.k - 1) (.num 0)

/-- The eliminant identity. -/
noncomputable def elimOk : Bool :=
  (C.D % (M.p : ℤ) != 0) && varsLt M.n C.L &&
    idCheckP M.p
      (.mul (.num C.D) (prodE (C.orbits.map fun o => .pow (subst (fun _ => C.L) o.q) o.e)))
      (sumProd C.cofs (C.sgens M))

/-- The coordinate identity for `x_i`. -/
noncomputable def coordOk (o : Orbit) (i : ℕ) (cc : CoordCert) : Bool :=
  (cc.D % (M.p : ℤ) != 0) &&
    idCheckP M.p
      (.mul (.num cc.D) (.pow (.sub (.mul (.num o.dd) (.var i)) (lift M.n (C.ptE o i))) cc.e))
      (.add (sumProd cc.cofs (C.sgens M ++ [.sub C.L (.var M.n)])) (.mul (lift M.n o.q) cc.R))

/-- The membership identities. -/
noncomputable def memOk (o : Orbit) : Bool :=
  allPairs (fun g R => idCheckP M.p (subst (C.ptE o) g) (.mul R o.q)) M.gens o.memR

/-- All identities of an orbit. -/
noncomputable def orbitOk (o : Orbit) : Bool :=
  (o.dd % (M.p : ℤ) != 0) &&
    ((List.range (M.n - C.k - 1)).all fun t =>
      C.coordOk M o (C.k + 1 + t) (o.coords.getD t CoordCert.none)) &&
    C.memOk M o

variable {M C}

/-- The points `P(α)` with `q(α) = 0` are singular, in every ring in which `M.p = 0`. -/
theorem isSing_pt [CommRing K] {o : Orbit} (hm : C.memOk M o = true) (hM : M.ok = true)
    (hp : ((M.p : ℤ) : K) = 0) {α : K} (hq : ev1 o.q α = 0) :
    M.IsSing (ctxOf ((List.range M.n).map fun i => ev1 (C.ptE o i) α)) := by
  intro g hg
  obtain ⟨R, hR⟩ := exists_of_allPairs hm g hg
  have hv : varsLt M.n g = true := by
    have := List.all_eq_true.1 hM g hg
    rw [Bool.and_eq_true] at this; exact this.1
  have h1 := eq_of_idCheckP hR hp (.leaf α)
  rw [denote_subst_lt (n := M.n) _ (ctx' := ctxOf ((List.range M.n).map fun i => ev1 (C.ptE o i) α))
    (fun v hv => by rw [var_denote_ctxOf _ _ (by simpa using hv)]; simp; rfl) g hv] at h1
  rw [h1, denote_mul]
  change _ * ev1 o.q α = 0
  rw [hq, mul_zero]

/-- Scaling by a nonzero constant preserves singularity. -/
theorem _root_.Arithmetica.Cert.Model.isSing_map_iff [CommRing K] [IsDomain K] {M : Model}
    (hM : M.ok = true) {c : K} (hc : c ≠ 0) (l : List K) :
    M.IsSing (ctxOf (l.map (c * ·))) ↔ M.IsSing (ctxOf l) := by
  refine forall₂_congr fun g hg => ?_
  have := List.all_eq_true.1 hM g hg
  rw [Bool.and_eq_true] at this
  exact denote_scale_eq_zero this.2 hc l

/-- The singular points on the stratum `k`, over a field of characteristic `M.p`: the points with
`dd · x = P(α)` for an orbit and a root `α` of its `q`. -/
theorem isSing_iff [Field K] [CharP K M.p] (hM : M.ok = true) (hE : C.elimOk M = true)
    (hO : ∀ o ∈ C.orbits, C.orbitOk M o = true) {l : List K} (hl : l.length = M.n)
    (hs : OnStratum C.k (ctxOf l)) :
    M.IsSing (ctxOf l) ↔ ∃ o ∈ C.orbits, ∃ α : K, ev1 o.q α = 0 ∧
      ∀ i (hi : i < M.n), (o.dd : K) * l[i] = ev1 (C.ptE o i) α := by
  have hp := intCast_char_eq_zero (K := K) M.p
  have hvars : ∀ g ∈ M.gens, varsLt M.n g = true := fun g hg => by
    have := List.all_eq_true.1 hM g hg
    rw [Bool.and_eq_true] at this; exact this.1
  constructor
  · intro hS
    simp only [elimOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at hE
    obtain ⟨⟨hD, hL⟩, hid⟩ := hE
    -- the stratum generators vanish
    have hT : ∀ ctx : Context K, OnStratum C.k ctx →
        (∀ v < M.n, Var.denote ctx v = Var.denote (ctxOf l) v) →
          ∀ T ∈ C.sgens M, T.denote ctx = 0 := by
      intro ctx hk hag T hT
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hT
      rw [denote_subst _ (denote_stratumSub hk), denote_congr hag g (hvars g hg)]
      exact hS g hg
    have h1 := eq_of_idCheckP hid hp (ctxOf l)
    rw [denote_sumProd _ _ _ (hT _ hs fun _ _ => rfl), denote_mul, denote_num] at h1
    have h2 := (mul_eq_zero.1 h1).resolve_left (intCast_ne_zero_of_emod hD)
    obtain ⟨_, hmem, h3⟩ := exists_of_prodE _ _ h2
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hmem
    rw [denote_pow, denote_subst_const] at h3
    set α := C.L.denote (ctxOf l) with hα
    have hq : ev1 o.q α = 0 := pow_eq_zero_iff'.1 h3 |>.1
    refine ⟨o, ho, α, hq, fun i hi => ?_⟩
    have hoOk := hO o ho
    simp only [orbitOk, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true,
      List.mem_range] at hoOk
    obtain ⟨⟨hdd, hcoord⟩, -⟩ := hoOk
    rw [var_denote_ctxOf l i (by omega) |>.symm]
    rcases lt_trichotomy i C.k with hik | rfl | hik
    · rw [hs.1 i hik]; simp [ptE, hik, ev1]
    · rw [hs.2]; simp [ptE, ev1]
    · -- the coordinate identity at `(l, α)`
      have ht : i - C.k - 1 < M.n - C.k - 1 := by omega
      have hc := hcoord _ ht
      rw [show C.k + 1 + (i - C.k - 1) = i by omega] at hc
      simp only [coordOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
      obtain ⟨hD', hid'⟩ := hc
      set ctx2 := ctxOf (l ++ [α])
      have hag : ∀ v < M.n, Var.denote ctx2 v = Var.denote (ctxOf l) v := fun v hv => by
        rw [var_denote_ctxOf _ v (by simp; omega), var_denote_ctxOf _ v (by omega)]
        exact List.getElem_append_left _
      have hn : Var.denote ctx2 M.n = α := by
        rw [var_denote_ctxOf _ M.n (by simp; omega)]; simp [hl]
      have hs2 : OnStratum C.k ctx2 :=
        ⟨fun j hj => by rw [hag j (by omega)]; exact hs.1 j hj,
          by rw [hag _ (by omega)]; exact hs.2⟩
      have hall : ∀ T ∈ C.sgens M ++ [.sub C.L (.var M.n)], T.denote ctx2 = 0 := by
        intro T hT'
        rcases List.mem_append.1 hT' with hT' | hT'
        · exact hT ctx2 hs2 hag T hT'
        · rw [List.mem_singleton.1 hT', denote_sub, denote_var, hn, denote_congr hag C.L hL,
            ← hα, sub_self]
      have h4 := eq_of_idCheckP hid' hp ctx2
      rw [denote_add, denote_sumProd _ _ _ hall] at h4
      simp only [zero_add, denote_mul, denote_num, denote_pow, denote_sub, denote_var,
        denote_lift, hn, hq, zero_mul] at h4
      have h5 := (mul_eq_zero.1 h4).resolve_left (intCast_ne_zero_of_emod hD')
      rw [hag i (by omega)] at h5
      exact sub_eq_zero.1 (pow_eq_zero_iff'.1 h5).1
  · rintro ⟨o, ho, α, hq, hP⟩
    have hoOk := hO o ho
    simp only [orbitOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at hoOk
    obtain ⟨⟨hdd, -⟩, hm⟩ := hoOk
    have hdd' : (o.dd : K) ≠ 0 := intCast_ne_zero_of_emod hdd
    have hS := isSing_pt hm hM hp hq
    rw [← Model.isSing_map_iff hM (inv_ne_zero hdd')] at hS
    convert hS using 2
    apply List.ext_getElem (by simp [hl])
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [← hP i (by omega), ← mul_assoc, inv_mul_cancel₀ hdd', one_mul]

end StratumCert


namespace Model

/-- The points of an orbit, and their nonzero multiples, are singular (characteristic `M.p`). -/
theorem isSing_of_orbit [Field K] {M : Model} [CharP K M.p] (hM : M.ok = true) {C : StratumCert}
    {o : Orbit} (ho : C.orbitOk M o = true) {l : List K} (hl : l.length = M.n) {α c : K}
    (hc : c ≠ 0) (hq : ev1 o.q α = 0) (hP : ∀ i (hi : i < M.n), l[i] = c * ev1 (C.ptE o i) α) :
    M.IsSing (ctxOf l) := by
  simp only [StratumCert.orbitOk, Bool.and_eq_true] at ho
  have hS := StratumCert.isSing_pt ho.2 hM (intCast_char_eq_zero M.p) hq
  rw [← isSing_map_iff hM hc] at hS
  convert hS using 2
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  exact hP i (by omega)

/-- **The singular points of `V(F) ⊆ ℙ^{n-1}`** over a field of characteristic `p = M.p`, given
checked certificates for all strata: the nonzero multiples `c · P(α)` of the points of the orbits,
with `q(α) = 0`. -/
theorem isSing_iff_of_certs [Field K] (p : ℕ) [CharP K p] {M : Model} (hp : M.p = p)
    (hM : M.ok = true)
    (Cs : List StratumCert) (hk : ∀ k < M.n, ∃ C ∈ Cs, C.k = k)
    (hC : ∀ C ∈ Cs, C.elimOk M = true ∧ ∀ o ∈ C.orbits, C.orbitOk M o = true)
    {l : List K} (hl : l.length = M.n) (h0 : ∃ i, ∃ hi : i < l.length, l[i] ≠ 0) :
    M.IsSing (ctxOf l) ↔ ∃ C ∈ Cs, ∃ o ∈ C.orbits, ∃ α c : K, c ≠ 0 ∧ ev1 o.q α = 0 ∧
      ∀ i (hi : i < M.n), l[i] = c * ev1 (C.ptE o i) α := by
  have : CharP K M.p := hp ▸ ‹CharP K p›
  constructor
  · intro hS
    classical
    -- the first nonzero coordinate `x_k`, and the point scaled to `x_k = 1`
    let k := Nat.find h0
    obtain ⟨hkl, hk0⟩ := Nat.find_spec h0
    have hlt : ∀ j < k, ∀ hj : j < l.length, l[j] = 0 := fun j hj hjl => by
      by_contra h; exact Nat.find_min h0 hj ⟨hjl, h⟩
    set lk := l[k]
    set l' := l.map (lk⁻¹ * ·) with hl'
    have hl'n : l'.length = M.n := by simp [hl', hl]
    have hget : ∀ j (hj : j < l.length), Var.denote (ctxOf l') j = lk⁻¹ * l[j] := fun j hj => by
      rw [var_denote_ctxOf _ j (by simpa [hl'] using hj)]; simp [hl']
    obtain ⟨C, hCs, hCk⟩ := hk k (by omega)
    have hs : OnStratum C.k (ctxOf l') := by
      rw [hCk]
      exact ⟨fun j hj => by rw [hget j (by omega), hlt j hj (by omega), mul_zero],
        by rw [hget k hkl]; exact inv_mul_cancel₀ hk0⟩
    have hS' : M.IsSing (ctxOf l') := (isSing_map_iff hM (inv_ne_zero hk0) l).2 hS
    obtain ⟨o, ho, α, hq, hP⟩ :=
      (StratumCert.isSing_iff hM (hC C hCs).1 (hC C hCs).2 hl'n hs).1 hS'
    have hdd : (o.dd : K) ≠ 0 := by
      have := (hC C hCs).2 o ho
      simp only [StratumCert.orbitOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at this
      exact intCast_ne_zero_of_emod this.1.1
    refine ⟨C, hCs, o, ho, α, lk * (o.dd : K)⁻¹, mul_ne_zero hk0 (inv_ne_zero hdd), hq,
      fun i hi => ?_⟩
    rw [← hP i hi]
    simp only [hl', List.getElem_map]
    field_simp
  · rintro ⟨C, hCs, o, ho, α, c, hc, hq, hP⟩
    exact isSing_of_orbit hM ((hC C hCs).2 o ho) hl hc hq hP

/-- A model whose strata all have certificates without orbits is smooth (characteristic
`p = M.p`). -/
theorem not_isSing_of_certs [Field K] (p : ℕ) [CharP K p] {M : Model} (hp : M.p = p)
    (hM : M.ok = true)
    (Cs : List StratumCert) (hk : ∀ k < M.n, ∃ C ∈ Cs, C.k = k)
    (hC : ∀ C ∈ Cs, C.elimOk M = true ∧ C.orbits = [])
    {l : List K} (hl : l.length = M.n) (h0 : ∃ i, ∃ hi : i < l.length, l[i] ≠ 0) :
    ¬ M.IsSing (ctxOf l) := by
  rw [isSing_iff_of_certs p hp hM Cs hk (fun C hCs => ⟨(hC C hCs).1, by simp [(hC C hCs).2]⟩) hl h0]
  rintro ⟨C, hCs, o, ho, -⟩
  simp [(hC C hCs).2] at ho

end Model

end Arithmetica.Cert
