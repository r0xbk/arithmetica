import Arithmetica.Cert.Basic

/-!
# Models, singular points and strata (plan item 15)

A model is a list `F` of polynomial expressions (`Lean.Grind.CommRing.Expr`) in the coordinates
`x₀, …, x_{n-1}` of `ℙ^{n-1}`. As in the article, its singular points are the common zeros of `F`
and of the `c × c` minors of the Jacobian matrix (`c = |F|`): `Model.IsSing`. The partial
derivatives are syntactic (`pd`); `isSing_iff` restates `IsSing` with `Matrix.det`.

Projective space is cut into the strata `x₀ = ⋯ = x_{k-1} = 0`, `x_k = 1` (`OnStratum k`). On a
stratum the generators are substituted (`subst`, `stratumSub`). The certificates themselves are in
`Arithmetica.Cert.Strata`.
-/

open Lean.Grind.CommRing
open Lean (RArray)

namespace Arithmetica.Cert

variable {α : Type*}

/-! ### Contexts from lists -/

/-- The context `x_i, x_{i+1}, …` as a right comb. -/
def comb (i : ℕ) (x : α) : List α → RArray α
  | [] => .leaf x
  | y :: ys => .branch (i + 1) (.leaf x) (comb (i + 1) y ys)

/-- The context with values `l = [x₀, x₁, …]`. -/
def ctxOf [Zero α] : List α → RArray α
  | [] => .leaf 0
  | x :: xs => comb 0 x xs

/-- The entries of `comb i x ys`, from index `i` on. -/
theorem comb_get (i : ℕ) (x : α) (ys : List α) (j : ℕ) (hj : j ≤ ys.length) :
    (comb i x ys).get (i + j) = (x :: ys)[j]'(by simp; omega) := by
  induction ys generalizing i x j with
  | nil => obtain rfl : j = 0 := Nat.le_zero.1 hj; rfl
  | cons y ys ih =>
    have hb : ∀ n, (comb i x (y :: ys)).get n =
        Bool.rec x ((comb (i + 1) y ys).get n) (Nat.ble (i + 1) n) := fun n => rfl
    rw [hb]
    rcases j with _ | j
    · have : Nat.ble (i + 1) (i + 0) = false := by
        rw [Bool.eq_false_iff]; intro h; rw [Nat.ble_eq] at h; omega
      rw [this]; rfl
    · have : Nat.ble (i + 1) (i + (j + 1)) = true := by rw [Nat.ble_eq]; omega
      rw [this, show i + (j + 1) = i + 1 + j by omega]
      exact ih (i + 1) y j (by simp at hj; omega)

/-- The entries of `ctxOf l` are those of `l`. -/
theorem ctxOf_get [Zero α] (l : List α) (j : ℕ) (hj : j < l.length) :
    (ctxOf l).get j = l[j] := by
  cases l with
  | nil => simp at hj
  | cons x xs =>
    have := comb_get 0 x xs j (by simp at hj; omega)
    simpa [ctxOf] using this

/-- The variable `x_j` has the value `l[j]` in `ctxOf l`. -/
theorem var_denote_ctxOf [Zero α] (l : List α) (j : ℕ) (hj : j < l.length) :
    Var.denote (ctxOf l) j = l[j] := ctxOf_get l j hj

/-! ### Substitution and partial derivatives -/

/-- Substitution of `σ v` for each variable `v`. -/
noncomputable def subst (σ : ℕ → Expr) (e : Expr) : Expr :=
  Expr.rec (motive := fun _ => Expr)
    (fun k => .num k) (fun k => .natCast k) (fun k => .intCast k)
    (fun x => σ x)
    (fun _ ih => .neg ih)
    (fun _ _ ih₁ ih₂ => .add ih₁ ih₂)
    (fun _ _ ih₁ ih₂ => .sub ih₁ ih₂)
    (fun _ _ ih₁ ih₂ => .mul ih₁ ih₂)
    (fun _ k ih => .pow ih k)
    e

/-- Substitution is evaluation at the substituted values. -/
theorem denote_subst [CommRing α] (σ : ℕ → Expr) {ctx ctx' : Context α}
    (h : ∀ v, (σ v).denote ctx = Var.denote ctx' v) (e : Expr) :
    (subst σ e).denote ctx = e.denote ctx' := by
  induction e with
  | var x => exact h x
  | num k => rfl
  | natCast k => rfl
  | intCast k => rfl
  | neg a ih => change -(subst σ a).denote ctx = -a.denote ctx'; rw [ih]
  | add a b iha ihb =>
    change (subst σ a).denote ctx + (subst σ b).denote ctx = _; rw [iha, ihb]; rfl
  | sub a b iha ihb =>
    change (subst σ a).denote ctx - (subst σ b).denote ctx = _; rw [iha, ihb]; rfl
  | mul a b iha ihb =>
    change (subst σ a).denote ctx * (subst σ b).denote ctx = _; rw [iha, ihb]; rfl
  | pow a k ih => change (subst σ a).denote ctx ^ k = _; rw [ih]; rfl


/-! ### Scaling a point -/

/-- Scaling the entries of `comb` (for `var_denote_ctxOf_map`). -/
theorem comb_map [CommRing α] (c : α) (i : ℕ) (x : α) (ys : List α) (v : ℕ) :
    (comb i (c * x) (ys.map (c * ·))).get v = c * (comb i x ys).get v := by
  induction ys generalizing i x with
  | nil => rfl
  | cons y ys ih =>
    have e1 : ∀ (r : RArray α) (z : α),
        (RArray.branch (i + 1) (.leaf z) r).get v = Bool.rec z (r.get v) (Nat.ble (i + 1) v) :=
      fun _ _ => rfl
    change (RArray.branch (i + 1) (.leaf (c * x)) (comb (i + 1) (c * y) (ys.map (c * ·)))).get v =
      c * (RArray.branch (i + 1) (.leaf x) (comb (i + 1) y ys)).get v
    rw [e1, e1]
    cases Nat.ble (i + 1) v
    · rfl
    · exact ih (i + 1) y

/-- Multiplying a point by `c` multiplies every coordinate by `c`. -/
theorem var_denote_ctxOf_map [CommRing α] (c : α) (l : List α) (v : ℕ) :
    Var.denote (ctxOf (l.map (c * ·))) v = c * Var.denote (ctxOf l) v := by
  cases l with
  | nil => change (0 : α) = c * 0; rw [mul_zero]
  | cons x xs => exact comb_map c 0 x xs v

/-! ### Variables in range -/

/-- All variables of `e` are `< n`. -/
noncomputable def varsLt (n : ℕ) (e : Expr) : Bool :=
  Expr.rec (motive := fun _ => Bool) (fun _ => true) (fun _ => true) (fun _ => true)
    (fun x => Nat.blt x n) (fun _ ih => ih) (fun _ _ a b => a && b) (fun _ _ a b => a && b)
    (fun _ _ a b => a && b) (fun _ _ ih => ih) e

/-- `denote_subst` for an expression in the variables `< n`. -/
theorem denote_subst_lt [CommRing α] {n : ℕ} (σ : ℕ → Expr) {ctx ctx' : Context α}
    (h : ∀ v < n, (σ v).denote ctx = Var.denote ctx' v) (e : Expr) (he : varsLt n e = true) :
    (subst σ e).denote ctx = e.denote ctx' := by
  induction e with
  | var x =>
    have hx : Nat.blt x n = true := he
    exact h x (by rwa [Nat.blt_eq] at hx)
  | num k => rfl
  | natCast k => rfl
  | intCast k => rfl
  | neg a ih => change -(subst σ a).denote ctx = -a.denote ctx'; rw [ih he]
  | add a b iha ihb =>
    have hab : (varsLt n a && varsLt n b) = true := he
    rw [Bool.and_eq_true] at hab
    change (subst σ a).denote ctx + (subst σ b).denote ctx = _; rw [iha hab.1, ihb hab.2]; rfl
  | sub a b iha ihb =>
    have hab : (varsLt n a && varsLt n b) = true := he
    rw [Bool.and_eq_true] at hab
    change (subst σ a).denote ctx - (subst σ b).denote ctx = _; rw [iha hab.1, ihb hab.2]; rfl
  | mul a b iha ihb =>
    have hab : (varsLt n a && varsLt n b) = true := he
    rw [Bool.and_eq_true] at hab
    change (subst σ a).denote ctx * (subst σ b).denote ctx = _; rw [iha hab.1, ihb hab.2]; rfl
  | pow a k ih => change (subst σ a).denote ctx ^ k = _; rw [ih he]; rfl

/-- Substituting every variable by itself changes nothing. -/
theorem subst_var (e : Expr) : subst Expr.var e = e := by
  induction e with
  | var x => rfl
  | num k => rfl
  | natCast k => rfl
  | intCast k => rfl
  | neg a ih => exact congrArg Expr.neg ih
  | add a b iha ihb => exact congrArg₂ Expr.add iha ihb
  | sub a b iha ihb => exact congrArg₂ Expr.sub iha ihb
  | mul a b iha ihb => exact congrArg₂ Expr.mul iha ihb
  | pow a k ih => exact congrArg (Expr.pow · k) ih

/-- The value of an expression in the variables `< n` depends only on those variables. -/
theorem denote_congr [CommRing α] {n : ℕ} {ctx ctx' : Context α}
    (h : ∀ v < n, Var.denote ctx v = Var.denote ctx' v) (e : Expr) (he : varsLt n e = true) :
    e.denote ctx = e.denote ctx' := by
  have := denote_subst_lt (n := n) Expr.var (ctx := ctx) (ctx' := ctx') h e he
  rwa [subst_var] at this

/-! ### Homogeneity -/

/-- The degree of a monomial. -/
noncomputable def monDeg (m : Mon) : ℕ :=
  Mon.rec (motive := fun _ => ℕ) 0 (fun pw _ ih => pw.k + ih) m

/-- All terms of `p` have degree `d` (a nonzero constant term only if `d = 0`). -/
noncomputable def homogOf (d : ℕ) (p : Poly) : Bool :=
  Poly.rec (motive := fun _ => Bool) (fun k => Nat.beq d 0 || k == 0)
    (fun _ m _ ih => Nat.beq (monDeg m) d && ih) p

/-- `p` is homogeneous. -/
noncomputable def isHomog (p : Poly) : Bool :=
  Poly.rec (motive := fun _ => Bool) (fun _ => true) (fun _ m p _ => homogOf (monDeg m) p) p

/-- A homogeneous `p` has a degree. -/
theorem exists_homogOf {p : Poly} (h : isHomog p = true) : ∃ d, homogOf d p = true := by
  cases p with
  | num k => exact ⟨0, rfl⟩
  | add k m p =>
    refine ⟨monDeg m, ?_⟩
    change (Nat.beq (monDeg m) (monDeg m) && homogOf (monDeg m) p) = true
    rw [Nat.beq_refl]; exact h

/-- Scaling the variables by `c` scales a monomial by `c ^ deg`. -/
theorem mon_scale [CommRing α] {ctx ctx' : Context α} {c : α}
    (h : ∀ v, Var.denote ctx' v = c * Var.denote ctx v) (m : Mon) :
    m.denote ctx' = c ^ monDeg m * m.denote ctx := by
  induction m with
  | unit => simp [Mon.denote, monDeg]
  | mult pw m ih =>
    change pw.denote ctx' * m.denote ctx' = c ^ (pw.k + monDeg m) * (pw.denote ctx * m.denote ctx)
    rw [Power.denote_eq, Power.denote_eq, h, ih]; ring

/-- Scaling the variables by `c` scales a polynomial of degree `d` by `c ^ d`. -/
theorem poly_scale [CommRing α] {ctx ctx' : Context α} {c : α}
    (h : ∀ v, Var.denote ctx' v = c * Var.denote ctx v) (d : ℕ) (p : Poly)
    (hp : homogOf d p = true) : p.denote ctx' = c ^ d * p.denote ctx := by
  induction p with
  | num k =>
    change (Nat.beq d 0 || k == 0) = true at hp
    simp only [Bool.or_eq_true, Nat.beq_eq, beq_iff_eq] at hp
    change (k : α) = c ^ d * (k : α)
    rcases hp with rfl | rfl <;> simp
  | add k m p ih =>
    change (Nat.beq (monDeg m) d && homogOf d p) = true at hp
    rw [Bool.and_eq_true, Nat.beq_eq] at hp
    change k • m.denote ctx' + p.denote ctx' = c ^ d * (k • m.denote ctx + p.denote ctx)
    rw [mon_scale h, ih hp.2, hp.1, zsmul_eq_mul, zsmul_eq_mul]; ring

/-- A homogeneous expression vanishes at a point iff it vanishes at a nonzero multiple. -/
theorem denote_scale_eq_zero [CommRing α] [IsDomain α] {e : Expr} (he : isHomog (toPolyK e) = true)
    {c : α} (hc : c ≠ 0) (l : List α) :
    e.denote (ctxOf (l.map (c * ·))) = 0 ↔ e.denote (ctxOf l) = 0 := by
  obtain ⟨d, hd⟩ := exists_homogOf he
  rw [← denote_toPolyK, ← denote_toPolyK,
    poly_scale (fun v => var_denote_ctxOf_map c l v) d _ hd]
  exact ⟨fun h => (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hc), fun h => by rw [h, mul_zero]⟩

/-- The formal partial derivative `∂/∂x_i`. -/
noncomputable def pd (i : ℕ) (e : Expr) : Expr :=
  Expr.rec (motive := fun _ => Expr)
    (fun _ => .num 0) (fun _ => .num 0) (fun _ => .num 0)
    (fun x => Bool.rec (.num 0) (.num 1) (Nat.beq x i))
    (fun _ ih => .neg ih)
    (fun _ _ ih₁ ih₂ => .add ih₁ ih₂)
    (fun _ _ ih₁ ih₂ => .sub ih₁ ih₂)
    (fun a b ih₁ ih₂ => .add (.mul ih₁ b) (.mul a ih₂))
    (fun a k ih => .mul (.mul (.num k) (.pow a (k - 1))) ih)
    e

/-! ### Minors -/

/-- The determinant of the `3 × 3` matrix `f a b`, written out. -/
noncomputable def det3 (f : ℕ → ℕ → Expr) : Expr :=
  .add (.sub (.mul (f 0 0) (.sub (.mul (f 1 1) (f 2 2)) (.mul (f 1 2) (f 2 1))))
      (.mul (f 0 1) (.sub (.mul (f 1 0) (f 2 2)) (.mul (f 1 2) (f 2 0)))))
    (.mul (f 0 2) (.sub (.mul (f 1 0) (f 2 1)) (.mul (f 1 1) (f 2 0))))

/-- The `3 × 3` minor of a `4 × 4` matrix without the row `0` and the column `j`. -/
noncomputable def minor3 (f : ℕ → ℕ → Expr) (j : ℕ) : Expr :=
  det3 fun a b => f (a + 1) (if b < j then b else b + 1)

/-- The determinant of the `c × c` matrix `f a b` for `c ≤ 4`, written out (for `c = 4` by
expansion along the row `0`). -/
noncomputable def detE (c : ℕ) (f : ℕ → ℕ → Expr) : Expr :=
  match c with
  | 1 => f 0 0
  | 2 => .sub (.mul (f 0 0) (f 1 1)) (.mul (f 0 1) (f 1 0))
  | 3 => det3 f
  | 4 =>
    .add (.sub (.mul (f 0 0) (minor3 f 0)) (.mul (f 0 1) (minor3 f 1)))
      (.sub (.mul (f 0 2) (minor3 f 2)) (.mul (f 0 3) (minor3 f 3)))
  | _ => .num 1

/-- `detE` is the determinant (`c ≤ 4`). -/
theorem denote_detE [CommRing α] (ctx : Context α) (c : ℕ) (hc : 1 ≤ c ∧ c ≤ 4)
    (f : ℕ → ℕ → Expr) :
    (detE c f).denote ctx = (Matrix.of fun a b : Fin c => (f a b).denote ctx).det := by
  obtain ⟨h1, h3⟩ := hc
  interval_cases c
  · simp [detE]
  · simp [detE, Matrix.det_fin_two]
  · simp [detE, det3, Matrix.det_fin_three]; ring
  · rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply]
    simp +decide only [Fin.succAbove, Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE]
    norm_num
    simp [detE, minor3, det3]
    ring

/-! ### Models -/

/-- A model: equations `F` in the coordinates `x₀, …, x_{n-1}`. -/
structure Model where
  /-- The number of coordinates. -/
  n : ℕ
  /-- The equations. -/
  F : List Expr
  /-- The characteristic that the certificates are for: `0`, or a prime `p` (Cert. J), in which
  case the identities are checked modulo `p`. -/
  p : ℕ := 0

namespace Model

/-- The number of equations. -/
def c (M : Model) : ℕ := M.F.length

/-- The entry `∂F_a/∂x_j` of the Jacobian matrix. -/
noncomputable def jac (M : Model) (a j : ℕ) : Expr := pd j (M.F.getD a (.num 0))

/-- The `c × c` minors of the Jacobian matrix, one for each set of `c` columns, in the order of
`List.sublistsLen`. -/
noncomputable def minors (M : Model) : List Expr :=
  ((List.range M.n).sublistsLen M.c).map fun cols => detE M.c fun a b => M.jac a (cols.getD b 0)

/-- The generators of the singular locus: `F` and the minors. -/
noncomputable def gens (M : Model) : List Expr := M.F ++ M.minors

/-- `x` (a context) is a singular point of `V(F)`: all generators vanish. -/
def IsSing [CommRing α] (M : Model) (ctx : Context α) : Prop :=
  ∀ g ∈ M.gens, g.denote ctx = 0

/-- `IsSing`, written with `Matrix.det`: the equations vanish, and so do the determinants of the
`c × c` submatrices of the Jacobian matrix. -/
theorem isSing_iff [CommRing α] (M : Model) (hc : 1 ≤ M.c ∧ M.c ≤ 4) (ctx : Context α) :
    M.IsSing ctx ↔ (∀ f ∈ M.F, f.denote ctx = 0) ∧
      ∀ cols ∈ (List.range M.n).sublistsLen M.c,
        (Matrix.of fun a b : Fin M.c => (M.jac a (cols.getD b 0)).denote ctx).det = 0 := by
  simp only [IsSing, gens, minors, List.mem_append, List.mem_map]
  constructor
  · intro h
    refine ⟨fun f hf => h f (Or.inl hf), fun cols hcols => ?_⟩
    rw [← denote_detE ctx _ hc (fun a b => M.jac a (cols.getD b 0))]
    exact h _ (Or.inr ⟨cols, hcols, rfl⟩)
  · rintro ⟨hF, hm⟩ g (hg | ⟨cols, hcols, rfl⟩)
    · exact hF g hg
    · rw [denote_detE ctx _ hc]; exact hm cols hcols

end Model

/-! ### Strata -/

/-- The stratum `x₀ = ⋯ = x_{k-1} = 0`, `x_k = 1`. -/
def OnStratum [CommRing α] (k : ℕ) (ctx : Context α) : Prop :=
  (∀ i < k, Var.denote ctx i = 0) ∧ Var.denote ctx k = 1

/-- The substitution `x_i ↦ 0` (`i < k`), `x_k ↦ 1` of the stratum. -/
noncomputable def stratumSub (k : ℕ) (v : ℕ) : Expr :=
  Bool.rec (Bool.rec (.var v) (.num 1) (Nat.beq v k)) (.num 0) (Nat.blt v k)

/-- On the stratum `k`, the substitution of the stratum does not change values. -/
theorem denote_stratumSub [CommRing α] {k : ℕ} {ctx : Context α} (h : OnStratum k ctx) (v : ℕ) :
    (stratumSub k v).denote ctx = Var.denote ctx v := by
  unfold stratumSub
  rcases Nat.lt_trichotomy v k with hv | rfl | hv
  · rw [show Nat.blt v k = true by rw [Nat.blt_eq]; exact hv, h.1 v hv]
    simp
  · rw [show Nat.blt v v = false by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; omega,
      Nat.beq_refl, h.2]
    simp
  · rw [show Nat.blt v k = false by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; omega,
      show Nat.beq v k = false by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; omega]
    rfl

end Arithmetica.Cert
