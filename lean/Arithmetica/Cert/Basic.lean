import Mathlib

/-!
# Polynomial identities checked in the kernel (plan item 15)

The singularity certificates are polynomial identities with large cofactors. They are checked by
reflection with the verified normal form `Lean.Grind.CommRing.Expr.toPoly` of Lean's core library:
an `Expr` is a polynomial expression, `Expr.denote` its value in a commutative ring, and
`Expr.toPoly` a normal form with `(e.toPoly).denote = e.denote`. Core's `toPoly_k` is written for
the kernel except for multiplication; `toPolyK` here uses recursors throughout (`mulK`, `powK`),
which makes it several times faster in the kernel. `eq_of_toPolyK` turns a successful evaluation
`(toPolyK (lhs - rhs)).beq' 0 = true`, decided by the kernel, into `lhs = rhs` in every commutative
ring. `eq_of_idCheckP` does the same for identities modulo `p` (Cert. J): if all coefficients of
the normal form are divisible by `p`, then `lhs = rhs` in every commutative ring with `p = 0`.
-/

open Lean.Grind.CommRing

namespace Arithmetica.Cert

/-- `Poly.mul` written with recursors only, for evaluation in the kernel. -/
noncomputable def mulK (p₁ p₂ : Poly) : Poly :=
  Poly.rec (motive := fun _ => Poly → Poly)
    (fun k acc => acc.combine_k (p₂.mulConst_k k))
    (fun k m _ ih acc => ih (acc.combine_k (p₂.mulMon_k k m)))
    p₁ (.num 0)

/-- `mulK` is core's `Poly.mul` (plan item 15). -/
theorem mulK_eq (p₁ p₂ : Poly) : mulK p₁ p₂ = p₁.mul p₂ := by
  unfold mulK Poly.mul
  generalize Poly.num 0 = acc
  induction p₁ generalizing acc with
  | num k => simp [Poly.mul.go]
  | add k m p ih =>
    dsimp only
    rw [ih]
    simp [Poly.mul.go]

/-- Powers by repeated `mulK`. -/
noncomputable def powK (p : Poly) (k : Nat) : Poly :=
  Nat.rec (motive := fun _ => Poly) (.num 1) (fun _ ih => mulK p ih) k

/-- The normal form of an expression, with recursors only. -/
noncomputable def toPolyK (e : Expr) : Poly :=
  Expr.rec (motive := fun _ => Poly)
    (fun k => .num k) (fun k => .num k) (fun k => .num k)
    (fun x => .ofVar x)
    (fun _ ih => ih.mulConst_k (-1))
    (fun _ _ ih₁ ih₂ => ih₁.combine_k ih₂)
    (fun _ _ ih₁ ih₂ => ih₁.combine_k (ih₂.mulConst_k (-1)))
    (fun _ _ ih₁ ih₂ => mulK ih₁ ih₂)
    (fun _ k ih => powK ih k)
    e

variable {α : Type*} [CommRing α]

/-! ### `Expr.denote` on constructors -/

/-- `Expr.denote` of a numeral. -/
@[simp] theorem denote_num (ctx : Context α) (k : ℤ) : (Expr.num k).denote ctx = k := by
  simp [Expr.denote, denoteInt_eq]
/-- `Expr.denote` of a variable. -/
@[simp] theorem denote_var (ctx : Context α) (x : ℕ) :
    (Expr.var x).denote ctx = Var.denote ctx x := rfl
/-- `Expr.denote` of a negation. -/
@[simp] theorem denote_neg (ctx : Context α) (a : Expr) :
    (Expr.neg a).denote ctx = -a.denote ctx := rfl
/-- `Expr.denote` of a sum. -/
@[simp] theorem denote_add (ctx : Context α) (a b : Expr) :
    (Expr.add a b).denote ctx = a.denote ctx + b.denote ctx := rfl
/-- `Expr.denote` of a difference. -/
@[simp] theorem denote_sub (ctx : Context α) (a b : Expr) :
    (Expr.sub a b).denote ctx = a.denote ctx - b.denote ctx := rfl
/-- `Expr.denote` of a product. -/
@[simp] theorem denote_mul (ctx : Context α) (a b : Expr) :
    (Expr.mul a b).denote ctx = a.denote ctx * b.denote ctx := rfl
/-- `Expr.denote` of a power. -/
@[simp] theorem denote_pow (ctx : Context α) (a : Expr) (k : ℕ) :
    (Expr.pow a k).denote ctx = a.denote ctx ^ k := rfl

/-! ### Correctness -/

/-- `mulK` multiplies the values. -/
theorem denote_mulK (ctx : Context α) (p₁ p₂ : Poly) :
    (mulK p₁ p₂).denote ctx = p₁.denote ctx * p₂.denote ctx := by
  rw [mulK_eq, Poly.denote_mul]

/-- `powK` takes powers of the values. -/
theorem denote_powK (ctx : Context α) (p : Poly) (k : Nat) :
    (powK p k).denote ctx = p.denote ctx ^ k := by
  induction k with
  | zero => simp [powK, Poly.denote]
  | succ k ih =>
    change (mulK p (powK p k)).denote ctx = _
    rw [denote_mulK, ih, pow_succ, _root_.mul_comm]

/-- The normal form `toPolyK e` has the value of `e` (plan item 15). -/
theorem denote_toPolyK (ctx : Context α) (e : Expr) : (toPolyK e).denote ctx = e.denote ctx := by
  induction e with
  | num k => simp [toPolyK, Poly.denote, Expr.denote, denoteInt_eq]
  | natCast k => simp [toPolyK, Poly.denote, Expr.denote]
  | intCast k => simp [toPolyK, Poly.denote, Expr.denote]
  | var x => simp [toPolyK, Poly.denote_ofVar, Expr.denote]
  | neg a ih =>
    change (Poly.mulConst_k (-1) (toPolyK a)).denote ctx = _
    rw [Poly.mulConst_k_eq_mulConst, Poly.denote_mulConst, ih]; simp [Expr.denote, denoteInt_eq]
  | add a b iha ihb =>
    change ((toPolyK a).combine_k (toPolyK b)).denote ctx = _
    rw [Poly.combine_k_eq_combine, Poly.denote_combine, iha, ihb]; rfl
  | sub a b iha ihb =>
    change ((toPolyK a).combine_k ((toPolyK b).mulConst_k (-1))).denote ctx = _
    rw [Poly.combine_k_eq_combine, Poly.denote_combine, Poly.mulConst_k_eq_mulConst,
      Poly.denote_mulConst, iha, ihb]
    simp [Expr.denote, denoteInt_eq, sub_eq_add_neg]
  | mul a b iha ihb =>
    change (mulK (toPolyK a) (toPolyK b)).denote ctx = _
    rw [denote_mulK, iha, ihb]; rfl
  | pow a k ih =>
    change (powK (toPolyK a) k).denote ctx = _
    rw [denote_powK, ih]; rfl

/-- The certificate of an identity: the normal form of `lhs - rhs` is `0`. -/
noncomputable def idCheck (lhs rhs : Expr) : Bool := (toPolyK (lhs.sub rhs)).beq' (.num 0)

/-- A checked identity holds in every commutative ring. -/
theorem eq_of_idCheck {lhs rhs : Expr} (h : idCheck lhs rhs = true) (ctx : Context α) :
    lhs.denote ctx = rhs.denote ctx := by
  rw [idCheck, Poly.beq'_eq] at h
  have h1 := denote_toPolyK ctx (lhs.sub rhs)
  rw [h] at h1
  have h2 : (lhs.sub rhs).denote ctx = lhs.denote ctx - rhs.denote ctx := rfl
  rw [h2] at h1
  simp only [Poly.denote, Int.cast_zero] at h1
  exact sub_eq_zero.1 h1.symm

/-! ### Identities modulo `p` -/

/-- All coefficients of a normal form are divisible by `p` (for `p = 0`: all of them are `0`). -/
noncomputable def allDvd (p : ℤ) (P : Poly) : Bool :=
  Poly.rec (motive := fun _ => Bool) (fun k => k % p == 0) (fun k _ _ ih => k % p == 0 && ih) P

/-- A normal form whose coefficients are all divisible by `p` vanishes where `p = 0`. -/
theorem denote_of_allDvd {p : ℤ} (hp : (p : α) = 0) (ctx : Context α) :
    ∀ P : Poly, allDvd p P = true → P.denote ctx = 0
  | .num k, h => by
    change (k % p == 0) = true at h
    obtain ⟨j, rfl⟩ := Int.dvd_iff_emod_eq_zero.2 (beq_iff_eq.1 h)
    simp [Poly.denote, hp]
  | .add k m P, h => by
    change (k % p == 0 && allDvd p P) = true at h
    rw [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨j, rfl⟩ := Int.dvd_iff_emod_eq_zero.2 h.1
    simp [Poly.denote, denote_of_allDvd hp ctx P h.2, zsmul_eq_mul, hp]

/-- The certificate of an identity modulo `p`: all coefficients of the normal form of
`lhs - rhs` are divisible by `p`. For `p = 0` this is `idCheck`. -/
noncomputable def idCheckP (p : ℤ) (lhs rhs : Expr) : Bool := allDvd p (toPolyK (lhs.sub rhs))

/-- An identity checked modulo `p` holds in every commutative ring in which `p = 0`, in
particular in every ring of characteristic `p`, and for `p = 0` in every commutative ring. -/
theorem eq_of_idCheckP {p : ℤ} {lhs rhs : Expr} (h : idCheckP p lhs rhs = true)
    (hp : (p : α) = 0) (ctx : Context α) : lhs.denote ctx = rhs.denote ctx := by
  have h1 := denote_toPolyK ctx (lhs.sub rhs)
  rw [denote_of_allDvd hp ctx _ h] at h1
  have h2 : (lhs.sub rhs).denote ctx = lhs.denote ctx - rhs.denote ctx := rfl
  rw [h2] at h1
  exact sub_eq_zero.1 h1.symm

end Arithmetica.Cert
