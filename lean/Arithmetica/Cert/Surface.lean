import Arithmetica.Cert.Loci

/-!
# Surfaces in the singular locus (plan item 15, Cert. G)

The naive models of IV.20, V.3 and V.4 are cut out by six equations, so their singular loci are
given by the `6 × 6` minors of the Jacobian matrix: hundreds of them, too many and too large to
write out (`detE` stops at `4 × 4`). A surface in the singular locus needs no minors. Along a
parametrization `φ` with `F(φ) = 0`, a nonzero vector `v` with `v · J(φ) = 0` makes every `c × c`
minor vanish (`Matrix.exists_vecMul_eq_zero_iff`).

* `Model.IsSingDet`: the singular points for any number `c` of equations, with `Matrix.det`. For
  `c ≤ 4` it agrees with `Model.IsSing` (`Model.isSing_iff_isSingDet`).
* `SurfCert`: a parametrization `φ` by `m` parameters, vectors in the left kernel of `J(φ)`, and for
  each parameter `x_i` an entry of one of the vectors that is `± x_i^e`. Then `SurfCert.isSingDet`:
  every point `φ(x)` with `x ≠ 0` is a singular point.
* `veronese_inj`: the Veronese map is injective on the projective plane, so its image is a copy of
  `ℙ²`.

The theorems hold over every field.
-/

open Lean.Grind.CommRing

namespace Arithmetica.Cert

variable {K : Type*}

namespace Model

/-- `x` is a singular point of `V(F)`, for any number `c` of equations: the equations vanish, and so
do the determinants of the `c × c` submatrices of the Jacobian matrix. -/
def IsSingDet [CommRing K] (M : Model) (ctx : Context K) : Prop :=
  (∀ f ∈ M.F, f.denote ctx = 0) ∧ ∀ cols ∈ (List.range M.n).sublistsLen M.c,
    (Matrix.of fun a b : Fin M.c => (M.jac a (cols.getD b 0)).denote ctx).det = 0

/-- For at most four equations, `IsSingDet` is `IsSing` (the minors written out). -/
theorem isSing_iff_isSingDet [CommRing K] (M : Model) (hc : 1 ≤ M.c ∧ M.c ≤ 4)
    (ctx : Context K) : M.IsSing ctx ↔ M.IsSingDet ctx :=
  M.isSing_iff hc ctx

/-- A nonzero vector in the left kernel of the Jacobian matrix at a zero of `F` makes every `c × c`
minor vanish: the point is singular. -/
theorem isSingDet_of_vec [Field K] {M : Model} {ctx : Context K}
    (hF : ∀ f ∈ M.F, f.denote ctx = 0) (v : Fin M.c → K) (hv : v ≠ 0)
    (hJ : ∀ j < M.n, ∑ a : Fin M.c, v a * (M.jac a j).denote ctx = 0) : M.IsSingDet ctx := by
  refine ⟨hF, fun cols hcols => Matrix.exists_vecMul_eq_zero_iff.1 ⟨v, hv, funext fun b => ?_⟩⟩
  obtain ⟨hsub, hlen⟩ := List.mem_sublistsLen.1 hcols
  have hb : (b : ℕ) < cols.length := by rw [hlen]; exact b.2
  have hj : cols.getD b 0 < M.n := by
    rw [List.getD_eq_getElem _ _ hb]
    exact List.mem_range.1 (hsub.subset (List.getElem_mem hb))
  simpa [Matrix.vecMul, dotProduct] using hJ _ hj

end Model

/-! ### Sums -/

/-- The sum `e₀ + e₁ + ⋯` of a list of expressions. -/
noncomputable def sumE (Es : List Expr) : Expr := Es.foldr .add (.num 0)

/-- The value of `sumE`. -/
theorem denote_sumE [CommRing K] (ctx : Context K) (Es : List Expr) :
    (sumE Es).denote ctx = (Es.map (·.denote ctx)).sum := by
  induction Es with
  | nil => simp [sumE]
  | cons e Es ih => simpa [sumE] using ih

/-- A sum over `List.range n` is a sum over `Finset.range n`. -/
theorem sum_map_range [AddCommMonoid K] (f : ℕ → K) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-! ### Surface certificates -/

/-- A certificate that the singular locus contains the image of a parametrization `φ`. -/
structure SurfCert where
  /-- The number of parameters. -/
  m : ℕ
  /-- The parametrization: the coordinates of `φ`, polynomials in the parameters
  `x₀, …, x_{m-1}`. -/
  phi : List Expr
  /-- Vectors `v` (of polynomials in the parameters) with `v · J(φ) = 0`. -/
  vecs : List (List Expr)
  /-- For each parameter `x_i`, `(k, a, e, s)`: entry `a` of vector `k` is `s x_i^e`, `s = ±1`. -/
  nz : List (ℕ × ℕ × ℕ × ℤ)

namespace SurfCert

/-- The substitution `x_v ↦ φ_v`. -/
noncomputable def sub (C : SurfCert) (v : ℕ) : Expr := C.phi.getD v (.num 0)

/-- Entry `j` of `v · J(φ)`. -/
noncomputable def vJ (C : SurfCert) (M : Model) (v : List Expr) (j : ℕ) : Expr :=
  sumE ((List.range M.c).map fun a => .mul (v.getD a (.num 0)) (subst C.sub (M.jac a j)))

/-- The check for the parameter `x_i`: `q = (k, a, e, s)` and entry `a` of vector `k` is
`s x_i^e`, `s = ±1`. -/
noncomputable def nzOk (C : SurfCert) (M : Model) (i : ℕ) (q : ℕ × ℕ × ℕ × ℤ) : Bool :=
  Nat.blt q.1 C.vecs.length && Nat.blt q.2.1 M.c && (q.2.2.2 == 1 || q.2.2.2 == -1) &&
    idCheck ((C.vecs.getD q.1 []).getD q.2.1 (.num 0)) (.mul (.num q.2.2.2) (.pow (.var i) q.2.2.1))

/-- The checks: `φ` has a coordinate for each variable, `F(φ) = 0`, the variables of `F` and `J`
are in range, `v · J(φ) = 0` for each vector, and the entries `± x_i^e`. -/
noncomputable def ok (C : SurfCert) (M : Model) : Bool :=
  C.phi.length == M.n && M.F.all (fun f => varsLt M.n f && idCheck (subst C.sub f) (.num 0)) &&
    (List.range M.c).all (fun a => (List.range M.n).all fun j => varsLt M.n (M.jac a j)) &&
    C.vecs.all (fun v => (List.range M.n).all fun j => idCheck (C.vJ M v j) (.num 0)) &&
    C.nz.length == C.m && (List.range C.m).all fun i => C.nzOk M i (C.nz.getD i (0, 0, 0, 0))

/-- **The image of `φ` lies in the singular locus**: for parameters `l` that are not all `0`, the
point `φ(l)` is a singular point of `V(F)`. -/
theorem isSingDet [Field K] {M : Model} {C : SurfCert} (hC : C.ok M = true) {l : List K}
    (hl : l.length = C.m) (h0 : ∃ i, ∃ hi : i < l.length, l[i] ≠ 0) :
    M.IsSingDet (ctxOf (C.phi.map fun e => e.denote (ctxOf l))) := by
  simp only [ok, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.mem_range] at hC
  obtain ⟨⟨⟨⟨⟨hn, hF⟩, hJv⟩, hV⟩, -⟩, hnz⟩ := hC
  have hx : ∀ v < M.n, (C.sub v).denote (ctxOf l) =
      Var.denote (ctxOf (C.phi.map fun e => e.denote (ctxOf l))) v := by
    intro v hv
    have hv' : v < C.phi.length := hn ▸ hv
    rw [var_denote_ctxOf _ _ (by simpa using hv')]
    rw [List.getElem_map, sub, List.getD_eq_getElem _ _ hv']
  have hden : ∀ e, varsLt M.n e = true → (subst C.sub e).denote (ctxOf l) =
      e.denote (ctxOf (C.phi.map fun e => e.denote (ctxOf l))) :=
    fun e he => denote_subst_lt C.sub hx e he
  obtain ⟨i, hi, hli⟩ := h0
  have hq := hnz i (hl ▸ hi)
  simp only [nzOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.blt_eq] at hq
  obtain ⟨⟨⟨hk, ha⟩, hs⟩, hid⟩ := hq
  set q := C.nz.getD i (0, 0, 0, 0)
  set v := C.vecs.getD q.1 []
  have hvmem : v ∈ C.vecs := by
    simp only [v, List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
  refine Model.isSingDet_of_vec (fun f hf => ?_)
    (fun b : Fin M.c => (v.getD b (.num 0)).denote (ctxOf l)) (fun h => ?_) (fun j hj => ?_)
  · rw [← hden f (hF f hf).1, eq_of_idCheck (hF f hf).2]; simp
  · have h1 := congrFun h ⟨q.2.1, ha⟩
    have h2 := eq_of_idCheck hid (ctxOf l)
    simp only [Pi.zero_apply] at h1
    rw [h1, denote_mul, denote_num, denote_pow, denote_var, var_denote_ctxOf l i hi] at h2
    have hs' : ((q.2.2.2 : ℤ) : K) ≠ 0 := by
      rcases hs with hs | hs <;> rw [hs] <;> simp
    exact mul_ne_zero hs' (pow_ne_zero _ hli) h2.symm
  · have h1 := eq_of_idCheck (hV v hvmem j hj) (ctxOf l)
    rw [vJ, denote_sumE, List.map_map, sum_map_range, denote_num, Int.cast_zero] at h1
    rw [Fin.sum_univ_eq_sum_range (fun b => (v.getD b (.num 0)).denote (ctxOf l) *
      (M.jac b j).denote (ctxOf (C.phi.map fun e => e.denote (ctxOf l))))]
    rw [← h1]
    refine Finset.sum_congr rfl fun b hb => ?_
    simp only [Function.comp, denote_mul]
    rw [hden _ (hJv b (Finset.mem_range.1 hb) j hj)]

end SurfCert

/-- **The Veronese map is injective** on the projective plane: if
`(a², b², c², ab, bc, ca) = t · (a'², b'², c'², a'b', b'c', c'a')` and `(a, b, c) ≠ 0`, then
`(a, b, c)` is a multiple of `(a', b', c')`. -/
theorem veronese_inj [Field K] {a b c a' b' c' t : K} (h0 : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (h1 : a ^ 2 = t * a' ^ 2) (h2 : b ^ 2 = t * b' ^ 2) (h3 : c ^ 2 = t * c' ^ 2)
    (h4 : a * b = t * (a' * b')) (h5 : b * c = t * (b' * c')) (h6 : c * a = t * (c' * a')) :
    ∃ s : K, a = s * a' ∧ b = s * b' ∧ c = s * c' := by
  rcases h0 with ha | hb | hc
  · refine ⟨t * a' / a, ?_, ?_, ?_⟩ <;> rw [div_mul_eq_mul_div, eq_div_iff ha]
    · linear_combination h1
    · linear_combination h4
    · linear_combination h6
  · refine ⟨t * b' / b, ?_, ?_, ?_⟩ <;> rw [div_mul_eq_mul_div, eq_div_iff hb]
    · linear_combination h4
    · linear_combination h2
    · linear_combination h5
  · refine ⟨t * c' / c, ?_, ?_, ?_⟩ <;> rw [div_mul_eq_mul_div, eq_div_iff hc]
    · linear_combination h6
    · linear_combination h5
    · linear_combination h3

end Arithmetica.Cert
