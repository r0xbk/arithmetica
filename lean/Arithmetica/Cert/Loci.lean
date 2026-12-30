import Arithmetica.Cert.Ideal

/-!
# Singular loci that are not finite, and the naive models (plan item 15, Cert. C–G)

The certificates of the article that are not lists of singular points, made of `PowCert`s and
memberships (`Arithmetica.Cert.Ideal`):

* `CurveCert` (Cert. D, the threefolds singular along curves): `Sing = ⋃ V(Pᵢ)`, from `S ⊆ Pᵢ`, a
  power of each generator of `G = ⋂ Pᵢ` in the stratum ideals, and every product of one generator
  of each `Pᵢ` in `(G)`.
* `UnionCert` (IV.22, IV.23 in `ℙ(1,1,1,1,2)`): `Sing = ⋃ V(Hⱼ + Cⱼₗ)`, by global identities, so
  for the points of the affine cone.
* `DimCert` (IV.16, IV.17): the singular locus contains the line `V(P)` and misses the
  codimension-2 linear space `V(l₁, l₂)`, so it has dimension 1.
* `MissCert` (Part G, the naive models): `V(F)` misses the linear space `V(x_z : z ∈ Z)`.
* `ChartCert` (Cert. E, V.3 and V.4): in an affine chart, the singular points with `x_z = 0` for
  `z ∈ Z` lie on pieces where some coordinates vanish (products of one coordinate of each piece have
  a power in the ideal); on each piece there is either no singular point, or the singular points are
  exactly a grid `m_i(x_i) = 0`.

The theorems hold over every field of characteristic 0.
-/

open Lean.Grind.CommRing

namespace Arithmetica.Cert

variable {K : Type*}

/-! ### Curves -/

/-- A certificate that the singular locus of a projective model is a union of the `V(Pᵢ)`. -/
structure CurveCert where
  /-- The generators of the ideals `Pᵢ`. -/
  comps : List (List Expr)
  /-- For each `Pᵢ` and each generator of the singular locus: it is in `(Pᵢ)`. -/
  compCofs : List (List PowCert)
  /-- Generators of an ideal `G` (in the article `G = ⋂ Pᵢ`), homogeneous. -/
  G : List Expr
  /-- For each stratum `k` and each `g ∈ G`: a power of `g` (substituted) in the stratum ideal. -/
  strata : List (List PowCert)
  /-- For each product of one generator of each `Pᵢ` (in the order of `choices`): it is in `(G)`. -/
  prods : List PowCert

/-- The checks of a `CurveCert`. -/
noncomputable def CurveCert.ok (M : Model) (C : CurveCert) : Bool :=
  M.ok && C.G.all (fun g => isHomog (toPolyK g)) &&
    allTwo (fun P cs => memOk M.gens P cs) C.comps C.compCofs &&
    allTwo (fun k Cs => allTwo (fun g Cg => Cg.ok (subst (stratumSub k) g) (M.sgens k)) C.G Cs)
      (List.range M.n) C.strata &&
    prodsOk C.comps C.G C.prods

/-- **The singular locus is the union of the `V(Pᵢ)`**, over every field of characteristic 0: a
nonzero point is singular iff all generators of some `Pᵢ` vanish there. -/
theorem CurveCert.isSing_iff [Field K] [CharZero K] {M : Model} {C : CurveCert}
    (h : C.ok M = true) {l : List K} (hl : l.length = M.n)
    (h0 : ∃ i, ∃ hi : i < l.length, l[i] ≠ 0) :
    M.IsSing (ctxOf l) ↔ ∃ P ∈ C.comps, ∀ g ∈ P, g.denote (ctxOf l) = 0 := by
  simp only [CurveCert.ok, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hM, hG⟩, hcomp⟩, hstr⟩, hprod⟩ := h
  constructor
  · intro hS
    obtain ⟨k, hk, c, hc, hs, hT⟩ :=
      Model.exists_stratum_of_isSing hM (Es := []) (by simp) hl h0 hS (by simp)
    -- every `g ∈ G` vanishes at the point
    have hGz : ∀ g ∈ C.G, g.denote (ctxOf l) = 0 := fun g hg => by
      obtain ⟨Cs, -, hCs⟩ := exists_of_allTwo hstr k (List.mem_range.2 hk)
      obtain ⟨Cg, -, hCg⟩ := exists_of_allTwo hCs g hg
      have h1 := PowCert.eq_zero hCg fun T hT' => hT T (List.mem_append_left _ hT')
      rw [denote_subst _ (denote_stratumSub hs)] at h1
      exact (denote_scale_eq_zero (hG g hg) hc l).1 h1
    exact exists_of_prodsOk hprod hGz
  · rintro ⟨P, hP, hPz⟩
    obtain ⟨cs, -, hcs⟩ := exists_of_allTwo hcomp P hP
    exact forall_eq_zero_of_memOk hcs hPz

/-! ### Unions of components, globally -/

/-- A certificate that `V(S)` (the singular locus, on the affine cone) is the union of the
`V(Hⱼ + Cⱼₗ)`; a piece is a pair `(Hⱼ, [Cⱼ₁, Cⱼ₂, …])`. -/
structure UnionCert where
  /-- The pieces `(Hⱼ, [Cⱼₗ])`. -/
  pieces : List (List Expr × List (List Expr))
  /-- For each piece and component, and each generator of `S`: it is in `(Hⱼ, Cⱼₗ)`. -/
  compCofs : List (List (List PowCert))
  /-- For each product of one generator of each `Hⱼ`: a power in `(S)`. -/
  lev0 : List PowCert
  /-- For each piece `j`, for each product of one generator of each `Cⱼₗ`: a power in
  `(S, Hⱼ)`. -/
  levs : List (List PowCert)

/-- The checks of a `UnionCert`. -/
noncomputable def UnionCert.ok (M : Model) (C : UnionCert) : Bool :=
  allTwo (fun P cofss => allTwo (fun Cm cofs => memOk M.gens (P.1 ++ Cm) cofs) P.2 cofss)
      C.pieces C.compCofs &&
    prodsOk (C.pieces.map (·.1)) M.gens C.lev0 &&
    allTwo (fun P Cs => prodsOk P.2 (M.gens ++ P.1) Cs) C.pieces C.levs

/-- **`V(S)` is the union of the `V(Hⱼ + Cⱼₗ)`**, at every point (of the affine cone), over every
field of characteristic 0. -/
theorem UnionCert.isSing_iff [Field K] [CharZero K] {M : Model} {C : UnionCert}
    (h : C.ok M = true) (ctx : Context K) :
    M.IsSing ctx ↔ ∃ P ∈ C.pieces, ∃ Cm ∈ P.2, ∀ g ∈ P.1 ++ Cm, g.denote ctx = 0 := by
  simp only [UnionCert.ok, Bool.and_eq_true] at h
  obtain ⟨⟨hcomp, h0⟩, hlev⟩ := h
  constructor
  · intro hS
    obtain ⟨H, hH, hHz⟩ := exists_of_prodsOk h0 hS
    obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hH
    obtain ⟨Cs, -, hCs⟩ := exists_of_allTwo hlev P hP
    obtain ⟨Cm, hCm, hCmz⟩ := exists_of_prodsOk hCs fun T hT => by
      rcases List.mem_append.1 hT with hT | hT
      · exact hS T hT
      · exact hHz T hT
    exact ⟨P, hP, Cm, hCm, fun g hg => by
      rcases List.mem_append.1 hg with hg | hg
      · exact hHz g hg
      · exact hCmz g hg⟩
  · rintro ⟨P, hP, Cm, hCm, hz⟩
    obtain ⟨cofss, -, hcofss⟩ := exists_of_allTwo hcomp P hP
    obtain ⟨cofs, -, hcofs⟩ := exists_of_allTwo hcofss Cm hCm
    exact forall_eq_zero_of_memOk hcofs hz

/-! ### Dimension 1 -/

/-- A certificate that the singular locus of a projective model contains the line `V(P)` and does
not meet the linear space `V(l₁, l₂)` of codimension 2. -/
structure DimCert where
  /-- The linear forms `l₁, l₂`. -/
  ls : List Expr
  /-- For each stratum `k`: `1` is in the stratum ideal together with the `lᵢ` (substituted). -/
  strata : List PowCert
  /-- The linear forms that cut out the line. -/
  P : List Expr
  /-- For each generator of the singular locus: it is in `(P)`. -/
  pCofs : List PowCert

/-- The checks of a `DimCert`. -/
noncomputable def DimCert.ok (M : Model) (C : DimCert) : Bool :=
  M.ok && C.ls.all (fun e => isHomog (toPolyK e)) &&
    allTwo (fun k Ck => Ck.ok (.num 1) (M.sgens k ++ C.ls.map (subst (stratumSub k))))
      (List.range M.n) C.strata &&
    memOk M.gens C.P C.pCofs

/-- The points of `V(P)` are singular (characteristic 0). -/
theorem DimCert.isSing_of [Field K] [CharZero K] {M : Model} {C : DimCert} (h : C.ok M = true)
    (ctx : Context K) (hP : ∀ p ∈ C.P, p.denote ctx = 0) : M.IsSing ctx := by
  simp only [DimCert.ok, Bool.and_eq_true] at h
  exact forall_eq_zero_of_memOk h.2 hP

/-- No nonzero singular point lies on `V(l₁, l₂)` (characteristic 0). -/
theorem DimCert.not_isSing [Field K] [CharZero K] {M : Model} {C : DimCert} (h : C.ok M = true)
    {l : List K} (hl : l.length = M.n) (h0 : ∃ i, ∃ hi : i < l.length, l[i] ≠ 0)
    (hls : ∀ e ∈ C.ls, e.denote (ctxOf l) = 0) : ¬ M.IsSing (ctxOf l) := fun hS => by
  simp only [DimCert.ok, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hM, hhom⟩, hstr⟩, -⟩ := h
  obtain ⟨k, hk, c, -, -, hT⟩ := Model.exists_stratum_of_isSing hM hhom hl h0 hS hls
  obtain ⟨Ck, -, hCk⟩ := exists_of_allTwo hstr k (List.mem_range.2 hk)
  exact PowCert.not_forall hCk _ hT

/-! ### Missing a linear space -/

/-- A certificate that `V(F) ⊆ 𝔸ⁿ` meets the coordinate subspace `x_z = 0` (`z ∈ Z`) only in `0`: a
power of each other coordinate is in `(F, x_z : z ∈ Z)`. -/
structure MissCert where
  /-- The number of coordinates. -/
  n : ℕ
  /-- The equations. -/
  F : List Expr
  /-- The coordinates of the subspace. -/
  Z : List ℕ
  /-- For each other coordinate, in increasing order: a power in `(F, x_z : z ∈ Z)`. -/
  certs : List PowCert

/-- The coordinates not in `Z`. -/
def MissCert.others (C : MissCert) : List ℕ := (List.range C.n).filter fun i => !C.Z.contains i

/-- The checks of a `MissCert`. -/
noncomputable def MissCert.ok (C : MissCert) : Bool :=
  C.Z.all (fun z => decide (z < C.n)) &&
    allTwo (fun i Ci => Ci.ok (.var i) (C.F ++ C.Z.map .var)) C.others C.certs

/-- **`V(F)` misses the linear space `V(x_z : z ∈ Z)`** (characteristic 0): a common zero of
`F` with `x_z = 0` for `z ∈ Z` is `0`. -/
theorem MissCert.eq_zero [Field K] [CharZero K] {C : MissCert} (h : C.ok = true)
    (ctx : Context K) (hF : ∀ f ∈ C.F, f.denote ctx = 0) (hZ : ∀ z ∈ C.Z, Var.denote ctx z = 0) :
    ∀ i < C.n, Var.denote ctx i = 0 := fun i hi => by
  simp only [MissCert.ok, Bool.and_eq_true] at h
  replace h := h.2
  by_cases hiZ : i ∈ C.Z
  · exact hZ i hiZ
  · have hio : i ∈ C.others := by simp [MissCert.others, hi, hiZ]
    obtain ⟨Ci, -, hCi⟩ := exists_of_allTwo h i hio
    have := PowCert.eq_zero hCi (ctx := ctx) fun T hT => by
      rcases List.mem_append.1 hT with hT | hT
      · exact hF T hT
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hT
        exact hZ z hz
    simpa using this

/-- `MissCert.eq_zero` for a point given by a list. -/
theorem MissCert.eq_zero_list [Field K] [CharZero K] {C : MissCert} (h : C.ok = true)
    {l : List K} (hl : l.length = C.n) (hF : ∀ f ∈ C.F, f.denote (ctxOf l) = 0)
    (hZ : ∀ z ∈ C.Z, ∀ hz : z < l.length, l[z] = 0) : ∀ i (hi : i < l.length), l[i] = 0 := by
  have hZn : ∀ z ∈ C.Z, z < C.n := fun z hz => by
    simp only [MissCert.ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact h.1 z hz
  intro i hi
  have := C.eq_zero h (ctxOf l) hF (fun z hz => by
    rw [var_denote_ctxOf l z (hl ▸ hZn z hz)]; exact hZ z hz _) i (hl ▸ hi)
  rwa [var_denote_ctxOf l i hi] at this

/-! ### Charts with pieces and grids -/

/-- A grid certificate for a piece: univariate polynomials `m_i` (in the coordinate `x_i`) with a
power in the ideal of the piece, and every generator of the piece in `(m_i)`. So the singular
points on the piece are exactly the grid points. -/
structure GridCert where
  /-- The polynomials `m_i`, one for each coordinate. -/
  ms : List Expr
  /-- A power of each `m_i` in the ideal of the piece. -/
  pows : List PowCert
  /-- For each generator of the piece: it is in `(m_i)`. -/
  mem : List PowCert

/-- The certificate for a piece: no singular point, or a grid. -/
inductive PieceCert where
  /-- `1` is in the ideal of the piece: no singular point. -/
  | empty (C : PowCert)
  /-- The singular points on the piece are a grid. -/
  | grid (G : GridCert)

/-- The grid of a piece certificate, as a list (empty for `empty`). -/
def PieceCert.ms : PieceCert → List (List Expr)
  | .empty _ => []
  | .grid G => [G.ms]

/-- The generators on a piece: the singular locus, and the coordinates of `Z` and of the piece. -/
noncomputable def pieceGens (M : Model) (Z piece : List ℕ) : List Expr :=
  M.gens ++ (Z ++ piece).map .var

/-- The checks of a piece certificate. -/
noncomputable def PieceCert.ok (M : Model) (Z piece : List ℕ) : PieceCert → Bool
  | .empty C => C.ok (.num 1) (pieceGens M Z piece)
  | .grid G => allTwo (fun m C => C.ok m (pieceGens M Z piece)) G.ms G.pows &&
      memOk (pieceGens M Z piece) G.ms G.mem

/-- A certificate for the singular points of an affine model with the coordinates `Z` set to `0`:
the pieces (lists of coordinates), the covering products, and one certificate for each piece. -/
structure ChartCert where
  /-- The coordinates set to `0`. -/
  Z : List ℕ
  /-- The pieces: lists of coordinates that vanish together. -/
  pieces : List (List ℕ)
  /-- For each product of one coordinate of each piece: a power in `(S, x_z : z ∈ Z)`. -/
  cover : List PowCert
  /-- The certificates of the pieces. -/
  certs : List PieceCert

/-- The grids of the pieces. -/
def ChartCert.grids (C : ChartCert) : List (List Expr) := C.certs.flatMap PieceCert.ms

/-- The checks of a `ChartCert`. -/
noncomputable def ChartCert.ok (M : Model) (C : ChartCert) : Bool :=
  C.Z.all (fun z => decide (z < M.n)) &&
    prodsOk (C.pieces.map (·.map .var)) (M.gens ++ C.Z.map .var) C.cover &&
    allTwo (fun piece pc => pc.ok M C.Z piece) C.pieces C.certs

/-- **The singular points with `x_z = 0` (`z ∈ Z`) are the points of the grids**, over every field
of characteristic 0: such a point is singular iff all `m_i` of one of the grids vanish there. -/
theorem ChartCert.isSing_iff [Field K] [CharZero K] {M : Model} {C : ChartCert}
    (h : C.ok M = true) (ctx : Context K) (hZ : ∀ z ∈ C.Z, Var.denote ctx z = 0) :
    M.IsSing ctx ↔ ∃ G ∈ C.grids, ∀ m ∈ G, m.denote ctx = 0 := by
  simp only [ChartCert.ok, Bool.and_eq_true] at h
  obtain ⟨⟨-, hcov⟩, hpc⟩ := h
  have hZv : ∀ T ∈ C.Z.map Expr.var, T.denote ctx = 0 := fun T hT => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hT; exact hZ z hz
  constructor
  · intro hS
    obtain ⟨L, hL, hLz⟩ := exists_of_prodsOk hcov fun T hT => by
      rcases List.mem_append.1 hT with hT | hT
      · exact hS T hT
      · exact hZv T hT
    obtain ⟨piece, hpiece, rfl⟩ := List.mem_map.1 hL
    obtain ⟨pc, hpcm, hpcok⟩ := exists_of_allTwo hpc piece hpiece
    -- all generators of the piece vanish
    have hgens : ∀ T ∈ pieceGens M C.Z piece, T.denote ctx = 0 := fun T hT => by
      rcases List.mem_append.1 hT with hT | hT
      · exact hS T hT
      · rw [List.map_append] at hT
        rcases List.mem_append.1 hT with hT | hT
        · exact hZv T hT
        · exact hLz T hT
    cases pc with
    | empty Ce => exact absurd hgens (PowCert.not_forall hpcok ctx)
    | grid G =>
      simp only [PieceCert.ok, Bool.and_eq_true] at hpcok
      refine ⟨G.ms, List.mem_flatMap.2 ⟨.grid G, hpcm, by simp [PieceCert.ms]⟩, fun m hm => ?_⟩
      obtain ⟨Cm, -, hCm⟩ := exists_of_allTwo hpcok.1 m hm
      exact PowCert.eq_zero hCm hgens
  · rintro ⟨G, hG, hGz⟩
    obtain ⟨pc, hpcm, hGpc⟩ := List.mem_flatMap.1 hG
    obtain ⟨piece, -, hok⟩ := exists_of_allTwo' hpc pc hpcm
    cases pc with
    | empty Ce => simp [PieceCert.ms] at hGpc
    | grid Gc =>
      simp only [PieceCert.ms, List.mem_singleton] at hGpc
      subst hGpc
      simp only [PieceCert.ok, Bool.and_eq_true] at hok
      exact fun T hT => forall_eq_zero_of_memOk hok.2 hGz T (List.mem_append_left _ hT)

/-- `ChartCert.isSing_iff` for a point given by a list. -/
theorem ChartCert.isSing_iff_list [Field K] [CharZero K] {M : Model} {C : ChartCert}
    (h : C.ok M = true) {l : List K} (hl : l.length = M.n)
    (hZ : ∀ z ∈ C.Z, ∀ hz : z < l.length, l[z] = 0) :
    M.IsSing (ctxOf l) ↔ ∃ G ∈ C.grids, ∀ m ∈ G, m.denote (ctxOf l) = 0 := by
  have hZn : ∀ z ∈ C.Z, z < M.n := fun z hz => by
    simp only [ChartCert.ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact h.1.1 z hz
  exact C.isSing_iff h (ctxOf l) fun z hz => by
    rw [var_denote_ctxOf l z (hl ▸ hZn z hz)]; exact hZ z hz _

end Arithmetica.Cert
