import Arithmetica.Basic

/-!
# The torsion sections of Computation 3.12

Computation 3.12 computes, on the Weierstrass models of the elliptic fibrations of V.1 (over
`K(l)`) and III.17 (over `K(m)`) from Comp. G4, a section `R` of order 8 and a section `P` of
order 4, and shows that the 2-division polynomial of III.17 has only one root in `K(m)`. These
are checked here in Mathlib's group law on `WeierstrassCurve.Affine.Point`:

* `V1_R_order`: `R = (12l⁴ + 144l³ + 336l² + 240l + 48, 864 l (l + 1)³ (l + 2))` has order 8;
  `2R` and `4R` are explicit, and `4R = (x(4R), 0)` is a 2-torsion point.
* `III17_P_order`: `P = (-15m⁴ + 27m² - 12, 54 i m² (m² - 1)²)` has order 4, `2P = (x(2P), 0)`.
* `III17_two_division`: `x³ + Ax + B = 0` in `K(m)` only for `x = x(2P)`, because the quadratic
  factor has discriminant `-1296 (m² - 1)³` and `c(m² - 1)` is not a square in `K(m)`
  (`not_sq_ratfunc`, via the integral closedness of `K[m]`).

The point formulas hold over every field `F` and every `l`, `m` satisfying explicit hypotheses
(`V1Hyp`, `III17Hyp`: characteristic not 2 or 3, the points `l = 0, -1, -2`, resp. `m = 0, ±1`,
excluded, and `i² = -1`); `V1Hyp.ratFunc` and `III17Hyp.ratFunc` show that they hold at the
generic point, in `K(l)` and `K(m)`. The comparison of the `y`-coordinates with Comp. G4: there
`y(R)² = 746496 l²(l + 1)⁶(l + 2)²` with `746496 = 864²`, and `y(P)² = -2916 m⁴(m² - 1)⁴`, so `P`
is defined over `ℚ(i)(m)`.

Shioda–Tate, the height pairing and the conclusions about `MW` and the lattices stay on paper
(see `Lattices.lean` for their finite part).
-/

namespace Arithmetica

open WeierstrassCurve WeierstrassCurve.Affine

variable {F : Type*} [Field F]

/-- The short Weierstrass curve `y² = x³ + Ax + B`. -/
def shortW (A B : F) : WeierstrassCurve F := ⟨0, 0, 0, A, B⟩

/-- The equation of `shortW A B` is `y² = x³ + Ax + B`. -/
theorem shortW_equation {A B x y : F} :
    (shortW A B).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + A * x + B := by
  rw [equation_iff]; simp [shortW]

/-- A point with `2y ≠ 0` is nonsingular. -/
theorem shortW_nonsingular_Y {A B x y : F} (he : y ^ 2 = x ^ 3 + A * x + B) (hy : 2 * y ≠ 0) :
    (shortW A B).toAffine.Nonsingular x y := by
  rw [nonsingular_iff']
  exact ⟨shortW_equation.2 he, Or.inr (by simpa [shortW] using hy)⟩

/-- A point `(x, 0)` with `3x² + A ≠ 0` is nonsingular. -/
theorem shortW_nonsingular_X {A B x : F} (he : 0 = x ^ 3 + A * x + B) (hx : 3 * x ^ 2 + A ≠ 0) :
    (shortW A B).toAffine.Nonsingular x 0 := by
  rw [nonsingular_iff']
  refine ⟨shortW_equation.2 (by rw [← he]; ring), Or.inl ?_⟩
  simp only [shortW, zero_mul, mul_zero, zero_sub, add_zero]
  intro e; apply hx; linear_combination -e

/-- Doubling on `y² = x³ + Ax + B`, with the slope `ℓ = (3x² + A)/(2y)` cleared:
`x' = ℓ² - 2x` and `y' = -(ℓ(x' - x) + y)`. -/
theorem shortW_double [DecidableEq F] {A B x y x' y' : F}
    {h : (shortW A B).toAffine.Nonsingular x y}
    {h' : (shortW A B).toAffine.Nonsingular x' y'} (hy : 2 * y ≠ 0)
    (hx' : (3 * x ^ 2 + A) ^ 2 = (x' + 2 * x) * (2 * y) ^ 2)
    (hy' : (3 * x ^ 2 + A) * (x' - x) = -(y' + y) * (2 * y)) :
    Point.some x y h + Point.some x y h = Point.some x' y' h' := by
  have hne : y ≠ (shortW A B).toAffine.negY x y := by
    simp only [negY, shortW, zero_mul, sub_zero]
    intro e; apply hy; linear_combination e
  have h2 : (2 : F) ≠ 0 := left_ne_zero_of_mul hy
  have hy0 : y ≠ 0 := right_ne_zero_of_mul hy
  rw [Point.add_self_of_Y_ne hne, Point.some.injEq, slope_of_Y_ne rfl hne]
  have hℓ : (3 * x ^ 2 + 2 * (shortW A B).a₂ * x + (shortW A B).a₄ - (shortW A B).a₁ * y) /
      (y - (shortW A B).toAffine.negY x y) = (3 * x ^ 2 + A) / (2 * y) := by
    simp only [negY, shortW, zero_mul, sub_zero, mul_zero, add_zero]; congr 1; ring
  rw [hℓ]
  have hX : (shortW A B).toAffine.addX x x ((3 * x ^ 2 + A) / (2 * y)) = x' := by
    simp only [addX, shortW, zero_mul, add_zero, sub_zero]
    field_simp; linear_combination hx'
  refine ⟨hX, ?_⟩
  rw [addY, negAddY, hX]
  simp only [negY, shortW, zero_mul, sub_zero]
  field_simp; linear_combination -hy'

/-- A point `(x, 0)` is a 2-torsion point. -/
theorem shortW_two_torsion [DecidableEq F] {A B x : F} {h : (shortW A B).toAffine.Nonsingular x 0} :
    Point.some x 0 h + Point.some x 0 h = 0 :=
  Point.add_self_of_Y_eq (by simp [negY, shortW])


/-! ## V.1: a section of order 8 -/

/-- `A` of the Weierstrass model of V.1 over `K(l)` (Comp. G4). -/
def A1 (l : F) : F :=
  -432 * l ^ 8 + 6912 * l ^ 6 + 13824 * l ^ 5 - 27648 * l ^ 3 - 41472 * l ^ 2 - 27648 * l - 6912

/-- `B` of the Weierstrass model of V.1 over `K(l)` (Comp. G4). -/
def B1 (l : F) : F :=
  3456 * l ^ 12 - 82944 * l ^ 10 - 165888 * l ^ 9 + 331776 * l ^ 8 + 1658880 * l ^ 7 +
    2709504 * l ^ 6 + 2985984 * l ^ 5 + 3732480 * l ^ 4 + 4423680 * l ^ 3 + 3317760 * l ^ 2 +
    1327104 * l + 221184

/-- `x(R) = 12l⁴ + 144l³ + 336l² + 240l + 48`. -/
def xR (l : F) : F := 12 * l ^ 4 + 144 * l ^ 3 + 336 * l ^ 2 + 240 * l + 48
/-- `y(R) = 864 l (l + 1)³ (l + 2)`. -/
def yR (l : F) : F := 864 * l * (l + 1) ^ 3 * (l + 2)
/-- `x(2R)`. -/
def x2R (l : F) : F := 12 * l ^ 4 + 48 * l ^ 2 + 96 * l + 48
/-- `y(2R) = 864 l² (l + 1)²`. -/
def y2R (l : F) : F := 864 * l ^ 2 * (l + 1) ^ 2
/-- `x(4R)`; `4R = (x(4R), 0)` is a 2-torsion point. -/
def x4R (l : F) : F := 12 * l ^ 4 - 96 * l ^ 2 - 192 * l - 96

/-- The hypotheses under which the formulas for `R` hold: characteristic not 2 or 3, and
`l ≠ 0, -1, -2` (true for the generic point `l` of the base, `K(l)`). -/
structure V1Hyp (l : F) : Prop where
  two : (2 : F) ≠ 0
  three : (3 : F) ≠ 0
  l0 : l ≠ 0
  l1 : l + 1 ≠ 0
  l2 : l + 2 ≠ 0

/-- `864 = 2⁵ · 3³ ≠ 0`. -/
theorem V1Hyp.c864 {l : F} (h : V1Hyp l) : (864 : F) ≠ 0 := by
  have : (864 : F) = 2 ^ 5 * 3 ^ 3 := by norm_num
  rw [this]; exact mul_ne_zero (pow_ne_zero _ h.two) (pow_ne_zero _ h.three)

/-- `2y(R) ≠ 0`. -/
theorem V1Hyp.yR_ne {l : F} (h : V1Hyp l) : 2 * yR l ≠ 0 := by
  simp only [yR]
  exact mul_ne_zero h.two (mul_ne_zero (mul_ne_zero (mul_ne_zero h.c864 h.l0)
    (pow_ne_zero _ h.l1)) h.l2)

/-- `2y(2R) ≠ 0`. -/
theorem V1Hyp.y2R_ne {l : F} (h : V1Hyp l) : 2 * y2R l ≠ 0 := by
  simp only [y2R]
  exact mul_ne_zero h.two (mul_ne_zero (mul_ne_zero h.c864 (pow_ne_zero _ h.l0))
    (pow_ne_zero _ h.l1))

/-- `R = (x(R), y(R))` lies on the curve and is nonsingular. -/
theorem V1Hyp.nsR {l : F} (h : V1Hyp l) :
    (shortW (A1 l) (B1 l)).toAffine.Nonsingular (xR l) (yR l) :=
  shortW_nonsingular_Y (by simp only [xR, yR, A1, B1]; ring) h.yR_ne

/-- `2R = (x(2R), y(2R))` lies on the curve and is nonsingular. -/
theorem V1Hyp.ns2R {l : F} (h : V1Hyp l) :
    (shortW (A1 l) (B1 l)).toAffine.Nonsingular (x2R l) (y2R l) :=
  shortW_nonsingular_Y (by simp only [x2R, y2R, A1, B1]; ring) h.y2R_ne

/-- `4R = (x(4R), 0)` is nonsingular: `3x(4R)² + A = 20736 (l + 1)⁴ ≠ 0`. -/
theorem V1Hyp.ns4R {l : F} (h : V1Hyp l) :
    (shortW (A1 l) (B1 l)).toAffine.Nonsingular (x4R l) 0 := by
  refine shortW_nonsingular_X (by simp only [x4R, A1, B1]; ring) ?_
  have e : 3 * x4R l ^ 2 + A1 l = 2 ^ 8 * 3 ^ 4 * (l + 1) ^ 4 := by simp only [x4R, A1]; ring
  rw [e]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h.two) (pow_ne_zero _ h.three)) (pow_ne_zero _ h.l1)

/-- Computation 3.12: on the Weierstrass model of V.1 over `K(l)`, the section `R` with
`x(R) = 12l⁴ + 144l³ + 336l² + 240l + 48` has order 8 in Mathlib's group law: `2R` and `4R` are
computed explicitly, and `4R = (x(4R), 0)` is a 2-torsion point. -/
theorem V1_R_order [DecidableEq F] {l : F} (h : V1Hyp l) :
    addOrderOf (Point.some (W' := (shortW (A1 l) (B1 l)).toAffine) _ _ h.nsR) = 8 := by
  set R := Point.some (W' := (shortW (A1 l) (B1 l)).toAffine) _ _ h.nsR
  have e2 : R + R = Point.some _ _ h.ns2R :=
    shortW_double h.yR_ne (by simp only [xR, yR, x2R, A1]; ring)
      (by simp only [xR, yR, x2R, y2R, A1]; ring)
  have e4 : Point.some _ _ h.ns2R + Point.some _ _ h.ns2R =
      Point.some (W' := (shortW (A1 l) (B1 l)).toAffine) _ _ h.ns4R :=
    shortW_double h.y2R_ne (by simp only [x2R, y2R, x4R, A1]; ring)
      (by simp only [x2R, y2R, x4R, A1]; ring)
  have h4 : (2 ^ 2 : ℕ) • R = Point.some _ _ h.ns4R := by
    rw [show (2 ^ 2 : ℕ) = 2 + 2 from rfl, add_nsmul, two_nsmul, e2, e4]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine addOrderOf_eq_prime_pow (p := 2) (n := 2) ?_ ?_
  · rw [h4]; exact Point.some_ne_zero _
  · rw [pow_succ, mul_nsmul, h4, two_nsmul, shortW_two_torsion]

/-! ## III.17: a section of order 4 -/

/-- `A` of the Weierstrass model of III.17 over `K(m)` (Comp. G4). -/
def A17 (m : F) : F := -27 * m ^ 8 + 486 * m ^ 6 - 1323 * m ^ 4 + 1296 * m ^ 2 - 432

/-- `B` of the Weierstrass model of III.17 over `K(m)` (Comp. G4). -/
def B17 (m : F) : F :=
  54 * m ^ 12 + 1458 * m ^ 10 - 9882 * m ^ 8 + 23814 * m ^ 6 - 27540 * m ^ 4 + 15552 * m ^ 2 - 3456

/-- `x(P) = -15m⁴ + 27m² - 12`. -/
def xP (m : F) : F := -15 * m ^ 4 + 27 * m ^ 2 - 12
/-- `y(P) = 54 i m² (m² - 1)²`, with `i² = -1`. -/
def yP (m i : F) : F := 54 * i * m ^ 2 * (m ^ 2 - 1) ^ 2
/-- `x(2P) = -6m⁴ + 18m² - 12`; `2P = (x(2P), 0)` is a 2-torsion point. -/
def x2P (m : F) : F := -6 * m ^ 4 + 18 * m ^ 2 - 12

/-- The hypotheses for `P`: characteristic not 2 or 3, `i² = -1`, `m ≠ 0` and `m² ≠ 1`. -/
structure III17Hyp (m i : F) : Prop where
  two : (2 : F) ≠ 0
  three : (3 : F) ≠ 0
  sqrt : i ^ 2 = -1
  m0 : m ≠ 0
  m1 : m ^ 2 - 1 ≠ 0

/-- `i ≠ 0`. -/
theorem III17Hyp.i_ne {m i : F} (h : III17Hyp m i) : i ≠ 0 := by
  rintro rfl; have := h.sqrt; norm_num at this

/-- `2y(P) ≠ 0`. -/
theorem III17Hyp.yP_ne {m i : F} (h : III17Hyp m i) : 2 * yP m i ≠ 0 := by
  have c : (54 : F) = 2 * 3 ^ 3 := by norm_num
  simp only [yP, c]
  exact mul_ne_zero h.two (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.two
    (pow_ne_zero _ h.three)) h.i_ne) (pow_ne_zero _ h.m0)) (pow_ne_zero _ h.m1))

/-- `P = (x(P), y(P))` lies on the curve (using `i² = -1`) and is nonsingular. -/
theorem III17Hyp.nsP {m i : F} (h : III17Hyp m i) :
    (shortW (A17 m) (B17 m)).toAffine.Nonsingular (xP m) (yP m i) :=
  shortW_nonsingular_Y (by
    linear_combination (norm := (simp only [xP, yP, A17, B17]; ring1))
      (2916 * m ^ 4 * (m ^ 2 - 1) ^ 4) * h.sqrt) h.yP_ne

/-- `2P = (x(2P), 0)` is nonsingular: `3x(2P)² + A = 81 m⁴ (m² - 1)² ≠ 0`. -/
theorem III17Hyp.ns2P {m i : F} (h : III17Hyp m i) :
    (shortW (A17 m) (B17 m)).toAffine.Nonsingular (x2P m) 0 := by
  refine shortW_nonsingular_X (by simp only [x2P, A17, B17]; ring) ?_
  have e : 3 * x2P m ^ 2 + A17 m = 3 ^ 4 * m ^ 4 * (m ^ 2 - 1) ^ 2 := by
    simp only [x2P, A17]; ring
  rw [e]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h.three) (pow_ne_zero _ h.m0)) (pow_ne_zero _ h.m1)

/-- Computation 3.12: on the Weierstrass model of III.17 over `K(m)`, the section `P` with
`x(P) = -15m⁴ + 27m² - 12` (and `y(P) = 54 i m²(m² - 1)²`) has order 4: `2P = (x(2P), 0)`. -/
theorem III17_P_order [DecidableEq F] {m i : F} (h : III17Hyp m i) :
    addOrderOf (Point.some (W' := (shortW (A17 m) (B17 m)).toAffine) _ _ h.nsP) = 4 := by
  set P := Point.some (W' := (shortW (A17 m) (B17 m)).toAffine) _ _ h.nsP
  have e2 : P + P = Point.some _ _ h.ns2P :=
    shortW_double h.yP_ne
      (by linear_combination (norm := (simp only [xP, yP, x2P, A17]; ring1))
            (-(x2P m + 2 * xP m) * 11664 * m ^ 4 * (m ^ 2 - 1) ^ 4) * h.sqrt)
      (by linear_combination (norm := (simp only [xP, yP, x2P, A17]; ring1))
            (5832 * m ^ 4 * (m ^ 2 - 1) ^ 4) * h.sqrt)
  have h2 : (2 ^ 1 : ℕ) • P = Point.some _ _ h.ns2P := by rw [pow_one, two_nsmul, e2]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine addOrderOf_eq_prime_pow (p := 2) (n := 1) ?_ ?_
  · rw [h2]; exact Point.some_ne_zero _
  · rw [pow_succ, mul_nsmul, h2, two_nsmul, shortW_two_torsion]


/-! ## III.17: the only 2-torsion section -/

section RatFunc

open Polynomial

variable {K : Type*} [Field K]

/-- `c(X² - 1)` is not a square in `K[X]` when `2c ≠ 0`. -/
theorem not_sq_poly {c : K} (h2 : (2 : K) ≠ 0) (hc : c ≠ 0) (p : K[X]) :
    p ^ 2 ≠ C c * (X ^ 2 - 1) := by
  intro h
  have h1 : p.eval 1 = 0 := by
    simpa using congrArg (eval 1) h
  have hd := congrArg (fun q => (derivative q).eval 1) h
  simp only [derivative_pow, derivative_mul, derivative_C, derivative_sub, derivative_one] at hd
  simp [h1, hc, h2] at hd

/-- `c(X² - 1)` is not a square in `K(X)` when `2c ≠ 0`. -/
theorem not_sq_ratfunc {c : K} (h2 : (2 : K) ≠ 0) (hc : c ≠ 0) (s : RatFunc K) :
    s ^ 2 ≠ algebraMap K[X] (RatFunc K) (C c * (X ^ 2 - 1)) := by
  intro hs
  have hint : IsIntegral K[X] s := by
    refine ⟨X ^ 2 - C (C c * (X ^ 2 - 1)), monic_X_pow_sub_C _ (by norm_num), ?_⟩
    simp [eval₂_sub, hs]
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  apply not_sq_poly h2 hc p
  apply IsFractionRing.injective K[X] (RatFunc K)
  rw [map_pow, hp, hs]

/-- The cubic factors as `x³ + Ax + B = (x - x(2P))(x² + x(2P) x + x(2P)² + A)`. -/
theorem III17_cubic_factor {F : Type*} [Field F] (m x : F) :
    x ^ 3 + A17 m * x + B17 m = (x - x2P m) * (x ^ 2 + x2P m * x + (x2P m ^ 2 + A17 m)) := by
  simp only [A17, B17, x2P]; ring

/-- Computation 3.12: over `K(m)` (characteristic not 2 or 3), the 2-division polynomial
`x³ + Ax + B` of the model of III.17 has only one root, `x(2P)`: the quadratic factor has
discriminant `-1296 (m² - 1)³`, which is not a square in `K(m)`. So III.17 has only one 2-torsion
section, and its Mordell–Weil group is not `ℤ/2 × ℤ/4`. -/
theorem III17_two_division (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (x : RatFunc K)
    (hx : x ^ 3 + A17 RatFunc.X * x + B17 RatFunc.X = 0) : x = x2P RatFunc.X := by
  rw [III17_cubic_factor] at hx
  rcases mul_eq_zero.1 hx with h | h
  · exact sub_eq_zero.1 h
  exfalso
  set m : RatFunc K := RatFunc.X
  have hm : m ^ 2 - 1 ≠ 0 := by
    have : m ^ 2 - 1 = algebraMap K[X] (RatFunc K) (X ^ 2 - 1) := by
      simp [m, RatFunc.algebraMap_X]
    rw [this]
    exact (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2
      (X_pow_sub_C_ne_zero (by norm_num) 1)
  have h36K : (36 : K) ≠ 0 := by
    have : (36 : K) = 2 ^ 2 * 3 ^ 2 := by norm_num
    rw [this]; exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)
  have h36 : (36 : RatFunc K) ≠ 0 := by
    rw [← map_ofNat (algebraMap K (RatFunc K)) 36]
    exact (map_ne_zero_iff _ (algebraMap K (RatFunc K)).injective).2 h36K
  -- `(2x + x(2P))² = -1296 (m² - 1)³`, so `-(m² - 1)` would be a square
  have hsq : (2 * x + x2P m) ^ 2 = -1296 * (m ^ 2 - 1) ^ 3 := by
    linear_combination (norm := (simp only [x2P, A17]; ring1)) 4 * h
  apply not_sq_ratfunc h2 (neg_ne_zero.2 one_ne_zero) ((2 * x + x2P m) / (36 * (m ^ 2 - 1)))
  have e : algebraMap K[X] (RatFunc K) (C (-1) * (X ^ 2 - 1)) = -(m ^ 2 - 1) := by
    simp [m, RatFunc.algebraMap_X]
  rw [e, div_pow, hsq]
  field_simp
  ring

/-- A nonzero element of `K` stays nonzero in `K(X)`. -/
theorem ratFunc_const_ne {c : K} (hc : c ≠ 0) : algebraMap K (RatFunc K) c ≠ 0 :=
  (map_ne_zero_iff _ (algebraMap K (RatFunc K)).injective).2 hc

/-- `X + c ≠ 0` in `K(X)`. -/
theorem ratFunc_X_add_ne (c : K) : (RatFunc.X : RatFunc K) + algebraMap K (RatFunc K) c ≠ 0 := by
  have : (RatFunc.X : RatFunc K) + algebraMap K (RatFunc K) c =
      algebraMap K[X] (RatFunc K) (X + C c) := by
    simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [this]
  exact (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 (X_add_C_ne_zero c)

/-- The hypotheses of `V1_R_order` hold at the generic point `l` of the base, in `K(l)`. -/
theorem V1Hyp.ratFunc (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) : V1Hyp (RatFunc.X : RatFunc K) where
  two := by rw [← map_ofNat (algebraMap K (RatFunc K)) 2]; exact ratFunc_const_ne h2
  three := by rw [← map_ofNat (algebraMap K (RatFunc K)) 3]; exact ratFunc_const_ne h3
  l0 := RatFunc.X_ne_zero
  l1 := by simpa using ratFunc_X_add_ne (1 : K)
  l2 := by simpa [map_ofNat] using ratFunc_X_add_ne (2 : K)

/-- The hypotheses of `III17_P_order` hold at the generic point `m`, in `K(m)`, for `K ∋ i`. -/
theorem III17Hyp.ratFunc (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {i : K} (hi : i ^ 2 = -1) :
    III17Hyp (RatFunc.X : RatFunc K) (algebraMap K (RatFunc K) i) where
  two := by rw [← map_ofNat (algebraMap K (RatFunc K)) 2]; exact ratFunc_const_ne h2
  three := by rw [← map_ofNat (algebraMap K (RatFunc K)) 3]; exact ratFunc_const_ne h3
  sqrt := by rw [← map_pow, hi, map_neg, map_one]
  m0 := RatFunc.X_ne_zero
  m1 := by
    have : (RatFunc.X : RatFunc K) ^ 2 - 1 = algebraMap K[X] (RatFunc K) (X ^ 2 - 1) := by
      simp [RatFunc.algebraMap_X]
    rw [this]
    exact (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2
      (X_pow_sub_C_ne_zero (by norm_num) 1)

end RatFunc

end Arithmetica
