import Mathlib

/-!
# V.6 is of general type: the arithmetic (Computation 3.14, plan item 16)

The proof in the article bounds the plurigenera `P_n` of V.6 from below by counting conditions on
sections `s` of `𝒪(3n/2, 3n/2, 3n/2)` on `Y = (ℙ¹)³` (`n` even). The geometric inputs (log
discrepancies, log canonical thresholds of tangent cones, the snc models at O and `(-2, -2, -2)`)
are not formalized. What is checked here:

* the inequality chain at the points B, D, E, F, G, and the resulting bound on `γ_E`
  (`chain`, `gamma_le_of_lct`), so that vanishing to order `n/2` suffices there
  (`ord_ge_of_mult`); the value `γ = 1/2` along the lines at infinity (`gamma_lines`); and the
  bound `γ_E ≤ ord_E(m_p)` at the log canonical points on those lines (`gamma_le_of_lc`);
* the counts of monomials behind the bounds: `(d + 1)³` sections of `𝒪(d, d, d)`
  (`card_sections`), `(d + 1) k(k + 1)/2` conditions for vanishing to order `k` along a coordinate
  line (`card_line`), and `m(m + 1)(m + 2)/6` for order `m` at a point (`card_point`);
* the count of the article, `(162 - 27 - 2 - 15 - 104)/48 = 7/24` (`count_lead`), and the exact
  lower bound it comes from: for `n = 2j`, `P_n ≥ (7/3) j³ - (27/2) j² - (41/6) j + 1`
  (`count_exact`), which is positive for `j ≥ 7` and at least `j³` for `j ≥ 20`
  (`count_pos`, `count_ge_cube`).
-/

namespace Arithmetica

namespace V6

/-! ### Discrepancies -/

/-- Computation 3.14, the points B, D, E, F, G. Let `A = a(E, Y) + 1` be the log discrepancy of a
divisor `E` over `p`, `ordB = ord_E(B)` and `ordm = ord_E(m_p)`. The lct of the tangent cone
gives `A ≥ (3/5) ordB`, the smooth threefold `Y` gives `A ≥ 3 ordm`, and `ordm ≥ 1`. Then
`-a_E = ordB/2 + 1 - A ≤ 1 - A/6 ≤ 1 - ordm/2 ≤ ordm/2`. -/
theorem chain {A ordB ordm : ℚ} (hB : A ≥ 3 / 5 * ordB) (hm : A ≥ 3 * ordm) (h1 : ordm ≥ 1) :
    ordB / 2 + 1 - A ≤ 1 - A / 6 ∧ 1 - A / 6 ≤ 1 - ordm / 2 ∧ 1 - ordm / 2 ≤ ordm / 2 :=
  ⟨by linarith, by linarith, by linarith⟩

/-- `γ_E = max(0, -a_E - (1 - 1/r))` with `a_E = A - 1 - ordB/2` and ramification index
`r ≥ 1`: at the points B, D, E, F, G, `γ_E ≤ ord_E(m_p)/2`. -/
theorem gamma_le_of_lct {A ordB ordm r : ℚ} (hB : A ≥ 3 / 5 * ordB) (hm : A ≥ 3 * ordm)
    (h1 : ordm ≥ 1) (hr : r ≥ 1) :
    max 0 (-(A - 1 - ordB / 2) - (1 - 1 / r)) ≤ ordm / 2 := by
  have hr' : 1 / r ≤ 1 := by rw [div_le_one (by linarith)]; exact hr
  obtain ⟨c1, c2, c3⟩ := chain hB hm h1
  exact max_le (by linarith) (by linarith)

/-- So `mult_p(s) ≥ n/2` suffices at these points: if `ord_E(s) ≥ mult_p(s) · ord_E(m_p)`, then
`ord_E(s) ≥ n γ_E`. -/
theorem ord_ge_of_mult {n mult ordm ords γ : ℚ} (hn : n ≥ 0) (hγ : γ ≤ ordm / 2)
    (hords : ords ≥ mult * ordm) (hmult : mult ≥ n / 2) (h1 : ordm ≥ 1) : ords ≥ n * γ := by
  nlinarith

/-- Along the lines at infinity `a_E = -1` and `r = 2`, so `γ = 1/2`. -/
theorem gamma_lines : max (0 : ℚ) (-(-1) - (1 - 1 / 2)) = 1 / 2 := by norm_num

/-- At the points on the lines at infinity the pair is log canonical (`a_E ≥ -1`, the tangent
cone has lct `1/2`), so `γ_E ≤ 1 ≤ ord_E(m_p)` and `mult_p(s) ≥ n` suffices. -/
theorem gamma_le_of_lc {a ordm r : ℚ} (hlc : a ≥ -1) (h1 : ordm ≥ 1) (hr : r ≥ 1) :
    max 0 (-a - (1 - 1 / r)) ≤ ordm := by
  have hr' : 1 / r ≤ 1 := by rw [div_le_one (by linarith)]; exact hr
  have hr0 : 0 < 1 / r := by positivity
  exact max_le (by linarith) (by linarith)

/-! ### Counting monomials -/

/-- The monomials `x^a y^b z^c` of `𝒪(d, d, d)` in an affine chart: `(d + 1)³` sections. -/
theorem card_sections (d : ℕ) :
    (Finset.range (d + 1) ×ˢ Finset.range (d + 1) ×ˢ Finset.range (d + 1)).card = (d + 1) ^ 3 := by
  simp [Finset.card_product]; ring

/-- The monomials `x^a y^b` of degree `s`, as pairs `(a, b)`. -/
def deg2 (s : ℕ) : Finset (ℕ × ℕ) := Finset.HasAntidiagonal.antidiagonal s

/-- The monomials `x^a y^b` with `a + b < k`, counted by degree: `k(k + 1)/2`. -/
theorem card_deg_lt_two (k : ℕ) :
    ((Finset.range k).sigma fun s => deg2 s).card * 2 = k * (k + 1) := by
  rw [Finset.card_sigma]
  simp only [deg2, Finset.Nat.card_antidiagonal]
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, add_mul, ih]; ring

/-- Vanishing to order `k` along the line `x = y = 0` kills the monomials `x^a y^b z^c` with
`a + b < k`, `c ≤ d`: `(d + 1) k(k + 1)/2` conditions. -/
theorem card_line (d k : ℕ) :
    (((Finset.range k).sigma fun s => deg2 s) ×ˢ Finset.range (d + 1)).card * 2 =
      (d + 1) * (k * (k + 1)) := by
  rw [Finset.card_product, Finset.card_range, mul_comm, ← mul_assoc, mul_comm 2,
    card_deg_lt_two, mul_comm]

/-- The monomials `x^a y^b z^c` of degree `s`, as `(a, (b, c))` with `a + t = s`, `b + c = t`. -/
def deg3 (s : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (deg2 s).sigma (fun p => deg2 p.2)
    |>.map (Equiv.sigmaEquivProd _ _).toEmbedding

/-- There are `(s + 1)(s + 2)/2` of them. -/
theorem card_deg3 (s : ℕ) : (deg3 s).card * 2 = (s + 1) * (s + 2) := by
  rw [deg3, Finset.card_map, Finset.card_sigma, deg2,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [deg2, Finset.Nat.card_antidiagonal]
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ', add_mul]
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero] at ih ⊢
    rw [ih]; ring

/-- Vanishing to order `m` at a point kills the monomials of degree `< m` in three variables:
`Σ_{s<m} (s + 1)(s + 2)/2 = m(m + 1)(m + 2)/6` conditions. -/
theorem card_point (m : ℕ) :
    ((Finset.range m).sigma fun s => deg3 s).card * 6 = m * (m + 1) * (m + 2) := by
  rw [Finset.card_sigma]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have := card_deg3 m
    nlinarith

/-! ### The count -/

/-- The count of Computation 3.14, in units of `n³/48`: `h⁰ = (27/8) n³`, the three lines at
infinity `3 · (3/16) n³`, the points O and `(-2, -2, -2)` and the 15 points B–G `(n/2)³/6` each,
and the 13 points at infinity `n³/6` each. -/
theorem count_lead :
    (27 / 8 : ℚ) = 162 / 48 ∧ 3 * ((1 / 2) ^ 2 / 2 * (3 / 2) : ℚ) = 27 / 48 ∧
      (2 + 15) * ((1 / 2) ^ 3 / 6 : ℚ) = 17 / 48 ∧ 13 * (1 / 6 : ℚ) = 104 / 48 ∧
      ((162 - 27 - 2 - 15 - 104) / 48 : ℚ) = 7 / 24 := by
  norm_num

/-- The exact lower bound for `n = 2j`, `d = 3j`: sections of `𝒪(d, d, d)` minus vanishing to
order `j` along the three lines and at the 17 points O, `(-2, -2, -2)`, B–G, and to order `2j` at
the 13 points at infinity. Its leading coefficient is `7/3 = (7/24) · 2³`. -/
theorem count_exact (j : ℚ) :
    (3 * j + 1) ^ 3 - 3 * ((3 * j + 1) * (j * (j + 1)) / 2) - 17 * (j * (j + 1) * (j + 2) / 6) -
        13 * (2 * j * (2 * j + 1) * (2 * j + 2) / 6) =
      7 / 3 * j ^ 3 - 27 / 2 * j ^ 2 - 41 / 6 * j + 1 := by
  ring

/-- The lower bound is positive for `j ≥ 7` (`n ≥ 14`). -/
theorem count_pos {j : ℚ} (hj : j ≥ 7) : 7 / 3 * j ^ 3 - 27 / 2 * j ^ 2 - 41 / 6 * j + 1 > 0 := by
  nlinarith [sq_nonneg (j - 7), mul_nonneg (sub_nonneg.2 hj) (sq_nonneg j)]

/-- It grows like `j³`: at least `j³` for `j ≥ 20`, so `P_n ≥ n³/8` for `n ≥ 40`. -/
theorem count_ge_cube {j : ℚ} (hj : j ≥ 20) :
    7 / 3 * j ^ 3 - 27 / 2 * j ^ 2 - 41 / 6 * j + 1 ≥ j ^ 3 := by
  nlinarith [sq_nonneg (j - 20), mul_nonneg (sub_nonneg.2 hj) (sq_nonneg j)]

end V6

end Arithmetica
