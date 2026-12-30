import Mathlib.Tactic.NormNum

/-!
# Diophantus' solutions

Plan item 9, the transcription check: Diophantus' own numerical solutions, read in Heath's
translation (1910), satisfy the systems of the Book tables of `arithmetica-inventory.typ`. Generated
by `arithmetica-inventory-solutions.py --lean` from `arithmetica-inventory-solutions.toml`; do not
edit. Each theorem takes the given numbers, Diophantus' answer and the derived quantities (such as
`s = x + y + z`, or `k`, `t` of a right triangle) as hypotheses, and states the table's system, with
the square and cube roots as rational witnesses; `norm_num` checks it over ℚ. Where the answer
depends on a parameter, the theorem is stated at the sample values of the data file (`_at1`, ...).
In II.18 the numbers of the text belong to II.17: its theorem states which relations fail. Without
numbers in Heath, and so without a theorem: Cor. I.34, Cor. I.38, II.1, II.2, II.3, II.4, II.5,
V.19.
-/

namespace Arithmetica.Solutions

/-- **I.1** (Heath, p. 131). The given numbers and Diophantus' answer satisfy the system of the Book
table. -/
theorem I_1 (a b x y : ℚ) (e_a : a = 100) (e_b : b = 40) (e_x : x = 70) (e_y : y = 30) :
    x + y = a ∧ x - y = b := by
  subst e_y e_x e_b e_a
  norm_num

/-- **I.2** (Heath, p. 131). The given numbers and Diophantus' answer satisfy the system of the Book
table. -/
theorem I_2 (a m x y : ℚ) (e_a : a = 60) (e_m : m = 3) (e_x : x = 45) (e_y : y = 15) :
    x + y = a ∧ x = m * y := by
  subst e_y e_x e_m e_a
  norm_num

/-- **I.3** (Heath, p. 132). The given numbers and Diophantus' answer satisfy the system of the Book
table. -/
theorem I_3 (a m b x y : ℚ) (e_a : a = 80) (e_m : m = 3) (e_b : b = 4) (e_x : x = 61)
    (e_y : y = 19) :
    x + y = a ∧ x = m * y + b := by
  subst e_y e_x e_b e_m e_a
  norm_num

/-- **I.4** (Heath, p. 132). The given numbers and Diophantus' answer satisfy the system of the Book
table. -/
theorem I_4 (m b x y : ℚ) (e_m : m = 5) (e_b : b = 20) (e_x : x = 25) (e_y : y = 5) :
    x = m * y ∧ x - y = b := by
  subst e_y e_x e_b e_m
  norm_num

/-- **I.5** (Heath, p. 132). The given numbers and Diophantus' answer satisfy the system of the Book
table. Fractions 1/3 of the first and 1/5 of the second add to 30. -/
theorem I_5 (a m n b x y : ℚ) (e_a : a = 100) (e_m : m = 3) (e_n : n = 5) (e_b : b = 30)
    (e_x : x = 75) (e_y : y = 25) :
    x + y = a ∧ x / m + y / n = b := by
  subst e_y e_x e_b e_n e_m e_a
  norm_num

/-- **I.6** (Heath, p. 132). The given numbers and Diophantus' answer satisfy the system of the Book
table. 1/4 of the first exceeds 1/6 of the second by 20. -/
theorem I_6 (a m n b x y : ℚ) (e_a : a = 100) (e_m : m = 4) (e_n : n = 6) (e_b : b = 20)
    (e_x : x = 88) (e_y : y = 12) :
    x + y = a ∧ x / m - y / n = b := by
  subst e_y e_x e_b e_n e_m e_a
  norm_num

/-- **I.7** (Heath, p. 133). The given numbers and Diophantus' answer satisfy the system of the Book
table. -/
theorem I_7 (a b m x : ℚ) (e_a : a = 20) (e_b : b = 100) (e_m : m = 3) (e_x : x = 140) :
    x - a = m * (x - b) := by
  subst e_x e_m e_b e_a
  norm_num

/-- **I.8** (Heath, p. 133). The given numbers and Diophantus' answer satisfy the system of the Book
table. -/
theorem I_8 (a b m x : ℚ) (e_a : a = 100) (e_b : b = 20) (e_m : m = 3) (e_x : x = 20) :
    x + a = m * (x + b) := by
  subst e_x e_m e_b e_a
  norm_num

/-- **I.9** (Heath, p. 133). The given numbers and Diophantus' answer satisfy the system of the Book
table. -/
theorem I_9 (a b m x : ℚ) (e_a : a = 100) (e_b : b = 20) (e_m : m = 6) (e_x : x = 4) :
    a - x = m * (b - x) := by
  subst e_x e_m e_b e_a
  norm_num

/-- **I.10** (Heath, p. 133). The given numbers and Diophantus' answer satisfy the system of the
Book table. -/
theorem I_10 (a b m x : ℚ) (e_a : a = 100) (e_b : b = 20) (e_m : m = 4) (e_x : x = 76) :
    b + x = m * (a - x) := by
  subst e_x e_m e_b e_a
  norm_num

/-- **I.11** (Heath, p. 133). The given numbers and Diophantus' answer satisfy the system of the
Book table. -/
theorem I_11 (a b m x : ℚ) (e_a : a = 20) (e_b : b = 100) (e_m : m = 3) (e_x : x = 160) :
    x + a = m * (x - b) := by
  subst e_x e_m e_b e_a
  norm_num

/-- **I.12** (Heath, p. 134). The given numbers and Diophantus' answer satisfy the system of the
Book table. The divisions (80, 20) and (60, 40). -/
theorem I_12 (a m n x1 y1 x2 y2 : ℚ) (e_a : a = 100) (e_m : m = 2) (e_n : n = 3) (e_x1 : x1 = 80)
    (e_y1 : y1 = 20) (e_x2 : x2 = 40) (e_y2 : y2 = 60) :
    x1 + y1 = a ∧ x2 + y2 = a ∧ x1 = m * x2 ∧ y2 = n * y1 := by
  subst e_y2 e_x2 e_y1 e_x1 e_n e_m e_a
  norm_num

/-- **I.13** (Heath, p. 134). The given numbers and Diophantus' answer satisfy the system of the
Book table. The divisions (84, 16), (72, 28), (64, 36). -/
theorem I_13 (a m n k x1 y1 x2 y2 x3 y3 : ℚ) (e_a : a = 100) (e_m : m = 3) (e_n : n = 2)
    (e_k : k = 4) (e_x1 : x1 = 84) (e_y1 : y1 = 16) (e_x2 : x2 = 28) (e_y2 : y2 = 72)
    (e_x3 : x3 = 36) (e_y3 : y3 = 64) :
    x1 + y1 = a ∧ x2 + y2 = a ∧ x3 + y3 = a ∧ x1 = m * x2 ∧ y2 = n * x3 ∧ y3 = k * y1 := by
  subst e_y3 e_x3 e_y2 e_x2 e_y1 e_x1 e_k e_n e_m e_a
  norm_num

/-- **I.14** (Heath, p. 134). The given numbers and Diophantus' answer satisfy the system of the
Book table. One number (12) is assumed. -/
theorem I_14 (m x y : ℚ) (e_m : m = 3) (e_x : x = 4) (e_y : y = 12) :
    x * y = m * (x + y) := by
  subst e_y e_x e_m
  norm_num

/-- **I.15** (Heath, p. 134). The given numbers and Diophantus' answer satisfy the system of the
Book table. -/
theorem I_15 (a b m n x y : ℚ) (e_a : a = 30) (e_b : b = 50) (e_m : m = 2) (e_n : n = 3)
    (e_x : x = 98) (e_y : y = 94) :
    x + a = m * (y - a) ∧ y + b = n * (x - b) := by
  subst e_y e_x e_n e_m e_b e_a
  norm_num

/-- **I.16** (Heath, p. 135). The given numbers and Diophantus' answer satisfy the system of the
Book table. -/
theorem I_16 (a b c x y z : ℚ) (e_a : a = 20) (e_b : b = 30) (e_c : c = 40) (e_x : x = 15)
    (e_y : y = 5) (e_z : z = 25) :
    x + y = a ∧ y + z = b ∧ z + x = c := by
  subst e_z e_y e_x e_c e_b e_a
  norm_num

/-- **I.17** (Heath, p. 135). The given numbers and Diophantus' answer satisfy the system of the
Book table. -/
theorem I_17 (a1 a2 a3 a4 x1 x2 x3 x4 s : ℚ) (e_a1 : a1 = 22) (e_a2 : a2 = 24) (e_a3 : a3 = 27)
    (e_a4 : a4 = 20) (e_x1 : x1 = 9) (e_x2 : x2 = 7) (e_x3 : x3 = 4) (e_x4 : x4 = 11)
    (e_s : s = x1 + x2 + x3 + x4) :
    s - x1 = a1 ∧ s - x2 = a2 ∧ s - x3 = a3 ∧ s - x4 = a4 := by
  subst e_s e_x4 e_x3 e_x2 e_x1 e_a4 e_a3 e_a2 e_a1
  norm_num

/-- **I.18** (Heath, p. 135). The given numbers and Diophantus' answer satisfy the system of the
Book table. -/
theorem I_18 (a b c x y z : ℚ) (e_a : a = 20) (e_b : b = 30) (e_c : c = 40) (e_x : x = 30)
    (e_y : y = 25) (e_z : z = 35) :
    x + y - z = a ∧ y + z - x = b ∧ z + x - y = c := by
  subst e_z e_y e_x e_c e_b e_a
  norm_num

/-- **I.19** (Heath, p. 136). The given numbers and Diophantus' answer satisfy the system of the
Book table. Given excesses 20, 30, 40, 50 of the sums of three over the fourth. -/
theorem I_19 (a1 a2 a3 a4 x1 x2 x3 x4 s : ℚ) (e_a1 : a1 = 30) (e_a2 : a2 = 40) (e_a3 : a3 = 50)
    (e_a4 : a4 = 20) (e_x1 : x1 = 20) (e_x2 : x2 = 15) (e_x3 : x3 = 10) (e_x4 : x4 = 25)
    (e_s : s = x1 + x2 + x3 + x4) :
    s - 2 * x1 = a1 ∧ s - 2 * x2 = a2 ∧ s - 2 * x3 = a3 ∧ s - 2 * x4 = a4 := by
  subst e_s e_x4 e_x3 e_x2 e_x1 e_a4 e_a3 e_a2 e_a1
  norm_num

/-- **I.20** (Heath, p. 137). The given numbers and Diophantus' answer satisfy the system of the
Book table. -/
theorem I_20 (a m n x y z s : ℚ) (e_a : a = 100) (e_m : m = 3) (e_n : n = 4) (e_x : x = 20)
    (e_y : y = 55) (e_z : z = 25) (e_s : s = x + y + z) :
    s = a ∧ x + y = m * z ∧ y + z = n * x := by
  subst e_s e_z e_y e_x e_n e_m e_a
  norm_num

/-- **I.21** (Heath, p. 137). The given numbers and Diophantus' answer satisfy the system of the
Book table. Diophantus takes the three fractions equal, 1/3. -/
theorem I_21 (m n k c x y z : ℚ) (e_m : m = 3) (e_n : n = 3) (e_k : k = 3) (e_c : c = 10)
    (e_x : x = 45) (e_y : y = 75 / 2) (e_z : z = 45 / 2) :
    x - y = z / m ∧ y - z = x / n ∧ z - y / k = c := by
  subst e_z e_y e_x e_c e_k e_n e_m
  norm_num

/-- **I.22** (Heath, p. 138). The given numbers and Diophantus' answer satisfy the system of the
Book table. The first gives 1/3 of itself to the second, the second 1/4 to the third, the third 1/5
to the first. -/
theorem I_22 (m n k x y z : ℚ) (e_m : m = 3) (e_n : n = 4) (e_k : k = 5) (e_x : x = 6) (e_y : y = 4)
    (e_z : z = 5) :
    x - x / m + z / k = y - y / n + x / m ∧ y - y / n + x / m = z - z / k + y / n := by
  subst e_z e_y e_x e_k e_n e_m
  norm_num

/-- **I.23** (Heath, p. 139). The given numbers and Diophantus' answer satisfy the system of the
Book table. Fractions 1/3, 1/4, 1/5, 1/6. Diophantus finds 150/23, 4, 120/23, 114/23, and multiplies
by 23. -/
theorem I_23 (m n k l x1 x2 x3 x4 : ℚ) (e_m : m = 3) (e_n : n = 4) (e_k : k = 5) (e_l : l = 6)
    (e_x1 : x1 = 150) (e_x2 : x2 = 92) (e_x3 : x3 = 120) (e_x4 : x4 = 114) :
    x1 - x1 / m + x4 / l = x2 - x2 / n + x1 / m ∧ x2 - x2 / n + x1 / m = x3 - x3 / k + x2 / n ∧
      x3 - x3 / k + x2 / n = x4 - x4 / l + x3 / k := by
  subst e_x4 e_x3 e_x2 e_x1 e_l e_k e_n e_m
  norm_num

/-- **I.24** (Heath, p. 139). The given numbers and Diophantus' answer satisfy the system of the
Book table. After multiplying by the common denominator. -/
theorem I_24 (m n k x y z : ℚ) (e_m : m = 3) (e_n : n = 4) (e_k : k = 5) (e_x : x = 13)
    (e_y : y = 17) (e_z : z = 19) :
    x + (y + z) / m = y + (z + x) / n ∧ y + (z + x) / n = z + (x + y) / k := by
  subst e_z e_y e_x e_k e_n e_m
  norm_num

/-- **I.25** (Heath, p. 140). The given numbers and Diophantus' answer satisfy the system of the
Book table. After multiplying by the common denominator. -/
theorem I_25 (m n k l x1 x2 x3 x4 s : ℚ) (e_m : m = 3) (e_n : n = 4) (e_k : k = 5) (e_l : l = 6)
    (e_x1 : x1 = 47) (e_x2 : x2 = 77) (e_x3 : x3 = 92) (e_x4 : x4 = 101)
    (e_s : s = x1 + x2 + x3 + x4) :
    x1 + (s - x1) / m = x2 + (s - x2) / n ∧ x2 + (s - x2) / n = x3 + (s - x3) / k ∧
      x3 + (s - x3) / k = x4 + (s - x4) / l := by
  subst e_s e_x4 e_x3 e_x2 e_x1 e_l e_k e_n e_m
  norm_num

/-- **I.26** (Heath, p. 140). The given numbers and Diophantus' answer satisfy the system of the
Book table. -/
theorem I_26 (a b x : ℚ) (e_a : a = 200) (e_b : b = 5) (e_x : x = 8) :
    a * x = (b * x) ^ 2 := by
  subst e_x e_b e_a
  norm_num

/-- **I.27** (Heath, p. 140). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem I_27 (a b x y : ℚ) (e_a : a = 20) (e_b : b = 96) (e_x : x = 12) (e_y : y = 8) :
    ∃ d : ℚ, x + y = a ∧ x * y = b ∧ d ^ 2 = a ^ 2 / 4 - b ∧ x = a / 2 + d ∧ y = a / 2 - d := by
  subst e_y e_x e_b e_a
  refine ⟨2, ?_⟩
  norm_num

/-- **I.28** (Heath, p. 141). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem I_28 (a b x y : ℚ) (e_a : a = 20) (e_b : b = 208) (e_x : x = 12) (e_y : y = 8) :
    ∃ d : ℚ, x + y = a ∧ x ^ 2 + y ^ 2 = b ∧ d ^ 2 = (2 * b - a ^ 2) / 4 ∧ x = a / 2 + d ∧
      y = a / 2 - d := by
  subst e_y e_x e_b e_a
  refine ⟨2, ?_⟩
  norm_num

/-- **I.29** (Heath, p. 141). The given numbers and Diophantus' answer satisfy the system of the
Book table. -/
theorem I_29 (a b x y : ℚ) (e_a : a = 20) (e_b : b = 80) (e_x : x = 12) (e_y : y = 8) :
    x + y = a ∧ x ^ 2 - y ^ 2 = b := by
  subst e_y e_x e_b e_a
  norm_num

/-- **I.30** (Heath, p. 141). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem I_30 (a b x y : ℚ) (e_a : a = 4) (e_b : b = 96) (e_x : x = 12) (e_y : y = 8) :
    ∃ d : ℚ, x - y = a ∧ x * y = b ∧ d ^ 2 = b + a ^ 2 / 4 ∧ x = d + a / 2 ∧ y = d - a / 2 := by
  subst e_y e_x e_b e_a
  refine ⟨10, ?_⟩
  norm_num

/-- **I.31** (Heath, p. 141). The given numbers and Diophantus' answer satisfy the system of the
Book table. -/
theorem I_31 (m n x y : ℚ) (e_m : m = 3) (e_n : n = 5) (e_x : x = 6) (e_y : y = 2) :
    x = m * y ∧ x ^ 2 + y ^ 2 = n * (x + y) := by
  subst e_y e_x e_n e_m
  norm_num

/-- **I.32** (Heath, p. 141). The given numbers and Diophantus' answer satisfy the system of the
Book table. -/
theorem I_32 (m n x y : ℚ) (e_m : m = 3) (e_n : n = 10) (e_x : x = 6) (e_y : y = 2) :
    x = m * y ∧ x ^ 2 + y ^ 2 = n * (x - y) := by
  subst e_y e_x e_n e_m
  norm_num

/-- **I.33** (Heath, p. 142). The given numbers and Diophantus' answer satisfy the system of the
Book table. -/
theorem I_33 (m n x y : ℚ) (e_m : m = 3) (e_n : n = 6) (e_x : x = 9) (e_y : y = 3) :
    x = m * y ∧ x ^ 2 - y ^ 2 = n * (x + y) := by
  subst e_y e_x e_n e_m
  norm_num

/-- **I.34** (Heath, p. 142). The given numbers and Diophantus' answer satisfy the system of the
Book table. -/
theorem I_34 (m n x y : ℚ) (e_m : m = 3) (e_n : n = 12) (e_x : x = 9) (e_y : y = 3) :
    x = m * y ∧ x ^ 2 - y ^ 2 = n * (x - y) := by
  subst e_y e_x e_n e_m
  norm_num

/-- **I.35** (Heath, p. 142). The given numbers and Diophantus' answer satisfy the system of the
Book table. -/
theorem I_35 (m n x y : ℚ) (e_m : m = 3) (e_n : n = 6) (e_x : x = 54) (e_y : y = 18) :
    x = m * y ∧ y ^ 2 = n * x := by
  subst e_y e_x e_n e_m
  norm_num

/-- **I.36** (Heath, p. 142). The given numbers and Diophantus' answer satisfy the system of the
Book table. -/
theorem I_36 (m n x y : ℚ) (e_m : m = 3) (e_n : n = 6) (e_x : x = 18) (e_y : y = 6) :
    x = m * y ∧ y ^ 2 = n * y := by
  subst e_y e_x e_n e_m
  norm_num

/-- **I.37** (Heath, p. 142). The given numbers and Diophantus' answer satisfy the system of the
Book table. -/
theorem I_37 (m n x y : ℚ) (e_m : m = 3) (e_n : n = 2) (e_x : x = 24) (e_y : y = 8) :
    x = m * y ∧ y ^ 2 = n * (x + y) := by
  subst e_y e_x e_n e_m
  norm_num

/-- **I.38** (Heath, p. 142). The given numbers and Diophantus' answer satisfy the system of the
Book table. -/
theorem I_38 (m n x y : ℚ) (e_m : m = 3) (e_n : n = 6) (e_x : x = 36) (e_y : y = 12) :
    x = m * y ∧ y ^ 2 = n * (x - y) := by
  subst e_y e_x e_n e_m
  norm_num

/-- **I.39** (Heath, p. 143; 8x the middle term). The given numbers and Diophantus' answer satisfy
the system of the Book table. -/
theorem I_39 (a b x : ℚ) (e_a : a = 3) (e_b : b = 5) (e_x : x = 15 / 4) :
    2 * (a + b) * x = a * (b + x) + b * (a + x) := by
  subst e_x e_b e_a
  norm_num

/-- **I.39** (Heath, p. 143; 3x + 15 the middle term). The given numbers and Diophantus' answer
satisfy the system of the Book table. -/
theorem I_39_2 (a b x : ℚ) (e_a : a = 3) (e_b : b = 5) (e_x : x = 15 / 7) :
    2 * a * (b + x) = (a + b) * x + b * (a + x) := by
  subst e_x e_b e_a
  norm_num

/-- **I.39** (Heath, p. 143; 5x + 15 the middle term). The given numbers and Diophantus' answer
satisfy the system of the Book table. -/
theorem I_39_3 (a b x : ℚ) (e_a : a = 3) (e_b : b = 5) (e_x : x = 15) :
    2 * b * (a + x) = a * (b + x) + (a + b) * x := by
  subst e_x e_b e_a
  norm_num

/-- **II.6** (Heath, p. 144). The given numbers and Diophantus' answer satisfy the system of the
Book table. -/
theorem II_6 (a b x y : ℚ) (e_a : a = 2) (e_b : b = 20) (e_x : x = 13 / 2) (e_y : y = 9 / 2) :
    x - y = a ∧ x ^ 2 - y ^ 2 = a + b := by
  subst e_y e_x e_b e_a
  norm_num

/-- **II.7** (Heath, p. 144). The given numbers and Diophantus' answer satisfy the system of the
Book table. The difference 2 is assumed. -/
theorem II_7 (m b x y : ℚ) (e_m : m = 3) (e_b : b = 10) (e_x : x = 5) (e_y : y = 3) :
    x ^ 2 - y ^ 2 = m * (x - y) + b := by
  subst e_y e_x e_b e_m
  norm_num

/-- **II.8** (Heath, p. 145). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. The given square is 16; Diophantus states the two squares. -/
theorem II_8 (a X Y : ℚ) (e_a : a = 4) (e_X : X = 256 / 25) (e_Y : Y = 144 / 25) :
    ∃ x y : ℚ, x ^ 2 = X ∧ y ^ 2 = Y ∧ x ^ 2 + y ^ 2 = a ^ 2 := by
  subst e_Y e_X e_a
  refine ⟨16 / 5, 12 / 5, ?_⟩
  norm_num

/-- **II.9** (Heath, p. 146). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. The given number is 13 = 4 + 9. -/
theorem II_9 (a b X Y : ℚ) (e_a : a = 2) (e_b : b = 3) (e_X : X = 324 / 25) (e_Y : Y = 1 / 25) :
    ∃ x y : ℚ, x ^ 2 = X ∧ y ^ 2 = Y ∧ x ^ 2 + y ^ 2 = a ^ 2 + b ^ 2 := by
  subst e_Y e_X e_b e_a
  refine ⟨18 / 5, 1 / 5, ?_⟩
  norm_num

/-- **II.10** (Heath, p. 146). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. The squares 132 1/4, 72 1/4. -/
theorem II_10 (a X Y : ℚ) (e_a : a = 60) (e_X : X = 529 / 4) (e_Y : Y = 289 / 4) :
    ∃ x y : ℚ, x ^ 2 = X ∧ y ^ 2 = Y ∧ x ^ 2 - y ^ 2 = a := by
  subst e_Y e_X e_a
  refine ⟨23 / 2, 17 / 2, ?_⟩
  norm_num

/-- **II.11** (Heath, p. 147). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. Both methods (the double-equation, and avoiding it) give 97/64.
-/
theorem II_11 (a b x : ℚ) (e_a : a = 2) (e_b : b = 3) (e_x : x = 97 / 64) :
    ∃ u v : ℚ, x + a = u ^ 2 ∧ x + b = v ^ 2 := by
  subst e_x e_b e_a
  refine ⟨15 / 8, 17 / 8, ?_⟩
  norm_num

/-- **II.12** (Heath, p. 147). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem II_12 (a b x : ℚ) (e_a : a = 9) (e_b : b = 21) (e_x : x = 35 / 4) :
    ∃ u v : ℚ, a - x = u ^ 2 ∧ b - x = v ^ 2 := by
  subst e_x e_b e_a
  refine ⟨1 / 2, 7 / 2, ?_⟩
  norm_num

/-- **II.13** (Heath, p. 148). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem II_13 (a b x : ℚ) (e_a : a = 6) (e_b : b = 7) (e_x : x = 121 / 16) :
    ∃ u v : ℚ, x - a = u ^ 2 ∧ x - b = v ^ 2 := by
  subst e_x e_b e_a
  refine ⟨5 / 4, 3 / 4, ?_⟩
  norm_num

/-- **II.14** (Heath, p. 149). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. The parts 68/10, 132/10 and the square 49/100. -/
theorem II_14 (a x y Z : ℚ) (e_a : a = 20) (e_x : x = 68 / 10) (e_y : y = 132 / 10)
    (e_Z : Z = 49 / 100) :
    ∃ z u v : ℚ, z ^ 2 = Z ∧ x + y = a ∧ z ^ 2 + x = u ^ 2 ∧ z ^ 2 + y = v ^ 2 := by
  subst e_Z e_y e_x e_a
  refine ⟨7 / 10, 27 / 10, 37 / 10, ?_⟩
  norm_num

/-- **II.15** (Heath, p. 150). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem II_15 (a x y Z : ℚ) (e_a : a = 20) (e_x : x = 76 / 6) (e_y : y = 44 / 6)
    (e_Z : Z = 625 / 36) :
    ∃ z u v : ℚ, z ^ 2 = Z ∧ x + y = a ∧ z ^ 2 - x = u ^ 2 ∧ z ^ 2 - y = v ^ 2 := by
  subst e_Z e_y e_x e_a
  refine ⟨25 / 6, 13 / 6, 19 / 6, ?_⟩
  norm_num

/-- **II.16** (Heath, p. 150). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. The given square is 9. -/
theorem II_16 (a m x y : ℚ) (e_a : a = 3) (e_m : m = 3) (e_x : x = 3240) (e_y : y = 1080) :
    ∃ u v : ℚ, x = m * y ∧ x + a ^ 2 = u ^ 2 ∧ y + a ^ 2 = v ^ 2 := by
  subst e_y e_x e_m e_a
  refine ⟨57, 33, ?_⟩
  norm_num

/-- **II.17** (Heath, p. 150). The given numbers and Diophantus' answer satisfy the system of the
Book table. The first gives 1/5 of itself + 6 to the second, the second 1/6 of itself + 7 to the
third, the third 1/7 of itself + 8 to the first; gx, gy, gz are the amounts given. -/
theorem II_17 (x y z gx gy gz : ℚ) (e_x : x = 90 / 7) (e_y : y = 108 / 7) (e_z : z = 105 / 7)
    (e_gx : gx = x / 5 + 6) (e_gy : gy = y / 6 + 7) (e_gz : gz = z / 7 + 8) :
    x - gx + gz = y - gy + gx ∧ y - gy + gx = z - gz + gy := by
  subst e_gz e_gy e_gx e_z e_y e_x
  norm_num

/-- **II.18** (Heath, p. 151). The numbers in the text do not solve the system of the Book table: of
its relations, those negated here fail. The text has no solution of II.18: the numbers that follow
solve II.17 again (the first two assumed 5x and 12), so they satisfy the two equations of II.17 but
do not add up to 80. -/
theorem II_18 (a x y z gx gy gz s : ℚ) (e_a : a = 80) (e_x : x = 170 / 19) (e_y : y = 228 / 19)
    (e_z : z = 217 / 19) (e_gx : gx = x / 5 + 6) (e_gy : gy = y / 6 + 7) (e_gz : gz = z / 7 + 8)
    (e_s : s = x + y + z) :
    x - gx + gz = y - gy + gx ∧ y - gy + gx = z - gz + gy ∧ s ≠ a := by
  subst e_s e_gz e_gy e_gx e_z e_y e_x e_a
  norm_num

/-- **II.19** (Heath, p. 151). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. The squares 30 1/4, 12 1/4, 6 1/4. -/
theorem II_19 (m X Y Z : ℚ) (e_m : m = 3) (e_X : X = 121 / 4) (e_Y : Y = 49 / 4)
    (e_Z : Z = 25 / 4) :
    ∃ x y z : ℚ, x ^ 2 = X ∧ y ^ 2 = Y ∧ z ^ 2 = Z ∧ x ^ 2 - y ^ 2 = m * (y ^ 2 - z ^ 2) := by
  subst e_Z e_Y e_X e_m
  refine ⟨11 / 2, 7 / 2, 5 / 2, ?_⟩
  norm_num

/-- **II.20** (Heath, p. 152). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem II_20 (x y : ℚ) (e_x : x = 3 / 13) (e_y : y = 19 / 13) :
    ∃ u v : ℚ, x ^ 2 + y = u ^ 2 ∧ y ^ 2 + x = v ^ 2 := by
  subst e_y e_x
  refine ⟨16 / 13, 20 / 13, ?_⟩
  norm_num

/-- **II.21** (Heath, p. 152). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem II_21 (x y : ℚ) (e_x : x = 8 / 5) (e_y : y = 11 / 5) :
    ∃ u v : ℚ, x ^ 2 - y = u ^ 2 ∧ y ^ 2 - x = v ^ 2 := by
  subst e_y e_x
  refine ⟨3 / 5, 9 / 5, ?_⟩
  norm_num

/-- **II.22** (Heath, p. 152). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. Diophantus has 2/8, 10/8. -/
theorem II_22 (x y : ℚ) (e_x : x = 1 / 4) (e_y : y = 5 / 4) :
    ∃ u v : ℚ, x ^ 2 + x + y = u ^ 2 ∧ y ^ 2 + x + y = v ^ 2 := by
  subst e_y e_x
  refine ⟨5 / 4, 7 / 4, ?_⟩
  norm_num

/-- **II.23** (Heath, p. 152). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem II_23 (x y : ℚ) (e_x : x = 5 / 2) (e_y : y = 7 / 2) :
    ∃ u v : ℚ, x ^ 2 - x - y = u ^ 2 ∧ y ^ 2 - x - y = v ^ 2 := by
  subst e_y e_x
  refine ⟨1 / 2, 5 / 2, ?_⟩
  norm_num

/-- **II.24** (Heath, p. 153). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem II_24 (x y : ℚ) (e_x : x = 3 / 121) (e_y : y = 8 / 121) :
    ∃ u v : ℚ, (x + y) ^ 2 + x = u ^ 2 ∧ (x + y) ^ 2 + y = v ^ 2 := by
  subst e_y e_x
  refine ⟨2 / 11, 3 / 11, ?_⟩
  norm_num

/-- **II.25** (Heath, p. 153). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem II_25 (x y : ℚ) (e_x : x = 192 / 361) (e_y : y = 112 / 361) :
    ∃ u v : ℚ, (x + y) ^ 2 - x = u ^ 2 ∧ (x + y) ^ 2 - y = v ^ 2 := by
  subst e_y e_x
  refine ⟨8 / 19, 12 / 19, ?_⟩
  norm_num

/-- **II.26** (Heath, p. 153). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem II_26 (a x y : ℚ) (e_a : a = 6) (e_x : x = 37 / 27) (e_y : y = 121 / 27) :
    ∃ u v : ℚ, x * y + x = u ^ 2 ∧ x * y + y = v ^ 2 ∧ u + v = a := by
  subst e_y e_x e_a
  refine ⟨74 / 27, 88 / 27, ?_⟩
  norm_num

/-- **II.27** (Heath, p. 153). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. Diophantus' numbers are 4x + 1 = 121/17 and x = 26/17. -/
theorem II_27 (a x y : ℚ) (e_a : a = 5) (e_x : x = 121 / 17) (e_y : y = 26 / 17) :
    ∃ u v : ℚ, x * y - x = u ^ 2 ∧ x * y - y = v ^ 2 ∧ u + v = a := by
  subst e_y e_x e_a
  refine ⟨33 / 17, 52 / 17, ?_⟩
  norm_num

/-- **II.28** (Heath, p. 154). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. The two square numbers x^2, y^2. -/
theorem II_28 (X Y : ℚ) (e_X : X = 9 / 16) (e_Y : Y = 49 / 576) :
    ∃ x y u v w r : ℚ, x ^ 2 = X ∧ y ^ 2 = Y ∧ x ^ 2 * y ^ 2 + x ^ 2 = u ^ 2 ∧
      x ^ 2 * y ^ 2 + y ^ 2 = v ^ 2 ∧ y ^ 2 + 1 = w ^ 2 ∧ x ^ 2 + 1 = r ^ 2 := by
  subst e_Y e_X
  refine ⟨3 / 4, 7 / 24, 25 / 32, 35 / 96, 25 / 24, 5 / 4, ?_⟩
  norm_num

/-- **II.29** (Heath, p. 154). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem II_29 (X Y : ℚ) (e_X : X = 289 / 64) (e_Y : Y = 100 / 64) :
    ∃ x y u v w r : ℚ, x ^ 2 = X ∧ y ^ 2 = Y ∧ x ^ 2 * y ^ 2 - x ^ 2 = u ^ 2 ∧
      x ^ 2 * y ^ 2 - y ^ 2 = v ^ 2 ∧ y ^ 2 - 1 = w ^ 2 ∧ x ^ 2 - 1 = r ^ 2 := by
  subst e_Y e_X
  refine ⟨17 / 8, 5 / 4, 51 / 32, 75 / 32, 3 / 4, 15 / 8, ?_⟩
  norm_num

/-- **II.30** (Heath, p. 154). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem II_30 (x y : ℚ) (e_x : x = 7 / 6) (e_y : y = 91 / 6) :
    ∃ u v : ℚ, x * y + x + y = u ^ 2 ∧ x * y - x - y = v ^ 2 := by
  subst e_y e_x
  refine ⟨35 / 6, 7 / 6, ?_⟩
  norm_num

/-- **II.31** (Heath, p. 155). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem II_31 (x y : ℚ) (e_x : x = 6 / 4) (e_y : y = 30 / 4) :
    ∃ w u v : ℚ, x + y = w ^ 2 ∧ x * y + x + y = u ^ 2 ∧ x * y - x - y = v ^ 2 := by
  subst e_y e_x
  refine ⟨3, 9 / 2, 3 / 2, ?_⟩
  norm_num

/-- **II.32** (Heath, p. 155). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem II_32 (x y z : ℚ) (e_x : x = 7 / 57) (e_y : y = 71 / 57) (e_z : z = 199 / 57) :
    ∃ u v w : ℚ, x ^ 2 + y = u ^ 2 ∧ y ^ 2 + z = v ^ 2 ∧ z ^ 2 + x = w ^ 2 := by
  subst e_z e_y e_x
  refine ⟨64 / 57, 128 / 57, 200 / 57, ?_⟩
  norm_num

/-- **II.33** (Heath, p. 155). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem II_33 (x y z : ℚ) (e_x : x = 16 / 9) (e_y : y = 23 / 9) (e_z : z = 37 / 9) :
    ∃ u v w : ℚ, x ^ 2 - y = u ^ 2 ∧ y ^ 2 - z = v ^ 2 ∧ z ^ 2 - x = w ^ 2 := by
  subst e_z e_y e_x
  refine ⟨7 / 9, 14 / 9, 35 / 9, ?_⟩
  norm_num

/-- **II.34** (Heath, p. 155). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. Diophantus says x = 2/3 and 22/6, 8/6, 2/6. -/
theorem II_34 (x y z s : ℚ) (e_x : x = 11 / 3) (e_y : y = 4 / 3) (e_z : z = 1 / 3)
    (e_s : s = x + y + z) :
    ∃ u v w : ℚ, x ^ 2 + s = u ^ 2 ∧ y ^ 2 + s = v ^ 2 ∧ z ^ 2 + s = w ^ 2 := by
  subst e_s e_z e_y e_x
  refine ⟨13 / 3, 8 / 3, 7 / 3, ?_⟩
  norm_num

/-- **II.35** (Heath, p. 156). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. The numbers (45 1/2)/6, 28/6, (24 1/2)/6. -/
theorem II_35 (x y z s : ℚ) (e_x : x = 91 / 12) (e_y : y = 28 / 6) (e_z : z = 49 / 12)
    (e_s : s = x + y + z) :
    ∃ u v w : ℚ, x ^ 2 - s = u ^ 2 ∧ y ^ 2 - s = v ^ 2 ∧ z ^ 2 - s = w ^ 2 := by
  subst e_s e_z e_y e_x
  refine ⟨77 / 12, 7 / 3, 7 / 12, ?_⟩
  norm_num

/-- **III.1** (Heath, p. 156). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. Diophantus writes 85/125, 170/125, 34/125. -/
theorem III_1 (x y z s : ℚ) (e_x : x = 17 / 25) (e_y : y = 34 / 25) (e_z : z = 34 / 125)
    (e_s : s = x + y + z) :
    ∃ u v w : ℚ, s - x ^ 2 = u ^ 2 ∧ s - y ^ 2 = v ^ 2 ∧ s - z ^ 2 = w ^ 2 := by
  subst e_s e_z e_y e_x
  refine ⟨34 / 25, 17 / 25, 187 / 125, ?_⟩
  norm_num

/-- **III.2** (Heath, p. 156). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem III_2 (x y z s : ℚ) (e_x : x = 3 / 676) (e_y : y = 8 / 676) (e_z : z = 15 / 676)
    (e_s : s = x + y + z) :
    ∃ u v w : ℚ, s ^ 2 + x = u ^ 2 ∧ s ^ 2 + y = v ^ 2 ∧ s ^ 2 + z = w ^ 2 := by
  subst e_s e_z e_y e_x
  refine ⟨1 / 13, 3 / 26, 2 / 13, ?_⟩
  norm_num

/-- **III.3** (Heath, p. 156). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem III_3 (x y z s : ℚ) (e_x : x = 28 / 289) (e_y : y = 48 / 289) (e_z : z = 60 / 289)
    (e_s : s = x + y + z) :
    ∃ u v w : ℚ, s ^ 2 - x = u ^ 2 ∧ s ^ 2 - y = v ^ 2 ∧ s ^ 2 - z = w ^ 2 := by
  subst e_s e_z e_y e_x
  refine ⟨6 / 17, 4 / 17, 2 / 17, ?_⟩
  norm_num

/-- **III.4** (Heath, p. 157). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem III_4 (x y z s : ℚ) (e_x : x = 2 / 289) (e_y : y = 5 / 289) (e_z : z = 10 / 289)
    (e_s : s = x + y + z) :
    ∃ u v w : ℚ, x - s ^ 2 = u ^ 2 ∧ y - s ^ 2 = v ^ 2 ∧ z - s ^ 2 = w ^ 2 := by
  subst e_s e_z e_y e_x
  refine ⟨1 / 17, 2 / 17, 3 / 17, ?_⟩
  norm_num

/-- **III.5** (Heath, p. 157). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. The numbers 8 1/2, 32 1/2, 40. -/
theorem III_5 (x y z s : ℚ) (e_x : x = 17 / 2) (e_y : y = 65 / 2) (e_z : z = 40)
    (e_s : s = x + y + z) :
    ∃ d u v w : ℚ, s = d ^ 2 ∧ s - 2 * x = u ^ 2 ∧ s - 2 * y = v ^ 2 ∧ s - 2 * z = w ^ 2 := by
  subst e_s e_z e_y e_x
  refine ⟨9, 8, 4, 1, ?_⟩
  norm_num

/-- **III.5** (Heath, p. 157; otherwise). The given numbers and Diophantus' answer satisfy the
system of the Book table. The roots are rational. The alternative solution: 20, 6 1/2, 22 1/2. -/
theorem III_5_2 (x y z s : ℚ) (e_x : x = 20) (e_y : y = 13 / 2) (e_z : z = 45 / 2)
    (e_s : s = x + y + z) :
    ∃ d u v w : ℚ, s = d ^ 2 ∧ s - 2 * x = u ^ 2 ∧ s - 2 * y = v ^ 2 ∧ s - 2 * z = w ^ 2 := by
  subst e_s e_z e_y e_x
  refine ⟨7, 3, 6, 2, ?_⟩
  norm_num

/-- **III.6** (Heath, p. 158). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem III_6 (x y z s : ℚ) (e_x : x = 80) (e_y : y = 320) (e_z : z = 41) (e_s : s = x + y + z) :
    ∃ a b c d : ℚ, x + y = a ^ 2 ∧ y + z = b ^ 2 ∧ z + x = c ^ 2 ∧ s = d ^ 2 := by
  subst e_s e_z e_y e_x
  refine ⟨20, 19, 11, 21, ?_⟩
  norm_num

/-- **III.6** (Heath, p. 158; alternative). The given numbers and Diophantus' answer satisfy the
system of the Book table. The roots are rational. The interpolated alternative solution, 140/6 =
840/36, 385/36, 456/36. -/
theorem III_6_2 (x y z s : ℚ) (e_x : x = 840 / 36) (e_y : y = 385 / 36) (e_z : z = 456 / 36)
    (e_s : s = x + y + z) :
    ∃ a b c d : ℚ, x + y = a ^ 2 ∧ y + z = b ^ 2 ∧ z + x = c ^ 2 ∧ s = d ^ 2 := by
  subst e_s e_z e_y e_x
  refine ⟨35 / 6, 29 / 6, 6, 41 / 6, ?_⟩
  norm_num

/-- **III.7** (Heath, p. 158). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. The numbers 120 1/2, 840 1/2, 1560 1/2; the sums of pairs are
961, 1681, 2401. -/
theorem III_7 (x y z : ℚ) (e_x : x = 241 / 2) (e_y : y = 1681 / 2) (e_z : z = 3121 / 2) :
    ∃ a b c : ℚ, x + z = 2 * y ∧ x + y = a ^ 2 ∧ y + z = b ^ 2 ∧ z + x = c ^ 2 := by
  subst e_z e_y e_x
  refine ⟨31, 49, 41, ?_⟩
  norm_num

/-- **III.8** (Heath, p. 158). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem III_8 (a x y z s : ℚ) (e_a : a = 3) (e_x : x = 33) (e_y : y = 189) (e_z : z = 64)
    (e_s : s = x + y + z) :
    ∃ u1 u2 u3 u4 : ℚ, x + y + a = u1 ^ 2 ∧ y + z + a = u2 ^ 2 ∧ z + x + a = u3 ^ 2 ∧
      s + a = u4 ^ 2 := by
  subst e_s e_z e_y e_x e_a
  refine ⟨15, 16, 10, 17, ?_⟩
  norm_num

/-- **III.9** (Heath, p. 159). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem III_9 (a x y z s : ℚ) (e_a : a = 3) (e_x : x = 23) (e_y : y = 80) (e_z : z = 44)
    (e_s : s = x + y + z) :
    ∃ u1 u2 u3 u4 : ℚ, x + y - a = u1 ^ 2 ∧ y + z - a = u2 ^ 2 ∧ z + x - a = u3 ^ 2 ∧
      s - a = u4 ^ 2 := by
  subst e_s e_z e_y e_x e_a
  refine ⟨10, 11, 8, 12, ?_⟩
  norm_num

/-- **III.10** (Heath, p. 160). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem III_10 (a x y z : ℚ) (e_a : a = 12) (e_x : x = 2) (e_y : y = 2) (e_z : z = 1 / 8) :
    ∃ u v w : ℚ, x * y + a = u ^ 2 ∧ y * z + a = v ^ 2 ∧ z * x + a = w ^ 2 := by
  subst e_z e_y e_x e_a
  refine ⟨4, 7 / 2, 7 / 2, ?_⟩
  norm_num

/-- **III.11** (Heath, p. 160). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. The numbers (1240 1/4)/77, 77/41, (502 1/4)/77. -/
theorem III_11 (a x y z : ℚ) (e_a : a = 10) (e_x : x = 4961 / 308) (e_y : y = 77 / 41)
    (e_z : z = 2009 / 308) :
    ∃ u v w : ℚ, x * y - a = u ^ 2 ∧ y * z - a = v ^ 2 ∧ z * x - a = w ^ 2 := by
  subst e_z e_y e_x e_a
  refine ⟨9 / 2, 3 / 2, 39 / 4, ?_⟩
  norm_num

/-- **III.12** (Heath, p. 161). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem III_12 (x y z : ℚ) (e_x : x = 1) (e_y : y = 7) (e_z : z = 9) :
    ∃ u v w : ℚ, x * y + z = u ^ 2 ∧ y * z + x = v ^ 2 ∧ z * x + y = w ^ 2 := by
  subst e_z e_y e_x
  refine ⟨4, 8, 4, ?_⟩
  norm_num

/-- **III.13** (Heath, p. 161). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem III_13 (x y z : ℚ) (e_x : x = 25 / 20) (e_y : y = 105 / 20) (e_z : z = 100 / 20) :
    ∃ u v w : ℚ, x * y - z = u ^ 2 ∧ y * z - x = v ^ 2 ∧ z * x - y = w ^ 2 := by
  subst e_z e_y e_x
  refine ⟨5 / 4, 5, 1, ?_⟩
  norm_num

/-- **III.14** (Heath, p. 162). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. Omitting the common denominator 73 (the system is homogeneous).
-/
theorem III_14 (x y z : ℚ) (e_x : x = 9) (e_y : y = 328) (e_z : z = 73) :
    ∃ u v w : ℚ, x * y + z ^ 2 = u ^ 2 ∧ y * z + x ^ 2 = v ^ 2 ∧ z * x + y ^ 2 = w ^ 2 := by
  subst e_z e_y e_x
  refine ⟨91, 155, 329, ?_⟩
  norm_num

/-- **III.15** (Heath, p. 162). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem III_15 (x y z : ℚ) (e_x : x = 4) (e_y : y = 9) (e_z : z = 28) :
    ∃ u v w : ℚ, (x + 1) * (y + 1) - 1 = u ^ 2 ∧ (y + 1) * (z + 1) - 1 = v ^ 2 ∧
      (z + 1) * (x + 1) - 1 = w ^ 2 := by
  subst e_z e_y e_x
  refine ⟨7, 17, 12, ?_⟩
  norm_num

/-- **III.15** (Heath, p. 164; otherwise). The given numbers and Diophantus' answer satisfy the
system of the Book table. The roots are rational. -/
theorem III_15_2 (x y z : ℚ) (e_x : x = 3 / 10) (e_y : y = 42 / 10) (e_z : z = 7 / 10) :
    ∃ u v w : ℚ, (x + 1) * (y + 1) - 1 = u ^ 2 ∧ (y + 1) * (z + 1) - 1 = v ^ 2 ∧
      (z + 1) * (x + 1) - 1 = w ^ 2 := by
  subst e_z e_y e_x
  refine ⟨12 / 5, 14 / 5, 11 / 10, ?_⟩
  norm_num

/-- **III.16** (Heath, p. 165). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem III_16 (x y z : ℚ) (e_x : x = 13 / 8) (e_y : y = 28 / 8) (e_z : z = 24 / 8) :
    ∃ u v w : ℚ, (x - 1) * (y - 1) - 1 = u ^ 2 ∧ (y - 1) * (z - 1) - 1 = v ^ 2 ∧
      (z - 1) * (x - 1) - 1 = w ^ 2 := by
  subst e_z e_y e_x
  refine ⟨3 / 4, 2, 1 / 2, ?_⟩
  norm_num

/-- **III.17** (Heath, p. 165). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem III_17 (x y : ℚ) (e_x : x = 65 / 224) (e_y : y = 36 / 224) :
    ∃ u v w : ℚ, x * y + x + y = u ^ 2 ∧ x * y + x = v ^ 2 ∧ x * y + y = w ^ 2 := by
  subst e_y e_x
  refine ⟨79 / 112, 65 / 112, 51 / 112, ?_⟩
  norm_num

/-- **III.18** (Heath, p. 166). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. The numbers 2 1/4, 5. -/
theorem III_18 (x y : ℚ) (e_x : x = 9 / 4) (e_y : y = 5) :
    ∃ u v w : ℚ, x * y - x - y = u ^ 2 ∧ x * y - x = v ^ 2 ∧ x * y - y = w ^ 2 := by
  subst e_y e_x
  refine ⟨2, 3, 5 / 2, ?_⟩
  norm_num

/-- **III.19** (Heath, p. 167). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem III_19 (x1 x2 x3 x4 s : ℚ) (e_x1 : x1 = 17136600 / 163021824)
    (e_x2 : x2 = 12675000 / 163021824) (e_x3 : x3 = 15615600 / 163021824)
    (e_x4 : x4 = 8517600 / 163021824) (e_s : s = x1 + x2 + x3 + x4) :
    ∃ u1 v1 u2 v2 u3 v3 u4 v4 : ℚ, s ^ 2 + x1 = u1 ^ 2 ∧ s ^ 2 - x1 = v1 ^ 2 ∧ s ^ 2 + x2 = u2 ^ 2 ∧
      s ^ 2 - x2 = v2 ^ 2 ∧ s ^ 2 + x3 = u3 ^ 2 ∧ s ^ 2 - x3 = v3 ^ 2 ∧ s ^ 2 + x4 = u4 ^ 2 ∧
      s ^ 2 - x4 = v4 ^ 2 := by
  subst e_s e_x4 e_x3 e_x2 e_x1
  refine ⟨845 / 1824, 845 / 12768, 5525 / 12768, 325 / 1824, 5785 / 12768, 1495 / 12768,
    5135 / 12768, 3055 / 12768, ?_⟩
  norm_num

/-- **III.20** (Heath, p. 167). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. Repeats II.15: the parts (4, 6) and the square 6 1/4. -/
theorem III_20 (a x y Z : ℚ) (e_a : a = 10) (e_x : x = 4) (e_y : y = 6) (e_Z : Z = 25 / 4) :
    ∃ z u v : ℚ, z ^ 2 = Z ∧ x + y = a ∧ z ^ 2 - x = u ^ 2 ∧ z ^ 2 - y = v ^ 2 := by
  subst e_Z e_y e_x e_a
  refine ⟨5 / 2, 3 / 2, 1 / 2, ?_⟩
  norm_num

/-- **III.21** (Heath, p. 168). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. Repeats II.14: the parts (6, 14) and the square 6 1/4. -/
theorem III_21 (a x y Z : ℚ) (e_a : a = 20) (e_x : x = 6) (e_y : y = 14) (e_Z : Z = 25 / 4) :
    ∃ z u v : ℚ, z ^ 2 = Z ∧ x + y = a ∧ z ^ 2 + x = u ^ 2 ∧ z ^ 2 + y = v ^ 2 := by
  subst e_Z e_y e_x e_a
  refine ⟨5 / 2, 7 / 2, 9 / 2, ?_⟩
  norm_num

/-- **IV.1** (Heath, p. 168). The given numbers and Diophantus' answer satisfy the system of the
Book table. The cubes 343, 27 with sides 7, 3. -/
theorem IV_1 (a b x y : ℚ) (e_a : a = 370) (e_b : b = 10) (e_x : x = 7) (e_y : y = 3) :
    x ^ 3 + y ^ 3 = a ∧ x + y = b := by
  subst e_y e_x e_b e_a
  norm_num

/-- **IV.2** (Heath, p. 168). The given numbers and Diophantus' answer satisfy the system of the
Book table. -/
theorem IV_2 (a b x y : ℚ) (e_a : a = 6) (e_b : b = 504) (e_x : x = 8) (e_y : y = 2) :
    x - y = a ∧ x ^ 3 - y ^ 3 = b := by
  subst e_y e_x e_b e_a
  norm_num

/-- **IV.3** (Heath, p. 168). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. The number 32, the square 1/16 with side 1/4. -/
theorem IV_3 (m u : ℚ) (e_m : m = 32) (e_u : u = 1 / 4) :
    ∃ c : ℚ, m * u = c ^ 3 ∧ m * u ^ 2 = c := by
  subst e_u e_m
  refine ⟨2, ?_⟩
  norm_num

/-- **IV.4** (Heath, p. 169). The given numbers and Diophantus' answer satisfy the system of the
Book table. The square 1/9 with side 1/3, and the number 1/3. -/
theorem IV_4 (u m : ℚ) (e_u : u = 1 / 3) (e_m : m = 1 / 3) :
    u ^ 2 + m = (u + m) ^ 2 := by
  subst e_m e_u
  norm_num

/-- **IV.5** (Heath, p. 169). The given numbers and Diophantus' answer satisfy the system of the
Book table. The square 9/25 with side 3/5, and the number 21/25. -/
theorem IV_5 (u m : ℚ) (e_u : u = 3 / 5) (e_m : m = 21 / 25) :
    u + m = (u ^ 2 + m) ^ 2 := by
  subst e_m e_u
  norm_num

/-- **IV.6** (Heath, p. 169). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. The cube 4096/343, the square 2304/49, the added square 4096/49.
-/
theorem IV_6 (X3 Y M : ℚ) (e_X3 : X3 = 4096 / 343) (e_Y : Y = 2304 / 49) (e_M : M = 4096 / 49) :
    ∃ x y m c d : ℚ, x ^ 3 = X3 ∧ y ^ 2 = Y ∧ m ^ 2 = M ∧ x ^ 3 + m ^ 2 = c ^ 3 ∧
      y ^ 2 + m ^ 2 = d ^ 2 := by
  subst e_M e_Y e_X3
  refine ⟨16 / 7, 48 / 7, 64 / 7, 32 / 7, 80 / 7, ?_⟩
  norm_num

/-- **IV.7** (Heath, p. 170). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. The cube 125, the square 25, the added square 100. -/
theorem IV_7 (X3 Y M : ℚ) (e_X3 : X3 = 125) (e_Y : Y = 25) (e_M : M = 100) :
    ∃ x y m d c : ℚ, x ^ 3 = X3 ∧ y ^ 2 = Y ∧ m ^ 2 = M ∧ x ^ 3 + m ^ 2 = d ^ 2 ∧
      y ^ 2 + m ^ 2 = c ^ 3 := by
  subst e_M e_Y e_X3
  refine ⟨5, 5, 10, 15, 5, ?_⟩
  norm_num

/-- **IV.7** (Heath, p. 170; otherwise). The given numbers and Diophantus' answer satisfy the system
of the Book table. The roots are rational. -/
theorem IV_7_2 (X3 Y M : ℚ) (e_X3 : X3 = 8000) (e_Y : Y = 1600) (e_M : M = 6400) :
    ∃ x y m d c : ℚ, x ^ 3 = X3 ∧ y ^ 2 = Y ∧ m ^ 2 = M ∧ x ^ 3 + m ^ 2 = d ^ 2 ∧
      y ^ 2 + m ^ 2 = c ^ 3 := by
  subst e_M e_Y e_X3
  refine ⟨20, 40, 80, 120, 20, ?_⟩
  norm_num

/-- **IV.8** (Heath, p. 171). The given numbers and Diophantus' answer satisfy the system of the
Book table. The cube 343/2197 with side 7/13, the added number 1/13. -/
theorem IV_8 (x m : ℚ) (e_x : x = 7 / 13) (e_m : m = 1 / 13) :
    x ^ 3 + m = (x + m) ^ 3 := by
  subst e_m e_x
  norm_num

/-- **IV.9** (Heath, p. 172). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. The cube 125/343 with side 5/7, the added number 267/343. -/
theorem IV_9 (x m : ℚ) (e_x : x = 5 / 7) (e_m : m = 267 / 343) :
    ∃ c : ℚ, x ^ 3 + m = c ∧ x + m = c ^ 3 := by
  subst e_m e_x
  refine ⟨8 / 7, ?_⟩
  norm_num

/-- **IV.10** (Heath, p. 172). The given numbers and Diophantus' answer satisfy the system of the
Book table. The cubes 125/343, 512/343. -/
theorem IV_10 (x y : ℚ) (e_x : x = 5 / 7) (e_y : y = 8 / 7) :
    x ^ 3 + y ^ 3 = x + y := by
  subst e_y e_x
  norm_num

/-- **IV.11** (Heath, p. 173). The given numbers and Diophantus' answer satisfy the system of the
Book table. -/
theorem IV_11 (x y : ℚ) (e_x : x = 8 / 13) (e_y : y = 7 / 13) :
    x ^ 3 - y ^ 3 = x - y := by
  subst e_y e_x
  norm_num

/-- **IV.12** (Heath, p. 174). The given numbers and Diophantus' answer satisfy the system of the
Book table. -/
theorem IV_12 (x y : ℚ) (e_x : x = 8 / 13) (e_y : y = 7 / 13) :
    x ^ 3 + y = y ^ 3 + x := by
  subst e_y e_x
  norm_num

/-- **IV.13** (Heath, p. 174). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem IV_13 (x y : ℚ) (e_x : x = 5624) (e_y : y = 3024) :
    ∃ u v w r : ℚ, x + 1 = u ^ 2 ∧ y + 1 = v ^ 2 ∧ x + y + 1 = w ^ 2 ∧ x - y + 1 = r ^ 2 := by
  subst e_y e_x
  refine ⟨75, 55, 93, 51, ?_⟩
  norm_num

/-- **IV.14** (Heath, p. 175). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. The squares 196/25, 121/25, 1, or (multiplied by 25) 196, 121,
25. -/
theorem IV_14 (X Y Z : ℚ) (e_X : X = 196) (e_Y : Y = 121) (e_Z : Z = 25) :
    ∃ x y z : ℚ, x ^ 2 = X ∧ y ^ 2 = Y ∧ z ^ 2 = Z ∧
      x ^ 2 + y ^ 2 + z ^ 2 = 2 * (x ^ 2 - z ^ 2) := by
  subst e_Z e_Y e_X
  refine ⟨14, 11, 5, ?_⟩
  norm_num

/-- **IV.15** (Heath, p. 175). The given numbers and Diophantus' answer satisfy the system of the
Book table. -/
theorem IV_15 (a b c x y z : ℚ) (e_a : a = 35) (e_b : b = 27) (e_c : c = 32) (e_x : x = 3)
    (e_y : y = 4) (e_z : z = 5) :
    (x + y) * z = a ∧ (y + z) * x = b ∧ (z + x) * y = c := by
  subst e_z e_y e_x e_c e_b e_a
  norm_num

/-- **IV.16** (Heath, p. 176). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem IV_16 (x y z s : ℚ) (e_x : x = 36621 / 2704) (e_y : y = 157300 / 2704)
    (e_z : z = 317304 / 2704) (e_s : s = x + y + z) :
    ∃ r u v w : ℚ, s = r ^ 2 ∧ x ^ 2 + y = u ^ 2 ∧ y ^ 2 + z = v ^ 2 ∧ z ^ 2 + x = w ^ 2 := by
  subst e_s e_z e_y e_x
  refine ⟨55 / 4, 3233 / 208, 3077 / 52, 6105 / 52, ?_⟩
  norm_num

/-- **IV.17** (Heath, p. 177). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem IV_17 (x y z s : ℚ) (e_x : x = 170989 / 10816) (e_y : y = 640692 / 10816)
    (e_z : z = 1270568 / 10816) (e_s : s = x + y + z) :
    ∃ r u v w : ℚ, s = r ^ 2 ∧ x ^ 2 - y = u ^ 2 ∧ y ^ 2 - z = v ^ 2 ∧ z ^ 2 - x = w ^ 2 := by
  subst e_s e_z e_y e_x
  refine ⟨111 / 8, 11489 / 832, 12113 / 208, 6105 / 52, ?_⟩
  norm_num

/-- **IV.18** (Heath, p. 177). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem IV_18 (x y : ℚ) (e_x : x = 1 / 16) (e_y : y = 262143 / 4096) :
    ∃ u v : ℚ, x ^ 3 + y = u ^ 3 ∧ y ^ 2 + x = v ^ 2 := by
  subst e_y e_x
  refine ⟨4, 262145 / 4096, ?_⟩
  norm_num

/-- **IV.19** (Heath, p. 178). Diophantus' answer, in terms of a parameter, satisfies the system of
the Book table at t = 1. The roots are rational. The indeterminate solution (x + 2, x, 4x + 4),
checked at sample values of x (here t). -/
theorem IV_19_at1 (t x y z : ℚ) (e_t : t = 1) (e_x : x = t + 2) (e_y : y = t)
    (e_z : z = 4 * t + 4) :
    ∃ u v w : ℚ, x * y + 1 = u ^ 2 ∧ y * z + 1 = v ^ 2 ∧ z * x + 1 = w ^ 2 := by
  subst e_z e_y e_x e_t
  refine ⟨2, 3, 5, ?_⟩
  norm_num

/-- **IV.19** (Heath, p. 178). Diophantus' answer, in terms of a parameter, satisfies the system of
the Book table at t = 2. The roots are rational. The indeterminate solution (x + 2, x, 4x + 4),
checked at sample values of x (here t). -/
theorem IV_19_at2 (t x y z : ℚ) (e_t : t = 2) (e_x : x = t + 2) (e_y : y = t)
    (e_z : z = 4 * t + 4) :
    ∃ u v w : ℚ, x * y + 1 = u ^ 2 ∧ y * z + 1 = v ^ 2 ∧ z * x + 1 = w ^ 2 := by
  subst e_z e_y e_x e_t
  refine ⟨3, 5, 7, ?_⟩
  norm_num

/-- **IV.19** (Heath, p. 178). Diophantus' answer, in terms of a parameter, satisfies the system of
the Book table at t = 1/3. The roots are rational. The indeterminate solution (x + 2, x, 4x + 4),
checked at sample values of x (here t). -/
theorem IV_19_at3 (t x y z : ℚ) (e_t : t = 1 / 3) (e_x : x = t + 2) (e_y : y = t)
    (e_z : z = 4 * t + 4) :
    ∃ u v w : ℚ, x * y + 1 = u ^ 2 ∧ y * z + 1 = v ^ 2 ∧ z * x + 1 = w ^ 2 := by
  subst e_z e_y e_x e_t
  refine ⟨4 / 3, 5 / 3, 11 / 3, ?_⟩
  norm_num

/-- **IV.19** (Heath, p. 178). Diophantus' answer, in terms of a parameter, satisfies the system of
the Book table at t = 7/5. The roots are rational. The indeterminate solution (x + 2, x, 4x + 4),
checked at sample values of x (here t). -/
theorem IV_19_at4 (t x y z : ℚ) (e_t : t = 7 / 5) (e_x : x = t + 2) (e_y : y = t)
    (e_z : z = 4 * t + 4) :
    ∃ u v w : ℚ, x * y + 1 = u ^ 2 ∧ y * z + 1 = v ^ 2 ∧ z * x + 1 = w ^ 2 := by
  subst e_z e_y e_x e_t
  refine ⟨12 / 5, 19 / 5, 29 / 5, ?_⟩
  norm_num

/-- **IV.20** (Heath, p. 181). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem IV_20 (x1 x2 x3 x4 : ℚ) (e_x1 : x1 = 1 / 16) (e_x2 : x2 = 33 / 16) (e_x3 : x3 = 68 / 16)
    (e_x4 : x4 = 105 / 16) :
    ∃ u12 u13 u14 u23 u24 u34 : ℚ, x1 * x2 + 1 = u12 ^ 2 ∧ x1 * x3 + 1 = u13 ^ 2 ∧
      x1 * x4 + 1 = u14 ^ 2 ∧ x2 * x3 + 1 = u23 ^ 2 ∧ x2 * x4 + 1 = u24 ^ 2 ∧
      x3 * x4 + 1 = u34 ^ 2 := by
  subst e_x4 e_x3 e_x2 e_x1
  refine ⟨17 / 16, 9 / 8, 19 / 16, 25 / 8, 61 / 16, 43 / 8, ?_⟩
  norm_num

/-- **IV.21** (Heath, p. 183). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem IV_21 (x y z : ℚ) (e_x : x = 81 / 7) (e_y : y = 144 / 7) (e_z : z = 256 / 7) :
    ∃ a b c : ℚ, x * z = y ^ 2 ∧ y - x = a ^ 2 ∧ z - y = b ^ 2 ∧ z - x = c ^ 2 := by
  subst e_z e_y e_x
  refine ⟨3, 4, 5, ?_⟩
  norm_num

/-- **IV.22** (Heath, p. 183). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. The numbers 1, 34/6, (2 1/2)/6. -/
theorem IV_22 (x y z : ℚ) (e_x : x = 1) (e_y : y = 34 / 6) (e_z : z = 5 / 12) :
    ∃ u v w : ℚ, x * y * z + x = u ^ 2 ∧ x * y * z + y = v ^ 2 ∧ x * y * z + z = w ^ 2 := by
  subst e_z e_y e_x
  refine ⟨11 / 6, 17 / 6, 5 / 3, ?_⟩
  norm_num

/-- **IV.23** (Heath, p. 184). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem IV_23 (x y z : ℚ) (e_x : x = 17 / 8) (e_y : y = 1) (e_z : z = 25 / 8) :
    ∃ u v w : ℚ, x * y * z - x = u ^ 2 ∧ x * y * z - y = v ^ 2 ∧ x * y * z - z = w ^ 2 := by
  subst e_z e_y e_x
  refine ⟨17 / 8, 19 / 8, 15 / 8, ?_⟩
  norm_num

/-- **IV.24** (Heath, p. 185). The given numbers and Diophantus' answer satisfy the system of the
Book table. The side c = 3x - 1 = 17/9 of Diophantus' cube is part of the solution. -/
theorem IV_24 (a x y c : ℚ) (e_a : a = 6) (e_x : x = 26 / 27) (e_y : y = 136 / 27)
    (e_c : c = 17 / 9) :
    x + y = a ∧ x * y = c ^ 3 - c := by
  subst e_c e_y e_x e_a
  norm_num

/-- **IV.25** (Heath, p. 186). The given numbers and Diophantus' answer satisfy the system of the
Book table. Diophantus' parts are 25/23, 27/23, 40/23; the sum of their differences is twice
(greatest - least), so the table's x is the greatest part and z the least. -/
theorem IV_25 (x y z s : ℚ) (e_x : x = 40 / 23) (e_y : y = 27 / 23) (e_z : z = 25 / 23)
    (e_s : s = x + y + z) :
    s = 4 ∧ x * y * z = 8 * (x - z) ^ 3 ∧ z < y ∧ y < x := by
  subst e_s e_z e_y e_x
  norm_num

/-- **IV.26** (Heath, p. 186). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem IV_26 (x y : ℚ) (e_x : x = 112 / 13) (e_y : y = 27 / 169) :
    ∃ u v : ℚ, x * (y + 1) = u ^ 3 ∧ y * (x + 1) = v ^ 3 := by
  subst e_y e_x
  refine ⟨28 / 13, 15 / 13, ?_⟩
  norm_num

/-- **IV.27** (Heath, p. 187). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem IV_27 (x y : ℚ) (e_x : x = 125 / 13) (e_y : y = 196 / 169) :
    ∃ u v : ℚ, x * (y - 1) = u ^ 3 ∧ y * (x - 1) = v ^ 3 := by
  subst e_y e_x
  refine ⟨15 / 13, 28 / 13, ?_⟩
  norm_num

/-- **IV.28** (Heath, p. 188). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem IV_28 (x y : ℚ) (e_x : x = 1728 / 512) (e_y : y = 728 / 512) :
    ∃ u v : ℚ, x * y + x + y = u ^ 3 ∧ x * y - x - y = v ^ 3 := by
  subst e_y e_x
  refine ⟨17 / 8, 1 / 8, ?_⟩
  norm_num

/-- **IV.28** (Heath, p. 188; otherwise). The given numbers and Diophantus' answer satisfy the
system of the Book table. The roots are rational. -/
theorem IV_28_2 (x y : ℚ) (e_x : x = 16 / 7) (e_y : y = 144 / 49) :
    ∃ u v : ℚ, x * y + x + y = u ^ 3 ∧ x * y - x - y = v ^ 3 := by
  subst e_y e_x
  refine ⟨16 / 7, 8 / 7, ?_⟩
  norm_num

/-- **IV.29** (Heath, p. 189). The given numbers and Diophantus' answer satisfy the system of the
Book table. The squares 121/100, 49/100, 361/100, 169/100, with sides x_i. -/
theorem IV_29 (a x1 x2 x3 x4 : ℚ) (e_a : a = 12) (e_x1 : x1 = 11 / 10) (e_x2 : x2 = 7 / 10)
    (e_x3 : x3 = 19 / 10) (e_x4 : x4 = 13 / 10) :
    x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 + x1 + x2 + x3 + x4 = a := by
  subst e_x4 e_x3 e_x2 e_x1 e_a
  norm_num

/-- **IV.30** (Heath, p. 189). The given numbers and Diophantus' answer satisfy the system of the
Book table. The squares 121/100, 169/100, 441/100, 289/100, with sides x_i. -/
theorem IV_30 (a x1 x2 x3 x4 : ℚ) (e_a : a = 4) (e_x1 : x1 = 11 / 10) (e_x2 : x2 = 13 / 10)
    (e_x3 : x3 = 21 / 10) (e_x4 : x4 = 17 / 10) :
    x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 - (x1 + x2 + x3 + x4) = a := by
  subst e_x4 e_x3 e_x2 e_x1 e_a
  norm_num

/-- **IV.31** (Heath, p. 189). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem IV_31 (a b x y : ℚ) (e_a : a = 3) (e_b : b = 5) (e_x : x = 6 / 25) (e_y : y = 19 / 25) :
    ∃ u : ℚ, x + y = 1 ∧ (x + a) * (y + b) = u ^ 2 := by
  subst e_y e_x e_b e_a
  refine ⟨108 / 25, ?_⟩
  norm_num

/-- **IV.31** (Heath, p. 190; otherwise). The given numbers and Diophantus' answer satisfy the
system of the Book table. The roots are rational. -/
theorem IV_31_2 (a b x y : ℚ) (e_a : a = 3) (e_b : b = 5) (e_x : x = 21 / 41) (e_y : y = 20 / 41) :
    ∃ u : ℚ, x + y = 1 ∧ (x + a) * (y + b) = u ^ 2 := by
  subst e_y e_x e_b e_a
  refine ⟨180 / 41, ?_⟩
  norm_num

/-- **IV.32** (Heath, p. 190). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem IV_32 (a x y z s : ℚ) (e_a : a = 6) (e_x : x = 5 / 3) (e_y : y = 5 / 3) (e_z : z = 8 / 3)
    (e_s : s = x + y + z) :
    ∃ u v : ℚ, s = a ∧ x * y + z = u ^ 2 ∧ x * y - z = v ^ 2 := by
  subst e_s e_z e_y e_x e_a
  refine ⟨7 / 3, 1 / 3, ?_⟩
  norm_num

/-- **IV.33** (Heath, p. 192). The given numbers and Diophantus' answer satisfy the system of the
Book table. First 8/7, second 12/7, the fraction 7/12; multiplied by 21: (24, 36). -/
theorem IV_33 (m n x y f : ℚ) (e_m : m = 3) (e_n : n = 5) (e_x : x = 24) (e_y : y = 36)
    (e_f : f = 7 / 12) :
    x + f * y = m * (y - f * y) ∧ y + f * x = n * (x - f * x) := by
  subst e_f e_y e_x e_n e_m
  norm_num

/-- **Lem. IV.34** (Heath, p. 192). The given numbers and Diophantus' answer satisfy the system of
the Book table. -/
theorem Lem_IV_34 (a x y : ℚ) (e_a : a = 8) (e_x : x = 5 / 4) (e_y : y = 3) :
    (x + 1) * (y + 1) = a + 1 := by
  subst e_y e_x e_a
  norm_num

/-- **Lem. IV.34** (Heath, p. 192; indeterminate). Diophantus' answer, in terms of a parameter,
satisfies the system of the Book table at t = 2. The second x - 1 and the first 9/x - 1, checked at
sample values of x (here t). -/
theorem Lem_IV_34_2_at1 (t a x y : ℚ) (e_t : t = 2) (e_a : a = 8) (e_x : x = 9 / t - 1)
    (e_y : y = t - 1) :
    (x + 1) * (y + 1) = a + 1 := by
  subst e_y e_x e_a e_t
  norm_num

/-- **Lem. IV.34** (Heath, p. 192; indeterminate). Diophantus' answer, in terms of a parameter,
satisfies the system of the Book table at t = 3. The second x - 1 and the first 9/x - 1, checked at
sample values of x (here t). -/
theorem Lem_IV_34_2_at2 (t a x y : ℚ) (e_t : t = 3) (e_a : a = 8) (e_x : x = 9 / t - 1)
    (e_y : y = t - 1) :
    (x + 1) * (y + 1) = a + 1 := by
  subst e_y e_x e_a e_t
  norm_num

/-- **Lem. IV.34** (Heath, p. 192; indeterminate). Diophantus' answer, in terms of a parameter,
satisfies the system of the Book table at t = 5/2. The second x - 1 and the first 9/x - 1, checked
at sample values of x (here t). -/
theorem Lem_IV_34_2_at3 (t a x y : ℚ) (e_t : t = 5 / 2) (e_a : a = 8) (e_x : x = 9 / t - 1)
    (e_y : y = t - 1) :
    (x + 1) * (y + 1) = a + 1 := by
  subst e_y e_x e_a e_t
  norm_num

/-- **IV.34** (Heath, p. 193). The given numbers and Diophantus' answer satisfy the system of the
Book table. Product plus sum of first and second 8, of second and third 15, of third and first 24.
-/
theorem IV_34 (a b c x y z : ℚ) (e_a : a = 8) (e_b : b = 15) (e_c : c = 24) (e_x : x = 33 / 12)
    (e_y : y = 7 / 5) (e_z : z = 68 / 12) :
    (x + 1) * (y + 1) = a + 1 ∧ (y + 1) * (z + 1) = b + 1 ∧ (z + 1) * (x + 1) = c + 1 := by
  subst e_z e_y e_x e_c e_b e_a
  norm_num

/-- **Lem. IV.35** (Heath, p. 193). The given numbers and Diophantus' answer satisfy the system of
the Book table. -/
theorem Lem_IV_35 (a x y : ℚ) (e_a : a = 8) (e_x : x = 11 / 2) (e_y : y = 3) :
    (x - 1) * (y - 1) = a + 1 := by
  subst e_y e_x e_a
  norm_num

/-- **Lem. IV.35** (Heath, p. 193; indeterminate). Diophantus' answer, in terms of a parameter,
satisfies the system of the Book table at t = 1. The second x + 1 and the first 1 + 9/x, checked at
sample values of x (here t). -/
theorem Lem_IV_35_2_at1 (t a x y : ℚ) (e_t : t = 1) (e_a : a = 8) (e_x : x = 1 + 9 / t)
    (e_y : y = t + 1) :
    (x - 1) * (y - 1) = a + 1 := by
  subst e_y e_x e_a e_t
  norm_num

/-- **Lem. IV.35** (Heath, p. 193; indeterminate). Diophantus' answer, in terms of a parameter,
satisfies the system of the Book table at t = 3. The second x + 1 and the first 1 + 9/x, checked at
sample values of x (here t). -/
theorem Lem_IV_35_2_at2 (t a x y : ℚ) (e_t : t = 3) (e_a : a = 8) (e_x : x = 1 + 9 / t)
    (e_y : y = t + 1) :
    (x - 1) * (y - 1) = a + 1 := by
  subst e_y e_x e_a e_t
  norm_num

/-- **Lem. IV.35** (Heath, p. 193; indeterminate). Diophantus' answer, in terms of a parameter,
satisfies the system of the Book table at t = 7/2. The second x + 1 and the first 1 + 9/x, checked
at sample values of x (here t). -/
theorem Lem_IV_35_2_at3 (t a x y : ℚ) (e_t : t = 7 / 2) (e_a : a = 8) (e_x : x = 1 + 9 / t)
    (e_y : y = t + 1) :
    (x - 1) * (y - 1) = a + 1 := by
  subst e_y e_x e_a e_t
  norm_num

/-- **IV.35** (Heath, p. 194). The given numbers and Diophantus' answer satisfy the system of the
Book table. -/
theorem IV_35 (a b c x y z : ℚ) (e_a : a = 8) (e_b : b = 15) (e_c : c = 24) (e_x : x = 57 / 12)
    (e_y : y = 17 / 5) (e_z : z = 92 / 12) :
    x * y - x - y = a ∧ y * z - y - z = b ∧ z * x - z - x = c := by
  subst e_z e_y e_x e_c e_b e_a
  norm_num

/-- **Lem. IV.36** (Heath, p. 194). The given numbers and Diophantus' answer satisfy the system of
the Book table. -/
theorem Lem_IV_36 (m x y : ℚ) (e_m : m = 3) (e_x : x = 15 / 2) (e_y : y = 5) :
    x * y = m * (x + y) := by
  subst e_y e_x e_m
  norm_num

/-- **Lem. IV.36** (Heath, p. 194; indeterminate). Diophantus' answer, in terms of a parameter,
satisfies the system of the Book table at t = 4. The numbers 3x/(x - 3), x, checked at sample values
of x (here t). -/
theorem Lem_IV_36_2_at1 (t m x y : ℚ) (e_t : t = 4) (e_m : m = 3) (e_x : x = 3 * t / (t - 3))
    (e_y : y = t) :
    x * y = m * (x + y) := by
  subst e_y e_x e_m e_t
  norm_num

/-- **Lem. IV.36** (Heath, p. 194; indeterminate). Diophantus' answer, in terms of a parameter,
satisfies the system of the Book table at t = 5. The numbers 3x/(x - 3), x, checked at sample values
of x (here t). -/
theorem Lem_IV_36_2_at2 (t m x y : ℚ) (e_t : t = 5) (e_m : m = 3) (e_x : x = 3 * t / (t - 3))
    (e_y : y = t) :
    x * y = m * (x + y) := by
  subst e_y e_x e_m e_t
  norm_num

/-- **Lem. IV.36** (Heath, p. 194; indeterminate). Diophantus' answer, in terms of a parameter,
satisfies the system of the Book table at t = 13/2. The numbers 3x/(x - 3), x, checked at sample
values of x (here t). -/
theorem Lem_IV_36_2_at3 (t m x y : ℚ) (e_t : t = 13 / 2) (e_m : m = 3) (e_x : x = 3 * t / (t - 3))
    (e_y : y = t) :
    x * y = m * (x + y) := by
  subst e_y e_x e_m e_t
  norm_num

/-- **IV.36** (Heath, p. 194). The given numbers and Diophantus' answer satisfy the system of the
Book table. -/
theorem IV_36 (m n k x y z : ℚ) (e_m : m = 3) (e_n : n = 4) (e_k : k = 5) (e_x : x = 360 / 51)
    (e_y : y = 120 / 23) (e_z : z = 480 / 28) :
    x * y = m * (x + y) ∧ y * z = n * (y + z) ∧ z * x = k * (z + x) := by
  subst e_z e_y e_x e_k e_n e_m
  norm_num

/-- **IV.37** (Heath, p. 196). The given numbers and Diophantus' answer satisfy the system of the
Book table. Heath writes the first number as (352 1/2)/30. -/
theorem IV_37 (m n k x y z s : ℚ) (e_m : m = 3) (e_n : n = 4) (e_k : k = 5) (e_x : x = 705 / 60)
    (e_y : y = 282 / 30) (e_z : z = 470 / 30) (e_s : s = x + y + z) :
    x * y = m * s ∧ y * z = n * s ∧ z * x = k * s := by
  subst e_s e_z e_y e_x e_k e_n e_m
  norm_num

/-- **IV.38** (Heath, p. 196). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. The sum is 81; 153 is the triangular number with n = 17, 6400 =
80^2, 8 = 2^3. -/
theorem IV_38 (x y z n s : ℚ) (e_x : x = 153 / 81) (e_y : y = 6400 / 81) (e_z : z = 8 / 81)
    (e_n : n = 17) (e_s : s = x + y + z) :
    ∃ m k : ℚ, s * x = n * (n + 1) / 2 ∧ s * y = m ^ 2 ∧ s * z = k ^ 3 := by
  subst e_s e_n e_z e_y e_x
  refine ⟨80, 2, ?_⟩
  norm_num

/-- **IV.39** (Heath, p. 198). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. Also written 11007/726, 2817/726, 87/726 (the same numbers). -/
theorem IV_39 (m x y z : ℚ) (e_m : m = 3) (e_x : x = 7338 / 484) (e_y : y = 1878 / 484)
    (e_z : z = 58 / 484) :
    ∃ a b c : ℚ, x - y = m * (y - z) ∧ x + y = a ^ 2 ∧ y + z = b ^ 2 ∧ z + x = c ^ 2 := by
  subst e_z e_y e_x e_m
  refine ⟨48 / 11, 2, 43 / 11, ?_⟩
  norm_num

/-- **IV.40** (Heath, p. 199). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem IV_40 (m x y z : ℚ) (e_m : m = 3) (e_x : x = 3069000 / 331776) (e_y : y = 2633544 / 331776)
    (e_z : z = 138681 / 331776) :
    ∃ a b c : ℚ, x ^ 2 - y ^ 2 = m * (y - z) ∧ x + y = a ^ 2 ∧ y + z = b ^ 2 ∧ z + x = c ^ 2 := by
  subst e_z e_y e_x e_m
  refine ⟨199 / 48, 185 / 64, 199 / 64, ?_⟩
  norm_num

/-- **V.1** (Heath, p. 200). The given numbers and Diophantus' answer satisfy the system of the Book
table. The roots are rational. Heath: 42 1/4, (2346 1/2)/104, 130321/10816. -/
theorem V_1 (a x y z : ℚ) (e_a : a = 12) (e_x : x = 169 / 4) (e_y : y = 4693 / 208)
    (e_z : z = 130321 / 10816) :
    ∃ u v w : ℚ, u ^ 2 = x - a ∧ v ^ 2 = y - a ∧ w ^ 2 = z - a ∧ x = u ^ 2 + a ∧ y = v ^ 2 + a ∧
      z = w ^ 2 + a ∧ x * z = y ^ 2 := by
  subst e_z e_y e_x e_a
  refine ⟨11 / 2, 13 / 4, 23 / 104, ?_⟩
  norm_num

/-- **V.2** (Heath, p. 201). The given numbers and Diophantus' answer satisfy the system of the Book
table. The roots are rational. Heath: 90 1/4, (389 1/2)/152, 1681/23104. -/
theorem V_2 (a X Y Z : ℚ) (e_a : a = 20) (e_X : X = 361 / 4) (e_Y : Y = 779 / 304)
    (e_Z : Z = 1681 / 23104) :
    ∃ u v w : ℚ, u ^ 2 = X + a ∧ v ^ 2 = Y + a ∧ w ^ 2 = Z + a ∧
      (u ^ 2 - a) * (w ^ 2 - a) = (v ^ 2 - a) ^ 2 := by
  subst e_Z e_Y e_X e_a
  refine ⟨21 / 2, 19 / 4, 681 / 152, ?_⟩
  norm_num

/-- **V.3** (Heath, p. 202). The given numbers and Diophantus' answer satisfy the system of the Book
table. The roots are rational. -/
theorem V_3 (a x y z : ℚ) (e_a : a = 5) (e_x : x = 2861 / 676) (e_y : y = 7645 / 676)
    (e_z : z = 20336 / 676) :
    ∃ r s t u v w : ℚ, x + a = r ^ 2 ∧ y + a = s ^ 2 ∧ z + a = t ^ 2 ∧ x * y + a = u ^ 2 ∧
      y * z + a = v ^ 2 ∧ z * x + a = w ^ 2 := by
  subst e_z e_y e_x e_a
  refine ⟨79 / 26, 105 / 26, 77 / 13, 4915 / 676, 3140 / 169, 1944 / 169, ?_⟩
  norm_num

/-- **V.4** (Heath, p. 202). The given numbers and Diophantus' answer satisfy the system of the Book
table. The roots are rational. -/
theorem V_4 (a x y z : ℚ) (e_a : a = 6) (e_x : x = 4993 / 784) (e_y : y = 6729 / 784)
    (e_z : z = 22660 / 784) :
    ∃ r s t u v w : ℚ, x - a = r ^ 2 ∧ y - a = s ^ 2 ∧ z - a = t ^ 2 ∧ x * y - a = u ^ 2 ∧
      y * z - a = v ^ 2 ∧ z * x - a = w ^ 2 := by
  subst e_z e_y e_x e_a
  refine ⟨17 / 28, 45 / 28, 67 / 14, 5469 / 784, 6099 / 392, 5231 / 392, ?_⟩
  norm_num

/-- **V.5** (Heath, p. 203). The given numbers and Diophantus' answer satisfy the system of the Book
table. The roots are rational. -/
theorem V_5 (X Y Z : ℚ) (e_X : X = 25 / 9) (e_Y : Y = 64 / 9) (e_Z : Z = 196 / 9) :
    ∃ x y z q1 q2 q3 r1 r2 r3 : ℚ, X = x ^ 2 ∧ Y = y ^ 2 ∧ Z = z ^ 2 ∧ X * Y + X + Y = q1 ^ 2 ∧
      Y * Z + Y + Z = q2 ^ 2 ∧ Z * X + Z + X = q3 ^ 2 ∧ X * Y + Z = r1 ^ 2 ∧ Y * Z + X = r2 ^ 2 ∧
      Z * X + Y = r3 ^ 2 := by
  subst e_Z e_Y e_X
  refine ⟨5 / 3, 8 / 3, 14 / 3, 49 / 9, 122 / 9, 83 / 9, 58 / 9, 113 / 9, 74 / 9, ?_⟩
  norm_num

/-- **V.6** (Heath, p. 203). The given numbers and Diophantus' answer satisfy the system of the Book
table. The roots are rational. -/
theorem V_6 (X Y Z : ℚ) (e_X : X = 59 / 25) (e_Y : Y = 114 / 25) (e_Z : Z = 246 / 25) :
    ∃ x y z q1 q2 q3 r1 r2 r3 : ℚ, x ^ 2 = X - 2 ∧ y ^ 2 = Y - 2 ∧ z ^ 2 = Z - 2 ∧ X = x ^ 2 + 2 ∧
      Y = y ^ 2 + 2 ∧ Z = z ^ 2 + 2 ∧ X * Y - X - Y = q1 ^ 2 ∧ Y * Z - Y - Z = q2 ^ 2 ∧
      Z * X - Z - X = q3 ^ 2 ∧ X * Y - Z = r1 ^ 2 ∧ Y * Z - X = r2 ^ 2 ∧ Z * X - Y = r3 ^ 2 := by
  subst e_Z e_Y e_X
  refine ⟨3 / 5, 8 / 5, 14 / 5, 49 / 25, 138 / 25, 83 / 25, 24 / 25, 163 / 25, 108 / 25, ?_⟩
  norm_num

/-- **Lem. I V.7** (Heath, p. 203). The given numbers and Diophantus' answer satisfy the system of
the Book table. The roots are rational. Diophantus finds (3/5, 1), or (3, 5). -/
theorem Lem_I_V_7 (x y : ℚ) (e_x : x = 3) (e_y : y = 5) :
    ∃ w : ℚ, x ^ 2 + x * y + y ^ 2 = w ^ 2 := by
  subst e_y e_x
  refine ⟨7, ?_⟩
  norm_num

/-- **Lem. II V.7** (Heath, p. 204). The given numbers and Diophantus' answer satisfy the system of
the Book table. The triangles (40, 42, 58), (24, 70, 74), (15, 112, 113), each of area 840; k and t
as in the table's convention for Book VI, so that the area is k^2 g(t). -/
theorem Lem_II_V_7 (p1 b1 h1 p2 b2 h2 p3 b3 h3 t1 k1 t2 k2 t3 k3 : ℚ) (e_p1 : p1 = 40)
    (e_b1 : b1 = 42) (e_h1 : h1 = 58) (e_p2 : p2 = 24) (e_b2 : b2 = 70) (e_h2 : h2 = 74)
    (e_p3 : p3 = 15) (e_b3 : b3 = 112) (e_h3 : h3 = 113) (e_t1 : t1 = (h1 + p1) / b1)
    (e_k1 : k1 = b1 / (2 * t1)) (e_t2 : t2 = (h2 + p2) / b2) (e_k2 : k2 = b2 / (2 * t2))
    (e_t3 : t3 = (h3 + p3) / b3) (e_k3 : k3 = b3 / (2 * t3)) :
    p1 ^ 2 + b1 ^ 2 = h1 ^ 2 ∧ p2 ^ 2 + b2 ^ 2 = h2 ^ 2 ∧ p3 ^ 2 + b3 ^ 2 = h3 ^ 2 ∧
      k1 ^ 2 * t1 * (t1 ^ 2 - 1) = k2 ^ 2 * t2 * (t2 ^ 2 - 1) ∧
      k2 ^ 2 * t2 * (t2 ^ 2 - 1) = k3 ^ 2 * t3 * (t3 ^ 2 - 1) := by
  subst e_k3 e_t3 e_k2 e_t2 e_k1 e_t1 e_h3 e_b3 e_p3 e_h2 e_b2 e_p2 e_h1 e_b1 e_p1
  norm_num

/-- **V.7** (Heath, p. 205). The given numbers and Diophantus' answer satisfy the system of the Book
table. The roots are rational. -/
theorem V_7 (x1 x2 x3 s : ℚ) (e_x1 : x1 = 406 / 96) (e_x2 : x2 = 518 / 96) (e_x3 : x3 = 791 / 96)
    (e_s : s = x1 + x2 + x3) :
    ∃ u1 u2 u3 v1 v2 v3 : ℚ, x1 ^ 2 + s = u1 ^ 2 ∧ x2 ^ 2 + s = u2 ^ 2 ∧ x3 ^ 2 + s = u3 ^ 2 ∧
      x1 ^ 2 - s = v1 ^ 2 ∧ x2 ^ 2 - s = v2 ^ 2 ∧ x3 ^ 2 - s = v3 ^ 2 := by
  subst e_s e_x3 e_x2 e_x1
  refine ⟨287 / 48, 329 / 48, 889 / 96, 7 / 48, 161 / 48, 679 / 96, ?_⟩
  norm_num

/-- **Lem. V.8** (Heath, p. 206). The given numbers and Diophantus' answer satisfy the system of the
Book table. Given the squares 4, 9, 16, Diophantus finds 1 1/2, 2 2/3, 6. -/
theorem Lem_V_8 (a b c x y z : ℚ) (e_a : a = 2) (e_b : b = 3) (e_c : c = 4) (e_x : x = 6)
    (e_y : y = 8 / 3) (e_z : z = 3 / 2) :
    y * z = a ^ 2 ∧ z * x = b ^ 2 ∧ x * y = c ^ 2 := by
  subst e_z e_y e_x e_c e_b e_a
  norm_num

/-- **V.8** (Heath, p. 206). The given numbers and Diophantus' answer satisfy the system of the Book
table. The roots are rational. The numbers in Heath's bracket, after Tannery's corrections of the
text's figures. -/
theorem V_8 (x y z s P1 P2 P3 : ℚ) (e_x : x = 781543 / 255380) (e_y : y = 781543 / 109520)
    (e_z : z = 781543 / 67280) (e_s : s = x + y + z) (e_P1 : P1 = y * z) (e_P2 : P2 = z * x)
    (e_P3 : P3 = x * y) :
    ∃ u1 u2 u3 v1 v2 v3 : ℚ, P1 + s = u1 ^ 2 ∧ P2 + s = u2 ^ 2 ∧ P3 + s = u3 ^ 2 ∧ P1 - s = v1 ^ 2 ∧
      P2 - s = v2 ^ 2 ∧ P3 - s = v3 ^ 2 := by
  subst e_P3 e_P2 e_P1 e_s e_z e_y e_x
  refine ⟨99255961 / 9699920, 36732521 / 4849960, 32043263 / 4849960, 75809671 / 9699920,
    17975489 / 4849960, 781543 / 4849960, ?_⟩
  norm_num

/-- **V.9** (Heath, p. 207). The given numbers and Diophantus' answer satisfy the system of the Book
table. The roots are rational. -/
theorem V_9 (a x y : ℚ) (e_a : a = 6) (e_x : x = 4843 / 10201) (e_y : y = 5358 / 10201) :
    ∃ u v : ℚ, x + y = 1 ∧ x + a = u ^ 2 ∧ y + a = v ^ 2 := by
  subst e_y e_x e_a
  refine ⟨257 / 101, 258 / 101, ?_⟩
  norm_num

/-- **V.10** (Heath, p. 208). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem V_10 (a b x y : ℚ) (e_a : a = 2) (e_b : b = 6) (e_x : x = 1438 / 2809)
    (e_y : y = 1371 / 2809) :
    ∃ u v : ℚ, x + y = 1 ∧ u ^ 2 = x + a ∧ v ^ 2 = y + b ∧ u ^ 2 + v ^ 2 = 1 + a + b := by
  subst e_y e_x e_b e_a
  refine ⟨84 / 53, 135 / 53, ?_⟩
  norm_num

/-- **V.11** (Heath, p. 209). The given numbers and Diophantus' answer satisfy the system of the
Book table. Diophantus gives the sides 3 - 35x, 31x + 4/5, 37x + 3/5 with x = 116/3555 and stops;
the parts of unity are u^2 - 3 etc. -/
theorem V_11 (a u v w : ℚ) (e_a : a = 3) (e_u : u = 3 - 35 * 116 / 3555)
    (e_v : v = 31 * 116 / 3555 + 4 / 5) (e_w : w = 37 * 116 / 3555 + 3 / 5) :
    u ^ 2 > a ∧ v ^ 2 > a ∧ w ^ 2 > a ∧ u ^ 2 + v ^ 2 + w ^ 2 = 3 * a + 1 := by
  subst e_w e_v e_u e_a
  norm_num

/-- **V.12** (Heath, p. 210; Wertheim (Heath's note)). The given numbers and Diophantus' answer
satisfy the system of the Book table. The roots are rational. Diophantus only outlines the method;
the numbers are Wertheim's, from Heath's note. -/
theorem V_12 (a b c x y z : ℚ) (e_a : a = 2) (e_b : b = 3) (e_c : c = 4) (e_x : x = 140447 / 707281)
    (e_y : y = 502557 / 707281) (e_z : z = 64277 / 707281) :
    ∃ u v w : ℚ, x + y + z = 1 ∧ u ^ 2 = x + a ∧ v ^ 2 = y + b ∧ w ^ 2 = z + c ∧
      u ^ 2 + v ^ 2 + w ^ 2 = 1 + a + b + c := by
  subst e_z e_y e_x e_c e_b e_a
  refine ⟨43 / 29, 1620 / 841, 1701 / 841, ?_⟩
  norm_num

/-- **V.13** (Heath, p. 211; Wertheim (Heath's note)). The given numbers and Diophantus' answer
satisfy the system of the Book table. The roots are rational. Diophantus only outlines the method;
the numbers are Wertheim's, from Heath's note. -/
theorem V_13 (a x y z : ℚ) (e_a : a = 10) (e_x : x = 6) (e_y : y = 2010 / 841)
    (e_z : z = 1354 / 841) :
    ∃ u v w : ℚ, x + y + z = a ∧ u ^ 2 = y + z ∧ v ^ 2 = z + x ∧ w ^ 2 = x + y ∧
      u ^ 2 + v ^ 2 + w ^ 2 = 2 * a := by
  subst e_z e_y e_x e_a
  refine ⟨2, 80 / 29, 84 / 29, ?_⟩
  norm_num

/-- **V.14** (Heath, p. 212; Diophantus and Wertheim (Heath's note)). The given numbers and
Diophantus' answer satisfy the system of the Book table. The roots are rational. Diophantus gives
the parts 1 and 6 and outlines the division of 17 for the other two; those are Wertheim's, from
Heath's note. -/
theorem V_14 (a x1 x2 x3 x4 : ℚ) (e_a : a = 10) (e_x1 : x1 = 1) (e_x2 : x2 = 6)
    (e_x3 : x3 = 185754 / 121801) (e_x4 : x4 = 179649 / 121801) :
    ∃ u1 u2 u3 u4 : ℚ, x1 + x2 + x3 + x4 = a ∧ u1 ^ 2 = x2 + x3 + x4 ∧ u2 ^ 2 = x1 + x3 + x4 ∧
      u3 ^ 2 = x1 + x2 + x4 ∧ u4 ^ 2 = x1 + x2 + x3 ∧
      u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2 = 3 * a := by
  subst e_x4 e_x3 e_x2 e_x1 e_a
  refine ⟨3, 2, 1016 / 349, 1019 / 349, ?_⟩
  norm_num

/-- **V.15** (Heath, p. 213). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. Diophantus: the sum x = 15/54 and the numbers (1538/3375) x^3,
(18577/3375) x^3, 7 x^3. -/
theorem V_15 (x1 x2 x3 s : ℚ) (e_x1 : x1 = 1538 / 3375 * (15 / 54) ^ 3)
    (e_x2 : x2 = 18577 / 3375 * (15 / 54) ^ 3) (e_x3 : x3 = 7 * (15 / 54) ^ 3)
    (e_s : s = x1 + x2 + x3) :
    ∃ u v w : ℚ, s = 15 / 54 ∧ s ^ 3 + x1 = u ^ 3 ∧ s ^ 3 + x2 = v ^ 3 ∧ s ^ 3 + x3 = w ^ 3 ∧
      u ^ 3 + v ^ 3 + w ^ 3 = 3 * s ^ 3 + s := by
  subst e_s e_x3 e_x2 e_x1
  refine ⟨17 / 54, 14 / 27, 5 / 9, ?_⟩
  norm_num

/-- **V.16** (Heath, p. 214; Vieta's cubes (Heath's note)). The given numbers and Diophantus' answer
satisfy the system of the Book table. The roots are rational. Diophantus finds the sum x = 2/3 but
does not compute the three cubes making 3/4; Heath's note completes them by Vieta's rule: (5/6)^3 +
(101/182)^3 + (20/273)^3. -/
theorem V_16 (x1 x2 x3 s : ℚ) (e_x1 : x1 = 91 / 216 * 8 / 27)
    (e_x2 : x2 = 4998267 / 6028568 * 8 / 27) (e_x3 : x3 = 20338417 / 20346417 * 8 / 27)
    (e_s : s = x1 + x2 + x3) :
    ∃ u v w : ℚ, s = 2 / 3 ∧ s ^ 3 - x1 = u ^ 3 ∧ s ^ 3 - x2 = v ^ 3 ∧ s ^ 3 - x3 = w ^ 3 ∧
      u ^ 3 + v ^ 3 + w ^ 3 = 3 * s ^ 3 - s := by
  subst e_s e_x3 e_x2 e_x1
  refine ⟨5 / 9, 101 / 273, 40 / 819, ?_⟩
  norm_num

/-- **V.17** (Heath, p. 215). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. Diophantus: the sum x = 5/17 and the numbers (341/125) x^3,
(854/125) x^3, (250/125) x^3. -/
theorem V_17 (x1 x2 x3 s : ℚ) (e_x1 : x1 = 341 / 125 * (5 / 17) ^ 3)
    (e_x2 : x2 = 854 / 125 * (5 / 17) ^ 3) (e_x3 : x3 = 250 / 125 * (5 / 17) ^ 3)
    (e_s : s = x1 + x2 + x3) :
    ∃ u v w : ℚ, s = 5 / 17 ∧ x1 - s ^ 3 = u ^ 3 ∧ x2 - s ^ 3 = v ^ 3 ∧ x3 - s ^ 3 = w ^ 3 ∧
      u ^ 3 + v ^ 3 + w ^ 3 = s - 3 * s ^ 3 := by
  subst e_s e_x3 e_x2 e_x1
  refine ⟨6 / 17, 9 / 17, 5 / 17, ?_⟩
  norm_num

/-- **V.18** (Heath, p. 215). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem V_18 (x1 x2 x3 s : ℚ) (e_x1 : x1 = 3 / 729) (e_x2 : x2 = 15 / 729) (e_x3 : x3 = 63 / 729)
    (e_s : s = x1 + x2 + x3) :
    ∃ u v w m : ℚ, s ^ 3 + x1 = u ^ 2 ∧ s ^ 3 + x2 = v ^ 2 ∧ s ^ 3 + x3 = w ^ 2 ∧ s = m ^ 2 ∧
      u ^ 2 + v ^ 2 + w ^ 2 = m ^ 2 + 3 * m ^ 6 := by
  subst e_s e_x3 e_x2 e_x1
  refine ⟨2 / 27, 4 / 27, 8 / 27, 1 / 3, ?_⟩
  norm_num

/-- **V.20** (Heath, p. 217; Wertheim (Heath's note)). The given numbers and Diophantus' answer
satisfy the system of the Book table. The roots are rational. Diophantus: divide 13/64 into three
squares, "which is easy"; the numbers are Wertheim's. -/
theorem V_20 (a x1 x2 x3 : ℚ) (e_a : a = 1 / 4) (e_x1 : x1 = 250 / 1600) (e_x2 : x2 = 89 / 1600)
    (e_x3 : x3 = 61 / 1600) :
    ∃ u v w : ℚ, x1 + x2 + x3 = a ∧ x1 - a ^ 3 = u ^ 2 ∧ x2 - a ^ 3 = v ^ 2 ∧ x3 - a ^ 3 = w ^ 2 ∧
      u ^ 2 + v ^ 2 + w ^ 2 = a - 3 * a ^ 3 := by
  subst e_x3 e_x2 e_x1 e_a
  refine ⟨3 / 8, 1 / 5, 3 / 20, ?_⟩
  norm_num

/-- **V.21** (Heath, p. 219). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. The squares (in Heath's bracket) 16/9, 100/9, 4/25; X = yz etc.
for the squares x^2, y^2, z^2, as in the proof of Lemma 3.3. -/
theorem V_21 (A B C : ℚ) (e_A : A = 16 / 9) (e_B : B = 100 / 9) (e_C : C = 4 / 25) :
    ∃ x y z X Y Z r1 r2 r3 q : ℚ, x ^ 2 = A ∧ y ^ 2 = B ∧ z ^ 2 = C ∧ X = y * z ∧ Y = z * x ∧
      Z = x * y ∧ X ^ 2 + 1 = r1 ^ 2 ∧ Y ^ 2 + 1 = r2 ^ 2 ∧ Z ^ 2 + 1 = r3 ^ 2 ∧
      X * Y * Z = q ^ 2 := by
  subst e_C e_B e_A
  refine ⟨4 / 3, 10 / 3, 2 / 5, 4 / 3, 8 / 15, 40 / 9, 5 / 3, 17 / 15, 41 / 9, 16 / 9, ?_⟩
  norm_num

/-- **V.22** (Heath, p. 220). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. Diophantus: the squares (16/25) x^2, (576/625) x^2,
(14400/28561) x^2 with x = 65/48; X = yz etc. as in V.21. -/
theorem V_22 (A B C : ℚ) (e_A : A = 16 / 25 * (65 / 48) ^ 2) (e_B : B = 576 / 625 * (65 / 48) ^ 2)
    (e_C : C = 14400 / 28561 * (65 / 48) ^ 2) :
    ∃ x y z X Y Z r1 r2 r3 q : ℚ, x ^ 2 = A ∧ y ^ 2 = B ∧ z ^ 2 = C ∧ X = y * z ∧ Y = z * x ∧
      Z = x * y ∧ X ^ 2 - 1 = r1 ^ 2 ∧ Y ^ 2 - 1 = r2 ^ 2 ∧ Z ^ 2 - 1 = r3 ^ 2 ∧
      X * Y * Z = q ^ 2 := by
  subst e_C e_B e_A
  refine ⟨13 / 12, 13 / 10, 25 / 26, 5 / 4, 25 / 24, 169 / 120, 3 / 4, 7 / 24, 119 / 120, 65 / 48,
    ?_⟩
  norm_num

/-- **V.23** (Heath, p. 221). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. Diophantus: the squares (25/16) x^2, (625/576) x^2,
(28561/14400) x^2 with x = 48/65; X = yz etc. as in V.21. -/
theorem V_23 (A B C : ℚ) (e_A : A = 25 / 16 * (48 / 65) ^ 2) (e_B : B = 625 / 576 * (48 / 65) ^ 2)
    (e_C : C = 28561 / 14400 * (48 / 65) ^ 2) :
    ∃ x y z X Y Z r1 r2 r3 q : ℚ, x ^ 2 = A ∧ y ^ 2 = B ∧ z ^ 2 = C ∧ X = y * z ∧ Y = z * x ∧
      Z = x * y ∧ 1 - X ^ 2 = r1 ^ 2 ∧ 1 - Y ^ 2 = r2 ^ 2 ∧ 1 - Z ^ 2 = r3 ^ 2 ∧
      X * Y * Z = q ^ 2 := by
  subst e_C e_B e_A
  refine ⟨12 / 13, 10 / 13, 26 / 25, 4 / 5, 24 / 25, 120 / 169, 3 / 5, 7 / 25, 119 / 169, 48 / 65,
    ?_⟩
  norm_num

/-- **V.24** (Heath, p. 221; the squares of V.21). The given numbers and Diophantus' answer satisfy
the system of the Book table. The roots are rational. Diophantus reduces the problem to V.21 and
gives no numbers; V.21's squares solve it. -/
theorem V_24 (A B C : ℚ) (e_A : A = 16 / 9) (e_B : B = 100 / 9) (e_C : C = 4 / 25) :
    ∃ x y z r1 r2 r3 : ℚ, x ^ 2 = A ∧ y ^ 2 = B ∧ z ^ 2 = C ∧ x ^ 2 * y ^ 2 + 1 = r1 ^ 2 ∧
      y ^ 2 * z ^ 2 + 1 = r2 ^ 2 ∧ z ^ 2 * x ^ 2 + 1 = r3 ^ 2 := by
  subst e_C e_B e_A
  refine ⟨4 / 3, 10 / 3, 2 / 5, 41 / 9, 5 / 3, 17 / 15, ?_⟩
  norm_num

/-- **V.25** (Heath, p. 222; the squares of V.22). The given numbers and Diophantus' answer satisfy
the system of the Book table. The roots are rational. Diophantus reduces the problem to V.22 and
gives no numbers; V.22's squares solve it. -/
theorem V_25 (A B C : ℚ) (e_A : A = 16 / 25 * (65 / 48) ^ 2) (e_B : B = 576 / 625 * (65 / 48) ^ 2)
    (e_C : C = 14400 / 28561 * (65 / 48) ^ 2) :
    ∃ x y z r1 r2 r3 : ℚ, x ^ 2 = A ∧ y ^ 2 = B ∧ z ^ 2 = C ∧ x ^ 2 * y ^ 2 - 1 = r1 ^ 2 ∧
      y ^ 2 * z ^ 2 - 1 = r2 ^ 2 ∧ z ^ 2 * x ^ 2 - 1 = r3 ^ 2 := by
  subst e_C e_B e_A
  refine ⟨13 / 12, 13 / 10, 25 / 26, 119 / 120, 3 / 4, 7 / 24, ?_⟩
  norm_num

/-- **V.26** (Heath, p. 222; the squares of V.23). The given numbers and Diophantus' answer satisfy
the system of the Book table. The roots are rational. Diophantus reduces the problem to V.23 and
gives no numbers; V.23's squares solve it. -/
theorem V_26 (A B C : ℚ) (e_A : A = 25 / 16 * (48 / 65) ^ 2) (e_B : B = 625 / 576 * (48 / 65) ^ 2)
    (e_C : C = 28561 / 14400 * (48 / 65) ^ 2) :
    ∃ x y z r1 r2 r3 : ℚ, x ^ 2 = A ∧ y ^ 2 = B ∧ z ^ 2 = C ∧ 1 - x ^ 2 * y ^ 2 = r1 ^ 2 ∧
      1 - y ^ 2 * z ^ 2 = r2 ^ 2 ∧ 1 - z ^ 2 * x ^ 2 = r3 ^ 2 := by
  subst e_C e_B e_A
  refine ⟨12 / 13, 10 / 13, 26 / 25, 119 / 169, 3 / 5, 7 / 25, ?_⟩
  norm_num

/-- **V.27** (Heath, p. 223). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. The squares 9, (1 1/2 / x - 4x)^2, (2/x - 3x)^2 with x = 5/6,
that is 9, 529/225, 1/100 (as in Heath's note). -/
theorem V_27 (a x y z : ℚ) (e_a : a = 15) (e_x : x = 3) (e_y : y = 3 / 2 / (5 / 6) - 4 * (5 / 6))
    (e_z : z = 2 / (5 / 6) - 3 * (5 / 6)) :
    ∃ u v w : ℚ, x ^ 2 + y ^ 2 + a = u ^ 2 ∧ y ^ 2 + z ^ 2 + a = v ^ 2 ∧
      z ^ 2 + x ^ 2 + a = w ^ 2 := by
  subst e_z e_y e_x e_a
  refine ⟨77 / 15, 25 / 6, 49 / 10, ?_⟩
  norm_num

/-- **V.28** (Heath, p. 223). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. The squares 25, (1 1/2 x - 2/x)^2, (2x - 1 1/2 / x)^2 with x =
2, that is 25, 4, 169/16. -/
theorem V_28 (a x y z : ℚ) (e_a : a = 13) (e_x : x = 5) (e_y : y = 3 / 2 * 2 - 2 / 2)
    (e_z : z = 2 * 2 - 3 / 2 / 2) :
    ∃ u v w : ℚ, x ^ 2 + y ^ 2 - a = u ^ 2 ∧ y ^ 2 + z ^ 2 - a = v ^ 2 ∧
      z ^ 2 + x ^ 2 - a = w ^ 2 := by
  subst e_z e_y e_x e_a
  refine ⟨4, 5 / 4, 19 / 4, ?_⟩
  norm_num

/-- **V.29** (Heath, p. 224). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. The squares 144/25, 9, 16. -/
theorem V_29 (x y z : ℚ) (e_x : x = 12 / 5) (e_y : y = 3) (e_z : z = 4) :
    ∃ w : ℚ, w ^ 2 = x ^ 4 + y ^ 4 + z ^ 4 := by
  subst e_z e_y e_x
  refine ⟨481 / 25, ?_⟩
  norm_num

/-- **V.30** (Heath, p. 225). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. 59/12 measures at 8 drachmas and 79/12 at 5; the total n = 11
1/2, the price m^2 = 72 1/4. -/
theorem V_30 (x y : ℚ) (e_x : x = 59 / 12) (e_y : y = 79 / 12) :
    ∃ n m : ℚ, x + y = n ∧ 8 * x + 5 * y = m ^ 2 ∧ m ^ 2 + 60 = n ^ 2 ∧ x > 0 ∧ y > 0 := by
  subst e_y e_x
  refine ⟨23 / 2, 17 / 2, ?_⟩
  norm_num

/-- **VI.1** (Heath, p. 226). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. The triangle (40, 96, 104): h - p = 64, h - b = 8. -/
theorem VI_1 (p b h t k : ℚ) (e_p : p = 40) (e_b : b = 96) (e_h : h = 104) (e_t : t = (h + p) / b)
    (e_k : k = b / (2 * t)) :
    ∃ c1 c2 : ℚ, p ^ 2 + b ^ 2 = h ^ 2 ∧ 2 * k = c1 ^ 3 ∧ k * (t - 1) ^ 2 = c2 ^ 3 := by
  subst e_k e_t e_h e_b e_p
  refine ⟨4, 2, ?_⟩
  norm_num

/-- **VI.2** (Heath, p. 226). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. The triangle (135/64, 5 1/2, 377/64), or, multiplied by 64,
(135, 352, 377). -/
theorem VI_2 (p b h t k : ℚ) (e_p : p = 135 / 64) (e_b : b = 11 / 2) (e_h : h = 377 / 64)
    (e_t : t = (h + p) / b) (e_k : k = b / (2 * t)) :
    ∃ c1 c2 : ℚ, p ^ 2 + b ^ 2 = h ^ 2 ∧ 2 * k * t ^ 2 = c1 ^ 3 ∧ k * (t + 1) ^ 2 = c2 ^ 3 := by
  subst e_k e_t e_h e_b e_p
  refine ⟨2, 9 / 4, ?_⟩
  norm_num

/-- **VI.3** (Heath, p. 227). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. The triangle in Heath's bracket; Diophantus stops at 'we have
the solution'. -/
theorem VI_3 (a p b h A : ℚ) (e_a : a = 5) (e_p : p = 331151 / 31800) (e_b : b = 48 / 53)
    (e_h : h = 332401 / 31800) (e_A : A = p * b / 2) :
    ∃ u : ℚ, p ^ 2 + b ^ 2 = h ^ 2 ∧ u ^ 2 = A + a ∧ p * b + 2 * a = 2 * u ^ 2 := by
  subst e_A e_h e_b e_p e_a
  refine ⟨826 / 265, ?_⟩
  norm_num

/-- **VI.4** (Heath, p. 228). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. The triangle in Heath's bracket; Diophantus: 'the solution is
obvious'. -/
theorem VI_4 (a p b h A : ℚ) (e_a : a = 6) (e_p : p = 4015 / 504) (e_b : b = 16 / 7)
    (e_h : h = 4177 / 504) (e_A : A = p * b / 2) :
    ∃ u : ℚ, p ^ 2 + b ^ 2 = h ^ 2 ∧ u ^ 2 = A - a ∧ p * b - 2 * a = 2 * u ^ 2 := by
  subst e_A e_h e_b e_p e_a
  refine ⟨37 / 21, ?_⟩
  norm_num

/-- **VI.5** (Heath, p. 228). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. The triangle in Heath's bracket; Diophantus: 'the rest is
obvious'. -/
theorem VI_5 (a p b h A : ℚ) (e_a : a = 10) (e_p : p = 40959999 / 825600) (e_b : b = 2 / 129)
    (e_h : h = 40960001 / 825600) (e_A : A = p * b / 2) :
    ∃ u : ℚ, p ^ 2 + b ^ 2 = h ^ 2 ∧ u ^ 2 = a - A ∧ 2 * a - p * b = 2 * u ^ 2 := by
  subst e_A e_h e_b e_p e_a
  refine ⟨10667 / 3440, ?_⟩
  norm_num

/-- **VI.6** (Heath, p. 229). The given numbers and Diophantus' answer satisfy the system of the
Book table. The triangle (6, 7/4, 25/4); p is the perpendicular 7/4 that is added. -/
theorem VI_6 (a p b h t k : ℚ) (e_a : a = 7) (e_p : p = 7 / 4) (e_b : b = 6) (e_h : h = 25 / 4)
    (e_t : t = (h + p) / b) (e_k : k = b / (2 * t)) :
    p ^ 2 + b ^ 2 = h ^ 2 ∧ k ^ 2 * t * (t ^ 2 - 1) + k * (t ^ 2 - 1) = a := by
  subst e_k e_t e_h e_b e_p e_a
  norm_num

/-- **VI.7** (Heath, p. 229). The given numbers and Diophantus' answer satisfy the system of the
Book table. The triangle (7x, 24x, 25x) with x = 1/3. -/
theorem VI_7 (a p b h A : ℚ) (e_a : a = 7) (e_p : p = 7 / 3) (e_b : b = 8) (e_h : h = 25 / 3)
    (e_A : A = p * b / 2) :
    p ^ 2 + b ^ 2 = h ^ 2 ∧ A - p = a := by
  subst e_A e_h e_b e_p e_a
  norm_num

/-- **VI.8** (Heath, p. 230). The given numbers and Diophantus' answer satisfy the system of the
Book table. The triangle (45x, 28x, 53x) with x = 1/18 (Heath's bracket). -/
theorem VI_8 (a p b h A : ℚ) (e_a : a = 6) (e_p : p = 45 / 18) (e_b : b = 28 / 18)
    (e_h : h = 53 / 18) (e_A : A = p * b / 2) :
    p ^ 2 + b ^ 2 = h ^ 2 ∧ A + p + b = a := by
  subst e_A e_h e_b e_p e_a
  norm_num

/-- **VI.9** (Heath, p. 230). The given numbers and Diophantus' answer satisfy the system of the
Book table. The triangle (28x, 45x, 53x) with x = 6/35. -/
theorem VI_9 (a p b h A : ℚ) (e_a : a = 6) (e_p : p = 28 * 6 / 35) (e_b : b = 45 * 6 / 35)
    (e_h : h = 53 * 6 / 35) (e_A : A = p * b / 2) :
    p ^ 2 + b ^ 2 = h ^ 2 ∧ A - p - b = a := by
  subst e_A e_h e_b e_p e_a
  norm_num

/-- **VI.10** (Heath, p. 231). The given numbers and Diophantus' answer satisfy the system of the
Book table. The triangle (28x, 45x, 53x) with x = 4/105; p is the perpendicular 28x that is added.
-/
theorem VI_10 (a p b h A : ℚ) (e_a : a = 4) (e_p : p = 28 * 4 / 105) (e_b : b = 45 * 4 / 105)
    (e_h : h = 53 * 4 / 105) (e_A : A = p * b / 2) :
    p ^ 2 + b ^ 2 = h ^ 2 ∧ A + h + p = a := by
  subst e_A e_h e_b e_p e_a
  norm_num

/-- **VI.11** (Heath, p. 231). The given numbers and Diophantus' answer satisfy the system of the
Book table. The triangle (28x, 45x, 53x) with x = 1/6; p is the perpendicular 28x. -/
theorem VI_11 (a p b h A : ℚ) (e_a : a = 4) (e_p : p = 28 / 6) (e_b : b = 45 / 6) (e_h : h = 53 / 6)
    (e_A : A = p * b / 2) :
    p ^ 2 + b ^ 2 = h ^ 2 ∧ A - h - p = a := by
  subst e_A e_h e_b e_p e_a
  norm_num

/-- **Lem. I VI.12** (Heath, p. 232). The given numbers and Diophantus' answer satisfy the system of
the Book table. The roots are rational. The triangle formed from 1, 2: (3, 4, 5), with b the greater
perpendicular. -/
theorem Lem_I_VI_12 (p b h A : ℚ) (e_p : p = 3) (e_b : b = 4) (e_h : h = 5) (e_A : A = p * b / 2) :
    ∃ q1 q2 q3 : ℚ, p ^ 2 + b ^ 2 = h ^ 2 ∧ b - p = q1 ^ 2 ∧ b = q2 ^ 2 ∧ A + p = q3 ^ 2 := by
  subst e_A e_h e_b e_p
  refine ⟨1, 2, 3, ?_⟩
  norm_num

/-- **Lem. II VI.12** (Heath, p. 233). The given numbers and Diophantus' answer satisfy the system
of the Book table. The roots are rational. Given 3, 6 (sum 9, a square), the square 25: 3*25 + 6 =
81. -/
theorem Lem_II_VI_12 (a b x : ℚ) (e_a : a = 3) (e_b : b = 6) (e_x : x = 5) :
    ∃ q y : ℚ, a + b = q ^ 2 ∧ a * x ^ 2 + b = y ^ 2 := by
  subst e_x e_b e_a
  refine ⟨3, 9, ?_⟩
  norm_num

/-- **VI.12** (Heath, p. 235). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem VI_12 (p b h A : ℚ) (e_p : p = 12 / 19) (e_b : b = 16 / 19) (e_h : h = 20 / 19)
    (e_A : A = p * b / 2) :
    ∃ u v : ℚ, p ^ 2 + b ^ 2 = h ^ 2 ∧ u ^ 2 = A + p ∧ v ^ 2 = A + b ∧ p * b + 2 * p = 2 * u ^ 2 ∧
      p * b + 2 * b = 2 * v ^ 2 := by
  subst e_A e_h e_b e_p
  refine ⟨18 / 19, 20 / 19, ?_⟩
  norm_num

/-- **VI.13** (Heath, p. 236). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem VI_13 (p b h A : ℚ) (e_p : p = 12 / 5) (e_b : b = 16 / 5) (e_h : h = 4)
    (e_A : A = p * b / 2) :
    ∃ u v : ℚ, p ^ 2 + b ^ 2 = h ^ 2 ∧ A - p = u ^ 2 ∧ A - b = v ^ 2 := by
  subst e_A e_h e_b e_p
  refine ⟨6 / 5, 4 / 5, ?_⟩
  norm_num

/-- **VI.14** (Heath, p. 238). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. The triangle (8x, 15x, 17x) with x = 1/3; p is the perpendicular
8x. -/
theorem VI_14 (p b h A : ℚ) (e_p : p = 8 / 3) (e_b : b = 5) (e_h : h = 17 / 3)
    (e_A : A = p * b / 2) :
    ∃ u v : ℚ, p ^ 2 + b ^ 2 = h ^ 2 ∧ A - h = u ^ 2 ∧ A - p = v ^ 2 := by
  subst e_A e_h e_b e_p
  refine ⟨1, 2, ?_⟩
  norm_num

/-- **Lem. VI.15** (Heath, p. 238). The given numbers and Diophantus' answer satisfy the system of
the Book table. The roots are rational. Given 3, 11 and the side 5 (3*25 - 11 = 64), the larger side
67: 3*4489 - 11 = 116^2. -/
theorem Lem_VI_15 (a b x : ℚ) (e_a : a = 3) (e_b : b = 11) (e_x : x = 67) :
    ∃ r y : ℚ, a * 5 ^ 2 - b = r ^ 2 ∧ x > 5 ∧ a * x ^ 2 - b = y ^ 2 := by
  subst e_x e_b e_a
  refine ⟨8, 116, ?_⟩
  norm_num

/-- **VI.15** (Heath, p. 239). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. The triangle (8x, 15x, 17x) with x = 1/77; p is the
perpendicular 8x. -/
theorem VI_15 (p b h A : ℚ) (e_p : p = 8 / 77) (e_b : b = 15 / 77) (e_h : h = 17 / 77)
    (e_A : A = p * b / 2) :
    ∃ u v : ℚ, p ^ 2 + b ^ 2 = h ^ 2 ∧ A + h = u ^ 2 ∧ A + p = v ^ 2 := by
  subst e_A e_h e_b e_p
  refine ⟨37 / 77, 26 / 77, ?_⟩
  norm_num

/-- **VI.16** (Heath, p. 241). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. The triangle (28, 96, 100) with bisector d = 35 of the angle
between p and h; e = 21 is the segment of b next to the right angle. -/
theorem VI_16 (p b h d : ℚ) (e_p : p = 28) (e_b : b = 96) (e_h : h = 100) (e_d : d = 35) :
    ∃ e : ℚ, p ^ 2 + b ^ 2 = h ^ 2 ∧ e = b * p / (p + h) ∧ p ^ 2 + e ^ 2 = d ^ 2 := by
  subst e_d e_h e_b e_p
  refine ⟨21, ?_⟩
  norm_num

/-- **VI.17** (Heath, p. 242). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. Area x = 621/50, perpendiculars 2 and x, hypotenuse 25 - x. -/
theorem VI_17 (p b h A P : ℚ) (e_p : p = 2) (e_b : b = 621 / 50) (e_h : h = 629 / 50)
    (e_A : A = p * b / 2) (e_P : P = p + b + h) :
    ∃ u c : ℚ, p ^ 2 + b ^ 2 = h ^ 2 ∧ A + h = u ^ 2 ∧ P = c ^ 3 := by
  subst e_P e_A e_h e_b e_p
  refine ⟨5, 3, ?_⟩
  norm_num

/-- **VI.18** (Heath, p. 242). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. The triangle in Heath's bracket. -/
theorem VI_18 (p b h A P : ℚ) (e_p : p = 2) (e_b : b = 24121185 / 628864)
    (e_h : h = 24153953 / 628864) (e_A : A = p * b / 2) (e_P : P = p + b + h) :
    ∃ c u : ℚ, p ^ 2 + b ^ 2 = h ^ 2 ∧ A + h = c ^ 3 ∧ P = u ^ 2 := by
  subst e_P e_A e_h e_b e_p
  refine ⟨17 / 4, 71 / 8, ?_⟩
  norm_num

/-- **VI.19** (Heath, p. 243). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem VI_19 (p b h A P : ℚ) (e_p : p = 8 / 5) (e_b : b = 15 / 5) (e_h : h = 17 / 5)
    (e_A : A = p * b / 2) (e_P : P = p + b + h) :
    ∃ u c : ℚ, p ^ 2 + b ^ 2 = h ^ 2 ∧ A + p = u ^ 2 ∧ P = c ^ 3 := by
  subst e_P e_A e_h e_b e_p
  refine ⟨2, 2, ?_⟩
  norm_num

/-- **VI.20** (Heath, p. 243). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. -/
theorem VI_20 (p b h A P : ℚ) (e_p : p = 16 / 9) (e_b : b = 63 / 9) (e_h : h = 65 / 9)
    (e_A : A = p * b / 2) (e_P : P = p + b + h) :
    ∃ c u : ℚ, p ^ 2 + b ^ 2 = h ^ 2 ∧ A + p = c ^ 3 ∧ P = u ^ 2 := by
  subst e_P e_A e_h e_b e_p
  refine ⟨2, 4, ?_⟩
  norm_num

/-- **VI.21** (Heath, p. 244). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. The triangle in Heath's bracket (x = 512/217). -/
theorem VI_21 (p b h A P : ℚ) (e_p : p = 1024 / 217) (e_b : b = 215055 / 47089)
    (e_h : h = 309233 / 47089) (e_A : A = p * b / 2) (e_P : P = p + b + h) :
    ∃ u c : ℚ, p ^ 2 + b ^ 2 = h ^ 2 ∧ P = u ^ 2 ∧ P + A = c ^ 3 := by
  subst e_P e_A e_h e_b e_p
  refine ⟨864 / 217, 648 / 217, ?_⟩
  norm_num

/-- **VI.22** (Heath, p. 245). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. The triangle in Heath's bracket (Diophantus finds the area m =
39424/225). -/
theorem VI_22 (p b h A P : ℚ) (e_p : p = 448 / 25) (e_b : b = 176 / 9) (e_h : h = 5968 / 225)
    (e_A : A = p * b / 2) (e_P : P = p + b + h) :
    ∃ c u : ℚ, p ^ 2 + b ^ 2 = h ^ 2 ∧ P = c ^ 3 ∧ P + A = u ^ 2 := by
  subst e_P e_A e_h e_b e_p
  refine ⟨4, 232 / 15, ?_⟩
  norm_num

/-- **VI.23** (Heath, p. 246). The given numbers and Diophantus' answer satisfy the system of the
Book table. The triangle in Heath's bracket (x = 3/4); u = x^2 and c = x. -/
theorem VI_23 (p b h u c : ℚ) (e_p : p = 3 / 4) (e_b : b = 9 / 16) (e_h : h = 15 / 16)
    (e_u : u = 9 / 16) (e_c : c = 3 / 4) :
    p ^ 2 + b ^ 2 = h ^ 2 ∧ h ^ 2 = u ^ 2 + u ∧ h ^ 2 / p = c ^ 3 + c := by
  subst e_c e_u e_h e_b e_p
  norm_num

/-- **VI.24** (Heath, p. 246). The given numbers and Diophantus' answer satisfy the system of the
Book table. The roots are rational. The triangle (6, 8, 10): 8 = 2^3, 6 = 2^3 - 2, 10 = 2^3 + 2. -/
theorem VI_24 (p b h v w : ℚ) (e_p : p = 8) (e_b : b = 6) (e_h : h = 10) (e_v : v = 2)
    (e_w : w = 2) :
    ∃ u : ℚ, p ^ 2 + b ^ 2 = h ^ 2 ∧ p = u ^ 3 ∧ b = v ^ 3 - v ∧ h = w ^ 3 + w ∧
      u ^ 6 + (v ^ 3 - v) ^ 2 = (w ^ 3 + w) ^ 2 := by
  subst e_w e_v e_h e_b e_p
  refine ⟨2, ?_⟩
  norm_num

end Arithmetica.Solutions
