import Arithmetica.Basic

/-!
# The systems of equations

Diophantus' problems as systems of polynomial equations, transcribed from the Book tables of the
inventory (§4–§9). "`X` is a square" becomes `X = u ^ 2` with a new unknown, and similarly for
cubes; `s = x + y + z` is the sum of the unknowns. Given numbers are parameters (`a`). Only the
problems used in the formalization are listed. Each system is a predicate on its unknowns, over a
commutative ring `R`; the given number comes first, then the unknowns, then the square roots.
-/

namespace Arithmetica

variable {R : Type*} [CommRing R]

/-! ## Book II -/

/-- II.20: `x² + y` and `y² + x` are squares. -/
def II20 (x y u v : R) : Prop := x ^ 2 + y = u ^ 2 ∧ y ^ 2 + x = v ^ 2

/-- II.21: `x² - y` and `y² - x` are squares. -/
def II21 (x y u v : R) : Prop := x ^ 2 - y = u ^ 2 ∧ y ^ 2 - x = v ^ 2

/-- II.22: `x² + s` and `y² + s` are squares, `s = x + y`. -/
def II22 (x y u v : R) : Prop := x ^ 2 + x + y = u ^ 2 ∧ y ^ 2 + x + y = v ^ 2

/-- II.23: `x² - s` and `y² - s` are squares, `s = x + y`. -/
def II23 (x y u v : R) : Prop := x ^ 2 - x - y = u ^ 2 ∧ y ^ 2 - x - y = v ^ 2

/-- II.24: `s² + x` and `s² + y` are squares, `s = x + y`. -/
def II24 (x y u v : R) : Prop := (x + y) ^ 2 + x = u ^ 2 ∧ (x + y) ^ 2 + y = v ^ 2

/-- II.25: `s² - x` and `s² - y` are squares, `s = x + y`. -/
def II25 (x y u v : R) : Prop := (x + y) ^ 2 - x = u ^ 2 ∧ (x + y) ^ 2 - y = v ^ 2

/-- II.32: `x² + y`, `y² + z` and `z² + x` are squares. -/
def II32 (x y z u v w : R) : Prop := x ^ 2 + y = u ^ 2 ∧ y ^ 2 + z = v ^ 2 ∧ z ^ 2 + x = w ^ 2

/-- II.33: `x² - y`, `y² - z` and `z² - x` are squares. -/
def II33 (x y z u v w : R) : Prop := x ^ 2 - y = u ^ 2 ∧ y ^ 2 - z = v ^ 2 ∧ z ^ 2 - x = w ^ 2

/-- II.34: `x² + s`, `y² + s`, `z² + s` are squares. -/
def II34 (x y z u v w : R) : Prop :=
  x ^ 2 + (x + y + z) = u ^ 2 ∧ y ^ 2 + (x + y + z) = v ^ 2 ∧ z ^ 2 + (x + y + z) = w ^ 2

/-- II.35: `x² - s`, `y² - s`, `z² - s` are squares. -/
def II35 (x y z u v w : R) : Prop :=
  x ^ 2 - (x + y + z) = u ^ 2 ∧ y ^ 2 - (x + y + z) = v ^ 2 ∧ z ^ 2 - (x + y + z) = w ^ 2

/-! ## Book III -/

/-- III.1: `s - x²`, `s - y²`, `s - z²` are squares. -/
def III1 (x y z u v w : R) : Prop :=
  (x + y + z) - x ^ 2 = u ^ 2 ∧ (x + y + z) - y ^ 2 = v ^ 2 ∧ (x + y + z) - z ^ 2 = w ^ 2

/-- III.2: `s² + x`, `s² + y`, `s² + z` are squares. -/
def III2 (x y z u v w : R) : Prop :=
  (x + y + z) ^ 2 + x = u ^ 2 ∧ (x + y + z) ^ 2 + y = v ^ 2 ∧ (x + y + z) ^ 2 + z = w ^ 2

/-- III.3: `s² - x`, `s² - y`, `s² - z` are squares. -/
def III3 (x y z u v w : R) : Prop :=
  (x + y + z) ^ 2 - x = u ^ 2 ∧ (x + y + z) ^ 2 - y = v ^ 2 ∧ (x + y + z) ^ 2 - z = w ^ 2

/-- III.4: `x - s²`, `y - s²`, `z - s²` are squares. -/
def III4 (x y z u v w : R) : Prop :=
  x - (x + y + z) ^ 2 = u ^ 2 ∧ y - (x + y + z) ^ 2 = v ^ 2 ∧ z - (x + y + z) ^ 2 = w ^ 2

/-- III.10 with given number `a` (Diophantus: `a = 12`): `xy + a`, `yz + a`, `zx + a` are
squares. III.11 is `III10 (-a)`, and IV.19 is `III10 1`. -/
def III10 (a x y z u v w : R) : Prop :=
  x * y + a = u ^ 2 ∧ y * z + a = v ^ 2 ∧ z * x + a = w ^ 2

/-- III.12: `xy + z`, `yz + x`, `zx + y` are squares. -/
def III12 (x y z u v w : R) : Prop := x * y + z = u ^ 2 ∧ y * z + x = v ^ 2 ∧ z * x + y = w ^ 2

/-- III.13: `xy - z`, `yz - x`, `zx - y` are squares. -/
def III13 (x y z u v w : R) : Prop := x * y - z = u ^ 2 ∧ y * z - x = v ^ 2 ∧ z * x - y = w ^ 2

/-- III.15: `xy + x + y`, `yz + y + z`, `zx + z + x` are squares. -/
def III15 (x y z u v w : R) : Prop :=
  x * y + x + y = u ^ 2 ∧ y * z + y + z = v ^ 2 ∧ z * x + z + x = w ^ 2

/-- III.16: `xy - x - y`, `yz - y - z`, `zx - z - x` are squares. -/
def III16 (x y z u v w : R) : Prop :=
  x * y - x - y = u ^ 2 ∧ y * z - y - z = v ^ 2 ∧ z * x - z - x = w ^ 2

/-- III.17: `xy + x + y`, `xy + x`, `xy + y` are squares. -/
def III17 (x y u v w : R) : Prop := x * y + x + y = u ^ 2 ∧ x * y + x = v ^ 2 ∧ x * y + y = w ^ 2

/-- III.18: `xy - x`, `xy - y`, `xy - x - y` are squares. -/
def III18 (x y u v w : R) : Prop := x * y - x = u ^ 2 ∧ x * y - y = v ^ 2 ∧ x * y - x - y = w ^ 2

/-- III.19: four numbers `x i` with `s² + x i` and `s² - x i` squares, `s = ∑ x i`. -/
def III19 (x u v : Fin 4 → R) : Prop :=
  ∀ i, (∑ j, x j) ^ 2 + x i = u i ^ 2 ∧ (∑ j, x j) ^ 2 - x i = v i ^ 2

/-! ## Book IV -/

/-- IV.6: `x³ + m²` is a cube and `y² + m²` a square. -/
def IV6 (x y m c d : R) : Prop := x ^ 3 + m ^ 2 = c ^ 3 ∧ y ^ 2 + m ^ 2 = d ^ 2

/-- IV.7: `x³ + m²` is a square and `y² + m²` a cube. -/
def IV7 (x y m c d : R) : Prop := x ^ 3 + m ^ 2 = d ^ 2 ∧ y ^ 2 + m ^ 2 = c ^ 3

/-- IV.16: `s` is a square, and `x² + y`, `y² + z`, `z² + x` are squares. -/
def IV16 (x y z r u v w : R) : Prop :=
  x + y + z = r ^ 2 ∧ x ^ 2 + y = u ^ 2 ∧ y ^ 2 + z = v ^ 2 ∧ z ^ 2 + x = w ^ 2

/-- IV.17: `s` is a square, and `x² - y`, `y² - z`, `z² - x` are squares. -/
def IV17 (x y z r u v w : R) : Prop :=
  x + y + z = r ^ 2 ∧ x ^ 2 - y = u ^ 2 ∧ y ^ 2 - z = v ^ 2 ∧ z ^ 2 - x = w ^ 2

/-- IV.22: `xyz + x`, `xyz + y`, `xyz + z` are squares. -/
def IV22 (x y z u v w : R) : Prop :=
  x * y * z + x = u ^ 2 ∧ x * y * z + y = v ^ 2 ∧ x * y * z + z = w ^ 2

/-- IV.23: `xyz - x`, `xyz - y`, `xyz - z` are squares. -/
def IV23 (x y z u v w : R) : Prop :=
  x * y * z - x = u ^ 2 ∧ x * y * z - y = v ^ 2 ∧ x * y * z - z = w ^ 2

/-- IV.26: `xy + x` and `xy + y` are cubes. -/
def IV26 (x y u v : R) : Prop := x * (y + 1) = u ^ 3 ∧ y * (x + 1) = v ^ 3

/-- IV.27: `xy - x` and `xy - y` are cubes. -/
def IV27 (x y u v : R) : Prop := x * (y - 1) = u ^ 3 ∧ y * (x - 1) = v ^ 3

/-- IV.32 with given number `a` (Diophantus: `a = 6`): `x + y + z = a`, and `xy + z`, `xy - z`
are squares. -/
def IV32 (a x y z u v : R) : Prop := x + y + z = a ∧ x * y + z = u ^ 2 ∧ x * y - z = v ^ 2

/-- IV.38: `s x` is a triangular number `n(n + 1)/2`, `s y` a square, `s z` a cube. The equation
is multiplied by `2`, so that it makes sense over any ring. -/
def IV38 (x y z n m k : R) : Prop :=
  2 * ((x + y + z) * x) = n * (n + 1) ∧ (x + y + z) * y = m ^ 2 ∧ (x + y + z) * z = k ^ 3

/-! ## Book V -/

/-- V.1 with given number `a` (Diophantus: `a = 12`): `x, y, z` in geometric progression, each
minus `a` a square. V.2 (each plus `a`) is `V1 (-a)`. -/
def V1 (a x y z u v w : R) : Prop :=
  x = u ^ 2 + a ∧ y = v ^ 2 + a ∧ z = w ^ 2 + a ∧ x * z = y ^ 2

/-- Lemma II to V.7: three right triangles `(pᵢ, bᵢ, hᵢ)` of equal area. -/
def LemII_V7 (p₁ b₁ h₁ p₂ b₂ h₂ p₃ b₃ h₃ : R) : Prop :=
  p₁ ^ 2 + b₁ ^ 2 = h₁ ^ 2 ∧ p₂ ^ 2 + b₂ ^ 2 = h₂ ^ 2 ∧ p₃ ^ 2 + b₃ ^ 2 = h₃ ^ 2 ∧
    p₁ * b₁ = p₂ * b₂ ∧ p₁ * b₁ = p₃ * b₃

/-- V.7: three numbers `x i` with `x i² + s` and `x i² - s` squares, `s = ∑ x i`. -/
def V7 (x u v : Fin 3 → R) : Prop :=
  ∀ i, x i ^ 2 + ∑ j, x j = u i ^ 2 ∧ x i ^ 2 - ∑ j, x j = v i ^ 2

/-- V.8: `xy ± s`, `yz ± s`, `zx ± s` are squares, `s = x + y + z` (both signs, as in the Greek
text; see the inventory). -/
def V8 (x y z u₁ u₂ u₃ v₁ v₂ v₃ : R) : Prop :=
  x * y + (x + y + z) = u₁ ^ 2 ∧ y * z + (x + y + z) = u₂ ^ 2 ∧ z * x + (x + y + z) = u₃ ^ 2 ∧
    x * y - (x + y + z) = v₁ ^ 2 ∧ y * z - (x + y + z) = v₂ ^ 2 ∧ z * x - (x + y + z) = v₃ ^ 2

/-- V.15: `s³ + x`, `s³ + y`, `s³ + z` are cubes. -/
def V15 (x y z u v w : R) : Prop :=
  (x + y + z) ^ 3 + x = u ^ 3 ∧ (x + y + z) ^ 3 + y = v ^ 3 ∧ (x + y + z) ^ 3 + z = w ^ 3

/-- V.16: `s³ - x`, `s³ - y`, `s³ - z` are cubes. -/
def V16 (x y z u v w : R) : Prop :=
  (x + y + z) ^ 3 - x = u ^ 3 ∧ (x + y + z) ^ 3 - y = v ^ 3 ∧ (x + y + z) ^ 3 - z = w ^ 3

/-- V.17: `x - s³`, `y - s³`, `z - s³` are cubes. -/
def V17 (x y z u v w : R) : Prop :=
  x - (x + y + z) ^ 3 = u ^ 3 ∧ y - (x + y + z) ^ 3 = v ^ 3 ∧ z - (x + y + z) ^ 3 = w ^ 3

/-- V.21: three squares `x², y², z²` such that their product plus each is a square. -/
def V21 (x y z u v w : R) : Prop :=
  x ^ 2 * y ^ 2 * z ^ 2 + x ^ 2 = u ^ 2 ∧ x ^ 2 * y ^ 2 * z ^ 2 + y ^ 2 = v ^ 2 ∧
    x ^ 2 * y ^ 2 * z ^ 2 + z ^ 2 = w ^ 2

/-- V.22: three squares such that their product minus each is a square. -/
def V22 (x y z u v w : R) : Prop :=
  x ^ 2 * y ^ 2 * z ^ 2 - x ^ 2 = u ^ 2 ∧ x ^ 2 * y ^ 2 * z ^ 2 - y ^ 2 = v ^ 2 ∧
    x ^ 2 * y ^ 2 * z ^ 2 - z ^ 2 = w ^ 2

/-- V.23: three squares such that each minus their product is a square. -/
def V23 (x y z u v w : R) : Prop :=
  x ^ 2 - x ^ 2 * y ^ 2 * z ^ 2 = u ^ 2 ∧ y ^ 2 - x ^ 2 * y ^ 2 * z ^ 2 = v ^ 2 ∧
    z ^ 2 - x ^ 2 * y ^ 2 * z ^ 2 = w ^ 2

/-- V.24: three squares such that the product of any two plus 1 is a square. -/
def V24 (x y z u v w : R) : Prop :=
  x ^ 2 * y ^ 2 + 1 = u ^ 2 ∧ y ^ 2 * z ^ 2 + 1 = v ^ 2 ∧ z ^ 2 * x ^ 2 + 1 = w ^ 2

/-- V.25: three squares such that the product of any two minus 1 is a square. -/
def V25 (x y z u v w : R) : Prop :=
  x ^ 2 * y ^ 2 - 1 = u ^ 2 ∧ y ^ 2 * z ^ 2 - 1 = v ^ 2 ∧ z ^ 2 * x ^ 2 - 1 = w ^ 2

/-- V.26: three squares such that 1 minus the product of any two is a square. -/
def V26 (x y z u v w : R) : Prop :=
  1 - x ^ 2 * y ^ 2 = u ^ 2 ∧ 1 - y ^ 2 * z ^ 2 = v ^ 2 ∧ 1 - z ^ 2 * x ^ 2 = w ^ 2

/-- V.27 with given number `a` (Diophantus: `a = 15`): `x² + y² + a`, `y² + z² + a`,
`z² + x² + a` are squares. V.28 (minus `a`) is `V27 (-a)`. -/
def V27 (a x y z u v w : R) : Prop :=
  x ^ 2 + y ^ 2 + a = u ^ 2 ∧ y ^ 2 + z ^ 2 + a = v ^ 2 ∧ z ^ 2 + x ^ 2 + a = w ^ 2

/-! ## Book VI

A right triangle has legs `p`, `b` and hypotenuse `h`, so `p² + b² = h²`, and area `A = pb/2`.
Conditions on `A` are multiplied by `2`. -/

/-- VI.3 with given number `a` (Diophantus: `a = 5`): `A + a` is a square. VI.4 (`A - a`) is
`VI3 (-a)`. -/
def VI3 (a p b h u : R) : Prop := p ^ 2 + b ^ 2 = h ^ 2 ∧ p * b + 2 * a = 2 * u ^ 2

/-- VI.5 with given number `a` (Diophantus: `a = 10`): `a - A` is a square. -/
def VI5 (a p b h u : R) : Prop := p ^ 2 + b ^ 2 = h ^ 2 ∧ 2 * a - p * b = 2 * u ^ 2

/-- Lemma I to VI.12: a right triangle with `b - p`, `b` and `A + p` squares (`A = pb/2`). -/
def LemI_VI12 (p b h α β γ : R) : Prop :=
  p ^ 2 + b ^ 2 = h ^ 2 ∧ b - p = α ^ 2 ∧ b = β ^ 2 ∧ p * b + 2 * p = 2 * γ ^ 2

/-- VI.12: `A + p` and `A + b` are squares. -/
def VI12 (p b h u v : R) : Prop :=
  p ^ 2 + b ^ 2 = h ^ 2 ∧ p * b + 2 * p = 2 * u ^ 2 ∧ p * b + 2 * b = 2 * v ^ 2

/-- VI.13: `A - p` and `A - b` are squares. -/
def VI13 (p b h u v : R) : Prop :=
  p ^ 2 + b ^ 2 = h ^ 2 ∧ p * b - 2 * p = 2 * u ^ 2 ∧ p * b - 2 * b = 2 * v ^ 2

/-- VI.14: `A - h` and `A - p` are squares. -/
def VI14 (p b h u v : R) : Prop :=
  p ^ 2 + b ^ 2 = h ^ 2 ∧ p * b - 2 * h = 2 * u ^ 2 ∧ p * b - 2 * p = 2 * v ^ 2

/-- VI.15: `A + h` and `A + p` are squares. -/
def VI15 (p b h u v : R) : Prop :=
  p ^ 2 + b ^ 2 = h ^ 2 ∧ p * b + 2 * h = 2 * u ^ 2 ∧ p * b + 2 * p = 2 * v ^ 2

end Arithmetica
