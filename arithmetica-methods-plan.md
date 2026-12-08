# Plan: which rational points do Diophantus' solutions give?

Working plan for `arithmetica-methods.typ` (with `arithmetica-methods.gp`). The note extends the preprint
*Diophantus revisited* (R. Pannekoek, arXiv:1509.06138) from its six problems (II.20, II.31, III.17, IV.18, IV.32,
V.29) to the other problems of the *Arithmetica*, starting with those whose geometry needed an argument in
`arithmetica-inventory.typ`.

## Question

For a problem with variety X: which rational points of X does Diophantus' own construction give? The
construction is read as a rational map φ from a parameter space to X, by the two rules of the preprint:

1. at each seemingly arbitrary choice, substitute a general parameter;
2. at each choice subject to a condition alluded to in the text, substitute the generic solution of that
   condition, in the generality in which the *Arithmetica* itself can solve it.

## Conventions

**All conventions are provisional working tools.** The goal is to understand Diophantus' arguments in
terms of modern algebraic geometry. The two rules, the levels below, the outcome classes, and even the
assumption that each construction amounts to a rational map from an affine space to X serve that goal.
They are not canon: revise them whenever a problem calls for it, and say so in the note.


- **Given numbers are parameters** (decided by the author). Diophantus means each problem in general, and picks values only for
  ease of exposition (his notation allows one unknown at a time). So X is a family X_a, and conditions on a
  are recorded.
- **Faithfulness.** The *Arithmetica* is a textbook: applying Diophantus' own ideas where he does not tell
  us to is faithful; our own creativity is not. Which interpretations count is **not decided** (see the open
  questions), so each problem is read at up to four levels (a provisional classification) and the
  outcome is reported per level:
  - **L** (literal): his steps in general form; a number is a parameter if his later steps work for every
    value of it; stated conditions are solved generically; other numbers keep his values.
  - **R** (implicit): also rule 2 for conditions his steps need but the text does not state.
  - **T** (transferred): a step may be replaced by one of his own methods from another problem (cited).
  - **M** (modern): anything beyond the *Arithmetica* (group law on elliptic curves, Fermat's iteration).
    Reported separately, never credited to Diophantus.
- **Outcomes** (per level): birational; degree n > 1; subvariety (a curve, ...); failure. "Dense via a
  section" is *not* an outcome: multiples of a point on an elliptic curve are level M.
- **Families** (part of the apparatus by the author's decision, 2026-12-08: the central idea of the note, stated
  in the introduction and in §1.1 "Problems in families", and read in the section of each problem). A problem is read as a
  member of a family 𝒳 → B on which the construction becomes a section:
  - **(F1)** the given numbers vary;
  - **(F2)** a series: consecutive problems that Diophantus states as variations of one another (a sign
    changed, a term added, "as before"), or that a commentator in Heath extends (Fermat after VI.7). The
    varying coefficients become parameters. Take the smallest natural family containing all members, and
    name the commentator who suggested a member.

  Rules:
  - The family is ours and is never credited to Diophantus. The section is built from his steps, at a stated
    level.
  - A construction valid for every member is a section, which refines the outcome. One that needs a base
    change or a subvariety of B is the family form of "failure".
  - Members are compared by asking whether their solutions are restrictions of one section.
  - Analysis is not construction. Fibre types, Mordell-Weil groups, heights and specializations are modern
    analysis, not level M. Level M is only for constructing further points (e.g. multiples).

## Workflow per problem

1. Read the solution in Heath (`sources/`, two OCR scans); check Tannery's Greek where a reading depends on
   the wording. Cite Heath's page.
2. Mark every choice: free (rule 1), stated condition (rule 2), implicit condition (level R), transfer
   (level T, with the source problem).
3. Write φ down; check in `arithmetica-methods.gp`: φ lands on X; rank of the Jacobian (dominance); an inverse
   (birational) or the exact degree (all preimages of the generic point, over the function field);
   Diophantus' own numbers at his parameter values.
4. Interpret geometrically (conic bundle, fibration, base change, ...) and compare with the geometry of X.
5. Families: read the construction on (F1), and on (F2) if the problem belongs to a series. Is it a section?
   Do the members' solutions come from one section? Where does it fail, and where does positivity fail?
6. Write the section in the note, and the row in the batch summary.

## Batches

Status: ✓ done, ◐ in progress, ☐ to do. "(pre)" = in the preprint, used as a calibration.

### Batch 1: quartic del Pezzo surfaces ✓

| Problem | Status | Level L | Level R | Level T |
|---|---|---|---|---|
| II.20 (pre) | ✓ | birational | | |
| II.21 | ✓ | a conic | three conics, one positive | birational (method of II.20) |
| II.22, II.23 | ✓ | birational | | |
| II.24, II.25 | ✓ | birational | | |
| II.30 | ✓ | birational | | |
| IV.13 | ✓ | birational | | |
| IV.32 (pre) | ✓ | degree 2 | | |
| VI.3, VI.4, VI.5 | ✓ | a curve (only for a in one square class) | degree 4 | |

### Batch 2: K3 surfaces ✓

A K3 surface is not unirational, so every outcome is a curve or points.

| Problem | Status | Levels L and R |
|---|---|---|
| III.14 (smooth; the second number 4x + 4 is forced) | ✓ | a rational curve |
| III.17 (pre), III.18 | ✓ | a rational curve (for III.17 a section of an elliptic fibration) |
| IV.18 (pre) | ✓ | a rational curve |
| IV.26, IV.27, IV.28 | ✓ | a rational curve |
| V.1, V.2 | ✓ | a rational curve |
| VI.19, VI.22 | ✓ | a rational curve |
| VI.17 | ✓ | a single point (s² + 2 = c³ has rank 1, Diophantus finds only (5, 3)) |

Not yet examined: level T for VI.17 (another method of the *Arithmetica* for s² + 2 = c³?); level-M facts
beyond III.17 (infinite order of the sections).

### Batch 3: other surfaces ✓

| Problem | Status | Level L | Level T |
|---|---|---|---|
| II.31 (pre) | | birational | |
| V.29 (pre, dP2) | | a rational curve | |
| Lemma I to VI.12 (elliptic ruled) | ✓ | a rational curve (one fibre of the ruling) | |
| VI.12, VI.13 (rational, Ẽ7) | ✓ | a rational curve | |
| VI.14 (rational, Ẽ7) | ✓ | a rational curve | degree 2 (Lemma to VI.15) |
| VI.15 (rational, Ẽ7) | ✓ | degree 2 | |
| VI.18 (κ = 1) | ✓ | a single point (one tangent step on s² = c³ + 2) | |
| VI.20, VI.21, VI.23 (κ = 1) | ✓ | a rational curve | |
| VI.24 (general type) | ✓ | a rational curve (v = w) | |

Level R gives the same as L here. VI.14, VI.15 are rational over Q and VI.12, VI.13 are not (arithmetica-rationality.typ).

### Batch 4: curves ✓

IV.24 and VI.6-11 are curves of genus one, and IV.25 is a rational curve (nodal cubic; listed here by mistake
at first). On a curve of genus one every construction gives finitely many points. With a symbolic, a point
over Q(a) is a section of the family X_a.

| Problem | Status | Level L | Level R |
|---|---|---|---|
| IV.24 | ✓ | a single point: P_D = -2T, the tangent at a degenerate point (positive for a > 2) | three points (n³ = n), only Diophantus' positive |
| IV.25 (rational) | ✓ | birational (Diophantus' own m, m + 1; the projection from the node) | |
| VI.6, VI.7 | ✓ | a single point: P_D = -2T on Y² = X³ + X² − a²X (positive for a > 1); VI.7 = the other root, -P_D | |
| VI.8, VI.9 | ✓ | a single point: P_D = 2T on Y² = (X − 1)(X² − (a + 1)²) (positive for a > 1) | |
| VI.10, VI.11 | ✓ | a single point: P_D = -2T + T' on Y² = X³ − a²X + a² (positive for a² + a > 4) | three shapes (signs; base point t = -1), one positive at a = 4 |

The answer to the batch's question: in all genus-one problems, P_D lies in the subgroup generated by the
degenerate points (a zero side, or at infinity), and it has infinite order. That is exact at Diophantus' a
(ellorder), and so it holds over Q(a). Its multiples are level M.

**The families** (after the user's question whether varying the problem turns P_D into a section): with a
varying, each genus-one problem is a rational elliptic surface, and the degenerate sections generate its whole
Mordell-Weil group (IV.24: A2*; VI.6: <1/4> + Z/2; VI.8: <1/2> + (Z/2)^2; VI.10: A2*(1/2)). The series VI.6-11
is one family, area + λ leg1 + μ leg2 + ν h = a, over a three-dimensional base. One section R (Diophantus'
VI.10 step at the degenerate solution leg1 = 0) restricts to his solutions of VI.6, VI.8 and VI.10. Fermat's
third case (leg - area = a, Heath pp. 229-230, checked on the page image) is VI.7 at a = -b: there R has
negative sides, and positive solutions first appear at 2-4 P_D + T2 (level M). Open: the Mordell-Weil group of
the whole family; IV.24 has no such series in the text.

Not examined: level T, i.e. the other
standard substitutions of the *Arithmetica* for a quartic with square end coefficients (they would give
further isolated points).

### Batch 5: threefolds and fourfolds ✓

Regrouped by the inventory's geometry (the first grouping was loose): 5a rational threefolds (including the Fano
threefolds of degree 8) and the rational fourfold III.19; 5b the cubic threefolds V.15-17; 5c the Calabi-Yau
threefolds (IV.16, IV.17, IV.22, IV.23, V.3, V.4, V.21-26) and fourfold IV.20; 5d the Kummer threefolds (Lemma II to
V.7, V.7, V.8) and the general-type threefolds V.5, V.6.

5a ✓ (note §6):

| Problem | Level L | Levels R, T | Family |
|---|---|---|---|
| II.32 / II.33 | birational / a curve | II.33 T: birational | one construction (Φ_ε), II.33 at L a slice |
| II.34, II.35 | birational | | one construction |
| III.1 | a surface | T (II.9 twice): birational, so **III.1 is rational over Q** (inventory: Q(i)) | in the II.34/35 series |
| III.2, III.3, III.4 | birational | | one construction (with a twist) |
| III.10, III.11 | degree 4 | T: birational (regular third number of IV.19, V.3) | one construction on (F1) |
| III.12 | a surface | | |
| III.13 | a single point | R: a curve | |
| III.15 | a curve (1st method), degree 2 (2nd) | T: birational | 2nd method = III.16's: one construction |
| III.16 | degree 2 | T: birational | |
| IV.19 | a surface (regular triples) | | |
| III.19 (4-fold) | birational | | |
| IV.6 | birational | | |
| IV.7 | a surface (c = x) | | |
| IV.38 | a surface | R: degree 4 | |
| V.27, V.28 | a curve | R: a surface | one construction on (F1) |

5b ✓ (cubic threefolds, note §6.12):

| Problem | Level L | Level R | Family |
|---|---|---|---|
| V.15, V.17 | a surface | degree 2 (a smooth cubic threefold is not rational, so 2 is minimal) | one construction |
| V.16 | a single point (Porism: 4³ − 3³ = (40/91)³ + (303/91)³) | | = V.17 with u ↦ −u; positivity forces the Porism |

5c ✓ (Calabi-Yau, note §6.13):

| Problem | Level L | Level R | Family |
|---|---|---|---|
| IV.16, IV.17 | a curve (two constant terms cancel: only the last square free) | | one construction |
| IV.20 (4-fold) | a surface ({x, k²x+2k, ...}, consecutive k) | | |
| IV.22 | a curve | a surface | |
| IV.23 | a surface | | ≅ IV.22, different construction |
| V.3, V.4 | a curve (Porism + regular third) | | one construction on (F1) |
| V.21, V.24 | a curve (Heath's reconstruction of "this is easy") | | same squares |
| V.22, V.25; V.23, V.26 | a single point (auxiliary step not general) | | same squares |

5d ✓ (Kummer and general type, note §6.16):

| Problem | Level L |
|---|---|
| Lemma II to V.7, V.7, V.8 | a rational curve (the one parameter of Lemma I; V.8 reproduces Tannery's 781543) |
| V.5, V.6 | a rational curve (the Porism; V.6 = the Porism's numbers plus 2) |

Diophantus' numbers for III.1, V.21-23, V.27, V.28 were read on Heath's page images (the OCR garbles them).

### Families revisited (batches 1-3) ✓

In the note: the overview table in §1.1, and a paragraph "On the family" in the section of each problem.
Each sign pair is one construction on its family, and so is VI.3-5. VI.17-22 are not.

| Series | Family | Result |
|---|---|---|
| II.20/II.21 | sign ε | one map Φ_ε (u − A, v − B); II.21 at L is the slice λ = ε; Diophantus' first step is u − A = ε in both |
| II.22/II.23 | sign ε | one map (u − A, v − B) |
| II.24/II.25 | sign ε | one map (u/(A + B), v/(A + B)) |
| VI.3, VI.4, VI.5 | (F1): area + d = u², with the triangle negated (VI.4) or one leg negated (VI.5) | one map, same parameters; at L a base change (one square class) |
| VI.12/VI.13 | sign | one map (negation) |
| VI.14/VI.15 | sign | one map: VI.15 (L) = VI.14 (T) negated; VI.14 (L) = its limit k → ∞; positivity (z² ≶ A) splits it and forces the Lemma in VI.15 |
| III.17/III.18 | sign | one map: III.18 = III.17 negated, A and B exchanged, t ↦ −1/t |
| V.1/V.2 | (F1): a ↦ −a | one map; the backtrack in V.2 is positivity on the family |
| IV.26/IV.27 | sign; translation τ(A, B) = (A + 1, B + 1) | IV.27 = τ(IV.26); IV.26's construction at ε = −1 is IV.27's discarded first attempt, positive for 1/√3 < m < 1 |
| VI.17-VI.22 | linear form L, two families (□/cube swapped) | devices tied to L (D1: h, D2: a leg, D3/D4: P); no common construction; shared devices across the swap |

## The rest of the Arithmetica (batches 6-10)

The inventory has 197 rows (Books I-VI, with the lemmas). Batches 1-5 and the preprint cover the 86 rows whose
geometry needed an argument. The other **111** are all marked "el." in the inventory: their varieties are points,
lines, conics, quadrics or other obviously rational varieties. For these, which points Diophantus gets is usually
easy, so the plan is to be quick where the answer is routine, and to let the families do the work:

- **Points** (dimension 0) become sections over the space of their given numbers (F1). The questions are where the
  section is defined (the *diorismoi*: a base change or a subvariety of the base, i.e. failure in the family sense)
  and where its numbers are positive.
- **Lines, conics, quadrics**: is the construction birational (a free parameter by rule (i) or (ii)), or does
  Diophantus fix the parameter and get a single point? A conic needs a known point; which one he uses, and
  whether his parametrization reaches all of it, is the content.
- **Series** (F2): most of these problems come in series (sign pairs, "as before"), which are read as one family
  from the start.

Write-up: one compact table per series (problem, construction in a line, free parameters, outcome at L, family /
diorismos, Comp.), and prose only for the cases that teach something. gp checks as before (`report()`); Heath's
page images wherever the OCR garbles numbers.

Batches by book, in Heath's order; the note gets sections by geometry (points; lines and conics; quadrics and other
rational varieties), each organized by series.

### Batch 6: Book I (39) ☐

I.1-39: linear and quadratic problems, points except for the "line through 0" problems I.22-25 and the conic
I.14. The point of this batch is (F1): each solution as a rational section in the given numbers, and its
*diorismoi* (I.5, I.6, I.27, I.28, I.30, ...) as the locus where it exists or is positive.

### Batch 7: Book II, the elementary part (23) ☐

II.1-19 and II.26-29: conics (II.8 "divide a square into two squares", II.9, II.10, ...), lines (II.2, II.5,
II.17), points (II.6, II.18), the conic II.19, the quadric surfaces II.14, II.15, and the rational surfaces
II.28, II.29. Series to read as families include II.14/II.15, II.26/II.27, II.28/II.29, and the opening pairs.

### Batch 8: Books III and IV, the elementary part (33) ☐

- Quadrics: III.5-9, III.20, III.21, IV.29, IV.30.
- Book IV:
  - quadratics and conics: IV.1-5, and the series IV.8-12 (conics x² ± xy + y² = 1);
  - IV.14, IV.15, IV.21, IV.31, IV.33;
  - the lemmas and problems IV.34-36 (points that are rational only under a condition: a diorismos), IV.37;
  - IV.39, IV.40.

### Batch 9: Books V and VI, the elementary part (16) ☐

- V.9-14: the series with Diophantus' own arithmetic conditions (V.9: 2a + 1 a sum of two squares; V.11:
  a != 8n + 2), quadric surfaces and a quadric threefold.
- Lemma I to V.7, V.18-20, and V.30 (the wine problem, with inequalities).
- VI.1, VI.2, Lemma II to VI.12, Lemma to VI.15, VI.16.

### Batch 10: loose ends (optional) ☐

- ✓ Rationality over Q where Diophantus gives degree 2 or 4 (done first, 2026-12-08, in the separate document
  `arithmetica-rationality.typ`): IV.32 rational iff n - 1, -(n+1) or n² - 1 is a square (not for n = 6); VI.3-5 iff
  ±a is a square (not at Diophantus' values); VI.12, VI.13 not rational; VI.14, VI.15 rational (the pencil of conics
  through (±√2 : ±i : 1)). Tool: the conic over Q(t), its residues, delta, Iskovskikh's criterion.
- Level T where it was not examined: VI.17 (another method for s² + 2 = c³), the curves of Batch 4 (other quartic
  substitutions), and the levels R/T that Batch 5 skipped.
- The Mordell-Weil group of the VI.6-11 family over its three-dimensional base.
- A systematic positivity pass over all batches.
- The Arabic books (Sesiano's edition) are not in `sources/`, and are out of scope unless the author wants them.

## Open questions (for the author)

- **Which level counts?** When Diophantus' specific value is exactly what makes his next step work (II.21,
  IV.13, VI.3-5), is the literal reading (L), its justification by an unstated condition (R), or the transfer
  of his own method from another problem (T) the faithful one? Undecided; all are reported.
- Positivity: only used where it decides between alternatives (II.21); otherwise not analyzed yet.
- ✓ Rationality over Q of the threefolds (arithmetica-rationality-threefolds.typ, 2026-12-08): III.10, III.11, III.15,
  III.16 rational over Q (Euler's / Diophantus' regular third number is a section of the conic bundle over xy + a = u²);
  IV.7 not stably rational (IV.7 ~ Σ × A¹, Σ: D² = X³ + (t²+1)², Brauer class (−1, μ(μ+2)) on its conic bundle).
  Open: unirationality of IV.7. For the methods note: III.10/11 (and III.15/16) birational at level T via IV.19/V.3.
- ✓ Stable rationality (arithmetica-stable-rationality.typ, 2026-12-08): the example y² + 3z² = x³ − 2 and the framework;
  none of the non-rational surfaces (IV.32, VI.3–5, VI.12–13, Σ) is stably or retract rational (inventory P 3.17(e)).

## Found along the way

- **III.1 is rational over Q** (Batch 5a): Diophantus' construction with II.9 used for the second number as well
  (level T) is birational over Q. The inventory claimed only Q(i); sharpened on main in 206041a (Lemma 3.2(a)).

- The preprint's formula for II.20 has a slip: the denominator is 4λ³ − 4λμ + 1, not 4λ³ − 2λμ + 1.
