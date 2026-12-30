# Arithmetica

The problems of Diophantus' *Arithmetica* (the six books that survive in Greek) read as algebraic
varieties: every problem written as a system of equations and classified by its algebro-geometric
type. The work continues the preprint by R. Pannekoek, *Diophantus revisited: on rational surfaces and
K3 surfaces in the "Arithmetica"* ([arXiv:1509.06138](https://arxiv.org/abs/1509.06138)).

## The note

`arithmetica-inventory.typ` (`.pdf`, references in `arithmetica-inventory.bib`): every problem of
Books I–VI as equations, with its type.
Among them are 12 quartic del Pezzo surfaces, 12 K3 surfaces, elliptic surfaces of Kodaira dimension 1
and a surface of general type in Book VI, smooth cubic threefolds (V.15–17), Calabi–Yau threefolds
(V.3–4, V.21–26, IV.16–17, IV.22–23), the Kummer threefold of V.7 and its quotient V.8, threefolds
of general type (V.5–6), rational Fano threefolds of degree 8, and the Calabi–Yau fourfold of
Diophantine quadruples (IV.20). It also proves that V.1 and III.17 are different singular K3
surfaces, both by their transcendental lattices and by counting points modulo 11 (or 5).

`arithmetica-arabic.typ` (`.pdf`, references in `arithmetica-arabic.bib`): the same for the four books that
survive only in Arabic (Books IV–VII in the numbering of Christianidis and Oaks; the note writes them with Arabic
numerals, as Books 4–7, and keeps Roman numerals for the Greek books). Of the 103 problems, 93 are finite
sets or varieties rational over ℚ, 38 of them by one lemma on weighted homogeneous equations. The exceptions are four
smooth cubic surfaces, not rational over ℚ for Diophantus' numbers (5.13–16), an elliptic curve of rank 0 (6.11), a
curve of genus 2 (6.17), a Fano threefold with four nodes, unirational but not rational (6.18–20), and an elliptic
surface of Kodaira dimension 1 (6.21). The Arabic books are of a much simpler type than the Greek ones.

`arithmetica-rationality.typ` (`.pdf`): which of the geometrically rational surfaces IV.32, VI.3–5 and VI.12–15
are rational over ℚ. Each is fibred in conics. The residues of the generic conic over ℚ(t) and Iskovskikh's criterion
decide the question, and the document explains the mathematics in detail.

`arithmetica-rationality-threefolds.typ` (`.pdf`): the same for the threefolds III.10, III.11, III.15, III.16 (rational
over ℚ, by Euler's third number) and IV.7 (not stably rational over ℚ, by a Brauer class).

`arithmetica-stable-rationality.typ` (`.pdf`): stably rational but not rational. The example y² + 3z² = x³ − 2, the
framework (stable invariants versus Iskovskikh's criterion, torsors under tori), and the result that none of Diophantus'
non-rational surfaces is even stably rational.

Statements are labelled by how they are established. A Lemma is proved by hand. A Computation is an
exact computer-assisted proof. Cert. marks a computation that outputs a certificate, which a separate
program checks. Evidence is support that is not a proof, and no proof uses it.

## Companion files

| File | What it does | Output (`results/`) |
|---|---|---|
| `arithmetica-inventory.sing` (+ `.lib`) | singularities of all complete-intersection models (Singular) | `arithmetica-inventory-sing.txt` |
| `arithmetica-inventory.gp` | elliptic fibrations, genus checks, IV.20, V.5/V.6, the Fano threefolds (PARI/GP) | `arithmetica-inventory-gp.txt` |
| `arithmetica-inventory-cert.sing` | writes the certificates: Bernstein–Sato operators and elimination certificates (Singular) | `arithmetica-inventory-cert-data.gp`, `arithmetica-inventory-cert-v6.gp` |
| `arithmetica-inventory-cert.gp` | checks the certificates independently (PARI/GP only) | `arithmetica-inventory-cert.txt` |
| `arithmetica-inventory-types.sing` | writes certificates for the singular loci of the models (Singular) | `arithmetica-inventory-types-data.gp` |
| `arithmetica-inventory-types.gp` | checks them and classifies every singular point by exact power series (PARI/GP only) | `arithmetica-inventory-types.txt` |
| `arithmetica-inventory-count.c` | point counts of the 24-nodal Fano threefold (Evidence) | `arithmetica-inventory-count.txt` |
| `arithmetica-inventory-solutions.py` (+ `.toml`) | the transcription check: Diophantus' own solutions, read in Heath's translation (the data file), satisfy the systems of the Book tables, exactly over ℚ (Python, standard library); with `--lean`, writes the same checks as Lean theorems | `arithmetica-inventory-solutions.txt`, `lean/Arithmetica/Solutions.lean` |
| `arithmetica-arabic.gp` | the Arabic books: parametrizations and inverses, Diophantus' answers, 6.11 and 6.17, the 27 lines of 5.13–16, 6.18–21 (PARI/GP) | `arithmetica-arabic-gp.txt` |
| `arithmetica-arabic.sing` | the Arabic books: singular points for 6.18–21 and 7.17, the canonical model of the discriminant curve of 6.18–20 (Singular) | `arithmetica-arabic-sing.txt` |
| `arithmetica-rationality.gp` | residues of the conic fibrations of IV.32, VI.3–5, VI.12–15 (PARI/GP) | `arithmetica-rationality-gp.txt` |
| `arithmetica-rationality-threefolds.gp` | the parametrization of III.10 and the Brauer class for IV.7 (PARI/GP) | `arithmetica-rationality-threefolds-gp.txt` |
| `arithmetica-stable-rationality.gp` | Brauer groups of the conic bundles with δ = 4 (PARI/GP) | `arithmetica-stable-rationality-gp.txt` |
| `arithmetica-parametrizations.sage` | how the explicit parametrizations in `lean/` were found (sections, the projectivities M(t), the projection of X₂₄ from a line), and a check of the data the Lean files use (SageMath) | `arithmetica-parametrizations-sage.txt` |
| `arithmetica-lean-certs.sage` | rewrites the singularity certificates (Cert. A–G and J) as identities over ℤ for the Lean kernel, after checking them (SageMath) | `lean/Arithmetica/Cert/Models/*.lean` |

Run everything from the repository root:

```sh
typst compile arithmetica-inventory.typ
Singular -q arithmetica-inventory.sing > results/arithmetica-inventory-sing.txt        # ~1 min
gp -q -s 1G arithmetica-inventory.gp < /dev/null > results/arithmetica-inventory-gp.txt
Singular -q arithmetica-inventory-cert.sing                                             # ~30 s
gp -q -s 4G arithmetica-inventory-cert.gp < /dev/null > results/arithmetica-inventory-cert.txt
Singular -q arithmetica-inventory-types.sing                                            # a few seconds
gp -q -s 4G arithmetica-inventory-types.gp < /dev/null > results/arithmetica-inventory-types.txt
cc -O2 -o /tmp/aic arithmetica-inventory-count.c && /tmp/aic 73 97 193 241 > results/arithmetica-inventory-count.txt
python3 arithmetica-inventory-solutions.py > results/arithmetica-inventory-solutions.txt
python3 arithmetica-inventory-solutions.py --lean                                       # writes the Lean file
typst compile arithmetica-arabic.typ
gp -q -s 1G arithmetica-arabic.gp < /dev/null > results/arithmetica-arabic-gp.txt     # ~10 s
Singular -q arithmetica-arabic.sing > results/arithmetica-arabic-sing.txt
typst compile arithmetica-rationality.typ
gp -q -s 1G arithmetica-rationality.gp < /dev/null > results/arithmetica-rationality-gp.txt
typst compile arithmetica-rationality-threefolds.typ
gp -q -s 1G arithmetica-rationality-threefolds.gp < /dev/null > results/arithmetica-rationality-threefolds-gp.txt
typst compile arithmetica-stable-rationality.typ
gp -q -s 1G arithmetica-stable-rationality.gp < /dev/null > results/arithmetica-stable-rationality-gp.txt
sage arithmetica-parametrizations.sage > results/arithmetica-parametrizations-sage.txt          # ~5 min
sage arithmetica-lean-certs.sage                                                        # ~1 min
```

The certificates in `results/` can be checked with PARI/GP alone, without Singular. The checks need
only polynomial arithmetic, differentiation, factorization and (for the local types) linear algebra
over number fields and finite fields.

Tested with Typst 0.15.1, PARI/GP 2.18.1, Singular 4.4.1 (the binary shipped in passagemath-singular),
SageMath 10.9 and Python 3.14.

## Lean formalization

`lean/` holds Lean 4 proofs (with Mathlib) of the explicit algebra behind the inventory: the twists
of Lemma 3.1, the rational parametrizations of Lemma 3.2 and Computation 3.15 (II.32, II.33), the
double-cover models of Lemmas 3.3 and 3.4, Lemma 3.6, the model of IV.7 with its 3-torsion point,
the smoothness checks of Lemma 3.5 and V.29, the identities in the Computations, the isomorphism
III.12 ≅ V.27, and explicit rational parametrizations that replace the criteria of Castelnuovo and
Iskovskikh (IV.7, IV.32, VI.3–5, VI.12–15) and the del Pezzo argument for X₂₄, the arithmetic of
V.6, the singularity certificates (Cert. A–G and J), checked by the Lean kernel, and the
transcription check: Diophantus' own solutions satisfy the systems of the Book tables. Run
`cd lean && lake exe cache get && lake build`, and `lean/check-large-certs.sh` for the eight
largest certificates (about 8 minutes, up to 21 GB of memory). `lean/README.md` maps the article's items to
theorems, and `arithmetica-inventory-lean-plan.md` lists what is left.
