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
| `arithmetica-rationality.gp` | residues of the conic fibrations of IV.32, VI.3–5, VI.12–15 (PARI/GP) | `arithmetica-rationality-gp.txt` |
| `arithmetica-rationality-threefolds.gp` | the parametrization of III.10 and the Brauer class for IV.7 (PARI/GP) | `arithmetica-rationality-threefolds-gp.txt` |
| `arithmetica-stable-rationality.gp` | Brauer groups of the conic bundles with δ = 4 (PARI/GP) | `arithmetica-stable-rationality-gp.txt` |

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
typst compile arithmetica-rationality.typ
gp -q -s 1G arithmetica-rationality.gp < /dev/null > results/arithmetica-rationality-gp.txt
typst compile arithmetica-rationality-threefolds.typ
gp -q -s 1G arithmetica-rationality-threefolds.gp < /dev/null > results/arithmetica-rationality-threefolds-gp.txt
typst compile arithmetica-stable-rationality.typ
gp -q -s 1G arithmetica-stable-rationality.gp < /dev/null > results/arithmetica-stable-rationality-gp.txt
```

The certificates in `results/` can be checked with PARI/GP alone, without Singular. The checks need
only polynomial arithmetic, differentiation, factorization and (for the local types) linear algebra
over number fields and finite fields.

Tested with Typst 0.15.1, PARI/GP 2.18.1 and Singular 4.4.1 (the binary shipped in passagemath-singular).

## Lean formalization

`lean/` holds Lean 4 proofs (with Mathlib) of the explicit algebra behind the inventory: the twists
of Lemma 3.1, the rational parametrizations of Lemma 3.2 and Computation 3.15 (II.32, II.33), the
double-cover models of Lemmas 3.3 and 3.4, Lemma 3.6, the model of IV.7 with its 3-torsion point,
the smoothness checks of Lemma 3.5 and V.29, and the identities in the Computations. Run
`cd lean && lake exe cache get && lake build`. `lean/README.md` maps the article's items to
theorems, and `arithmetica-inventory-lean-plan.md` lists what is left.
