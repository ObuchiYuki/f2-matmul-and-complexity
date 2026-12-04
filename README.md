# Multiplicative Complexity of Matrix Multiplication over F_2 Exceeds 2n²

**Every XOR–AND circuit computing n×n matrix multiplication over F_2 needs at least 2n² + ⌊n/100⌋ + 1 AND gates for all n ≥ 400 (machine-checked in Lean), and more than (2 + 1/128)·n² AND gates for all n ≥ 10^6.**

[![verify](https://github.com/ObuchiYuki/f2-matmul-and-complexity/actions/workflows/verify.yml/badge.svg)](https://github.com/ObuchiYuki/f2-matmul-and-complexity/actions/workflows/verify.yml)
[![lean](https://github.com/ObuchiYuki/f2-matmul-and-complexity/actions/workflows/lean.yml/badge.svg)](https://github.com/ObuchiYuki/f2-matmul-and-complexity/actions/workflows/lean.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24809595.svg)](https://doi.org/10.5281/zenodo.24809595)

**Author:** Yuki Obuchi  
**First published:** 2026-12-04  
**DOI:** [10.5281/zenodo.24809595](https://doi.org/10.5281/zenodo.24809595) (all versions; per-version DOIs are listed on Zenodo)  
**Status:** research note (not peer-reviewed). Theorem 2 is machine-checked in Lean 4 ([lean/](lean/)); Theorems 1 and 3 are certified by an independent exact-arithmetic verifier ([verify.py](verify.py)).

## The model

An **XOR–AND circuit** over F_2 is a sequence of fan-in-2 AND gates. Each gate is the product of two affine functions of the inputs and of earlier gates. XOR gates and constants are free, and depth and intermediate degree are unrestricted. The circuit must compute its function exactly at every input in {0,1}^m. L(F) is the least number of AND gates of such a circuit for F; it is also called the **multiplicative complexity** of F.

MM_n is n×n matrix multiplication over F_2. It has m = 2n² inputs and n² outputs, and each output is the Boolean function Σ_k X_ik Y_kj.

## Results

| | Statement | How it is checked |
| :--- | :--- | :--- |
| **Theorem 1** | L(MM_n) > (257/128)·n² for every n ≥ 10^6 | Exact-arithmetic certificate, about 10^9 integer operations, in `verify.py` (about 30 s) |
| **Theorem 2** | L(MM_n) ≥ 2n² + ⌊n/100⌋ + 1 for every n ≥ 400 | **Lean 4**: `MMAnd.theorem2`; also `verify.py` |
| **Theorem 3** | L(MM_n) > (2 + e)·n² for (e, n_0) = (1/1400, 1200), (1/400, 2500), (1/300, 10^4), (1/280, 2·10^4), (1/270, 2·10^5) and all n ≥ n_0 | Exact rational certificates in `verify.py` |
| Proposition 11.1 | Certificates of this type cannot give a constant above 2 + 9479/341503 | `verify.py` |

The proof uses only linear algebra over F_2 and counting. Its main steps are:
1. **Moves.** Eliminating the last gate, and substituting and projecting inputs, each remove a controlled number of ANDs.
2. **Floor-chain lemma.** A lower bound on how many directions these moves can kill in a space of matrices.
3. **Agreement density.** A bound on how often a circuit with few AND gates can agree with a quadratic map.
4. **Block inequalities and certificates.** The bounds are combined along a descending chain of matrix spaces and closed with exact certificates.

[PROOF.md](PROOF.md) has all of it, and [STATEMENTS.md](STATEMENTS.md) lists every claim with its hypotheses and check level.

## Where this sits

- **Restricted models.** All earlier lower bounds of 2n² or more are for restricted circuit models:
  - bilinear algorithms and quadratic circuits: Shpilka's 3n² − o(n²) over GF(2), Bshouty's 2.5n², and Bläser's bounds;
  - in these models every gate computes a polynomial of degree at most 2, as a formal polynomial.

  Those arguments do not apply to general XOR–AND circuits. There, intermediate gates may have any degree and x² = x. Quadratic optimality can fail in that setting, for example in the author's earlier note [quadratic-mc-gap](https://github.com/ObuchiYuki/quadratic-mc-gap).
- **General model.** In the general model, the dimension bound gives n², and this note's own linear-algebra baseline (Lemma 2.1) gives 2n² − n. The theorems here are the first bounds above 2n² in this model that we found.
- **Relative to inputs.** Measured against the number of inputs m = 2n², Theorem 1 is about 1.004·m. Other explicit functions are known with multiplicative complexity 2m − 3 (Boyar–Find). So this is not a record ratio for explicit functions. It is a bound for matrix multiplication itself.
- **Literature search.** In our search (arXiv, ECCC, DBLP, OpenAlex and Semantic Scholar citation lists of Boyar–Find and Mirwald–Schnorr, Zenodo, and recent AI-assisted notes) we found no earlier lower bound above 2n² for matrix multiplication in this model. This does not establish priority.

## Lean formalization

[lean/](lean/) has about 3,400 lines. There is no `sorry`, `native_decide` or added axiom. The 25 reported theorems depend only on `propext`, `Classical.choice` and `Quot.sound` ([lean/axioms.txt](lean/axioms.txt)).

| Lean theorem | Statement |
| :--- | :--- |
| `MMAnd.theorem2` | `∀ n, 400 ≤ n → 2 * n ^ 2 + n / 100 + 1 ≤ L (MM n)` |
| `MMAnd.floor_chain_col'`, `floor_chain_row` (and `_ceil` forms) | The floor-chain lemma, both orientations |
| `MMAnd.projection_lemma`, `projection_star` | The projection lemma and (P★) |
| `MMAnd.last_gate`, `subst_lower`, `sound_move`, `agree_bound`, `gbinom_bounds`, `lemmaA`, `lemmaB` | Circuit moves, the agreement bound, Gaussian-binomial bounds, and Lemmas A and B |

**Definitions to audit** are all in [lean/MMAnd/Defs.lean](lean/MMAnd/Defs.lean): `affSpan`, `ValidGates`, `L`, and `MM`. The circuit is described semantically: a gate is the product of two functions in the free affine span of the inputs and earlier gates.

**Not formalized:**
- Theorem 1 and Theorem 3. Their certificates are exact rational computations, checked by `verify.py`. Theorem 1's certificate is beyond kernel evaluation.
- The bound with constant 4 in the rank count. Lean uses a cruder count, which still suffices for Theorem 2.

```sh
cd lean && lake exe cache get && lake build && lake env lean MMAnd/Axioms.lean
```

## Verifier

[verify.py](verify.py) uses only the Python standard library (3.10+) and 4 processes. It was written independently from PROOF.md alone, without access to the authors' earlier scripts. It checks:
- every certificate of Theorems 1–3 exactly; Theorem 2 is checked for every n from 400 to 200,000, with an analytic argument beyond;
- the numbers of Proposition 11.1;
- sanity checks of the lemmas on small matrix spaces, such as the floor-chain lemma on all subspaces of 2×2, 2×3 and 3×2 matrices.

```sh
python3 verify.py          # about 1–2 minutes
python3 verify.py --deep   # adds the 3×3 enumeration, about 12 minutes
```

## Scope

- The bounds are for this one explicit function, and the improvement over 2n² is in the lower-order term (Theorem 2) or a small constant (Theorems 1 and 3). Nothing here gives n^{2+δ}.
- The thresholds and constants are not optimized. The note says nothing for n < 400. A bound 2n² + 1 for 38 ≤ n < 400 was derived and checked separately but is not proved in this note.
- PROOF.md, "Scope and limits", lists every qualification.

## How it was checked

- The derivations were developed with AI assistance (Claude by Anthropic).
- Each step was checked by AI models of two different families: an adversarial check by the same family, and a cross-family check by Gemini (Google). This English write-up then had one more adversarial check.
- The certificates were re-implemented independently and agree exactly.
- No human has reviewed the mathematics, and it is not peer-reviewed.

## How to cite

Use GitHub's "Cite this repository" button, or see [CITATION.cff](CITATION.cff).

> Yuki Obuchi. *Multiplicative Complexity of Matrix Multiplication over F_2 Exceeds 2n².* Research note, 2026. Zenodo. https://doi.org/10.5281/zenodo.24809595

## License

Code (`verify.py`, `lean/`): [MIT](LICENSE). Text (README, PROOF.md, STATEMENTS.md, `paper/`): [CC BY 4.0](LICENSE-docs).
