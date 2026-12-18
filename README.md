# Reversible dynamics of composites of two regular polygon systems

[![Lean CI](https://github.com/Freeky7819/r42-polygons/actions/workflows/lean.yml/badge.svg)](https://github.com/Freeky7819/r42-polygons/actions/workflows/lean.yml)

**Result.** Let A be a regular n-gon state space and B a regular m-gon state space (generalized
probabilistic theories), with n, m ≥ 4. For *every* composite K of A and B, from the minimal to the
maximal tensor product, with no convexity or closedness assumed, every reversible linear map of K is
a product of local polygon symmetries, composed with the swap of factors when n = m. No reversible
map correlates the two systems.

For n = 3 (a classical trit) this fails, and the repository proves that too: a controlled reflection
is a nontrivial reversible map.

The main theorem, the corollary for every composite and the negative control are machine-checked in
**Lean 4** (v4.33.1, Mathlib v4.33.1), with no `sorry` and only the standard axioms
`propext`, `Classical.choice`, `Quot.sound`.

## Context

This is progress on IQOQI Open Quantum Problem 42 / Open Quantum Problems entry **F12**
(reversible correlating dynamics beyond quantum theory). F12 as a conjecture is now known to be
false (see `RELATED_WORK.md`). The open question this repository addresses is a classification
one: *which irreducible local systems admit no correlating reversible dynamics at all, in any
composite?* Previously known:

- Gross, Müller, Colbeck, Dahlsten (2010): boxworld, **maximal** tensor product only.
- Al-Safi, Richens (2015): dichotomic spaces and odd-sided polygons, **maximal** tensor product only.
- Blore (December 2026, F12 issue #101): cubes [−1,1]^d, **every** composite; Lean.

This repository extends the "every composite" statement to all pairs of regular polygons with
n, m ≥ 4, including different polygons (n ≠ m). The case n = m = 4 is Blore's.

## Contents

| path | content |
|---|---|
| `PROOF.md` | written proof (tight frame, norm bound, Blore's argument, fibre lemma, reconstruction) |
| `lean/R42Statement.lean` | definitions, three theorems and their proofs |
| `lean/AXIOMS.txt` | output of `#print axioms` for the three theorems |
| `numerics/` | LP checks of the norm bound (n = 4…8) and of the frame criterion (n, m = 3…8, balls) |
| `RELATED_WORK.md` | literature search, its scope, and how the result sits relative to F12 |
| `AI_USE.md` | how AI systems were used |
| `CITATION.cff` | how to cite |

## Lean statements

```lean
theorem main (n m : ℕ) (hn : 4 ≤ n) (hm : 4 ≤ m)
    (g : Matrix (Fin 3) (Fin 3) ℝ ≃ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ)
    (hg : ∀ i j, g (prodState n m i j) ∈ maxProd n m)
    (hginv : ∀ i j, g.symm (prodState n m i j) ∈ maxProd n m) :
    IsTrivial n m g.toLinearMap

theorem every_composite (n m : ℕ) (hn : 4 ≤ n) (hm : 4 ≤ m)
    (K : Set (Matrix (Fin 3) (Fin 3) ℝ))
    (hPK : ∀ i j, prodState n m i j ∈ K) (hKX : K ⊆ maxProd n m)
    (g : Matrix (Fin 3) (Fin 3) ℝ ≃ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ)
    (hgK : g '' K = K) :
    IsTrivial n m g.toLinearMap

theorem triangle_nontrivial (m : ℕ) (hm : 4 ≤ m) :
    ∃ g : Matrix (Fin 3) (Fin 3) ℝ ≃ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ,
      g '' maxProd 3 m = maxProd 3 m ∧ ¬ IsTrivial 3 m g.toLinearMap
```

Note: `IsEffect` is the whole dual cone (no upper bound 1); this does not change `maxProd`, which
is defined by positivity alone.

## Reproducing

Run from the repository root with Bash, elan, Python 3 and GNU `sha256sum`.
Elan reads `lean/lean-toolchain`. The frozen digest covers all of `R42Statement.lean`.
Lake builds missing dependencies from source if the Mathlib cache is unavailable.

```bash
set -eo pipefail
cd lean
printf '%s  R42Statement.lean\n' "$(cat SHA256.txt)" | sha256sum --check --strict
lake exe cache get || echo "Continuing without the Mathlib cache"
lake build
lake env lean Audit.lean | python3 ../ci/check_axioms.py
```

Build time with a warm Mathlib cache: about 1 minute for the module.

## Scope and limits

- Bipartite composites only; local tomography is built into the representation (states are
  3×3 matrices).
- Regular polygons with n, m ≥ 4 only; other irreducible systems remain open.
- The result is a no-go for this family. It says nothing about embeddability into quantum theory.
- The literature search has a stated scope (`RELATED_WORK.md`); novelty is claimed only within it.
  No specialist has reviewed this work yet.

## Authors and credits

Author: **Damjan Žakelj** (GitHub: Freeky7819), independent researcher, Ljubljana, Slovenia.
The proof method (tight frame plus an enclosing ball touching only at pure products, closed by the
singular-value inequality σ² + σ⁻² ≥ 2) is Blore's, transferred here from cubes to polygons.
See `AI_USE.md` for the role of AI systems.

## License

Apache License 2.0 (see `LICENSE`), for code, proofs and text.
