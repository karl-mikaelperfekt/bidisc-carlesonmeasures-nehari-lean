# Carleson embeddings, weak factorisation and Hankel forms in the bidisc

**Adem Limani and Karl-Mikael Perfekt** · Lean 4.19.0 · Mathlib v4.19.0

This project contains machine-checkable proofs of results on Hardy spaces of the bidisc. A measure is constructed that yields a bounded embedding of the analytic Hardy space $H^2$ into the $L^2$-space of the measure, while the corresponding embeddings for $H^1$ and the harmonic Hardy space $h^2$ fail. The same construction yields a function in $H^1$ outside the weak product of two copies of $H^2$, thus disproving the Nehari theorem for the bidisc.

## Read the statements

Start with [the theorem statements and axiom lists](Check.log) and [the definitions](Statements.txt). The links below point into the complete [Lean source](V34.lean). The file name V34 refers to the authors’ working draft.

| Result | Lean declaration |
| --- | --- |
| Separation of Hardy space embeddings | [V34.main_embedding](V34.lean#L14872) |
| Failure of weak factorisation | [V34.weak_factorization](V34.lean#L8686) |
| Bounded Hankel form with no bounded symbol | [Bidisc.Merged.nehari_projection](V34.lean#L14661) |
| Bounded Hankel form whose symbol fails the product BMO condition | [Bidisc.Merged.hankel_not_bmo](V34.lean#L14645) |
| Dyadic rectangles with uniform analytic sampling and small union | [V34.dyadic_family](V34.lean#L15002) |

The predicate `Review.hardy p f A` uses radial means, with A an upper bound for the norm. The weak product is `Review.productSpace`. The analytic Hilbert space is the closed span in boundary $L^2$ of the analytic monomials. The product BMO condition uses the four mixed real derivatives of the Poisson extension.

## Verify the proofs

Download and extract the source archive. With Git, Bash and [elan](https://github.com/leanprover/elan) installed, open a terminal in the folder containing this README and run

```sh
bash verify.sh
```

The first run needs internet access to obtain the specified toolchain and dependencies. The script compiles the source with warnings treated as errors, checks the axiom lists for [13 selected declarations](Targets.txt) and runs [kernel replay](Replay.lean). Successful verification ends with `Replay completed.` If Lean 4.19.0 and the matching Mathlib are already on the search path, use `bash verify.sh --local`.

The [recorded replay](Replay.log) used the local mode and checked 1,979 declarations over the imported Mathlib environment. Each target depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`. To inspect the definitions after building, run `lake env bash -c 'LEAN_PATH="$PWD:$LEAN_PATH" lean Inspect.lean'` in the Lake project, or `LEAN_PATH="$PWD:$LEAN_PATH" lean Inspect.lean` in an existing local environment.

Lean checks the formal statements. Readers can compare the definitions and quantifiers with the announced results. Some proofs follow different arguments from the working draft, including a direct proof of the tree estimate.

To check the downloaded files before rebuilding, run `sha256sum -c SHA256SUMS` on Linux or `shasum -a 256 -c SHA256SUMS` on macOS. A rebuild regenerates the logs.
