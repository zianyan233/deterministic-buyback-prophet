# Deterministic Order-Agnostic Optimality and Finite-Horizon Bounds for Prophet Inequalities with Cancellation Costs

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24940171.svg)](https://doi.org/10.5281/zenodo.24940171)

Yuanhongde Wang · December 7, 2026 · cs.DS / cs.GT · [ORCID 0009-0002-0915-1481](https://orcid.org/0009-0002-0915-1481)

[Read the preprint](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Bibliography](paper/references.bib) · [Build and verification record](BUILD_STATUS.txt)

The policy knows the labeled priors and sees each identity with its draw. It compares the values of keeping and replacing its holding on a sorted list of Bernoulli offers representing the remaining laws. This deterministic comparison attains the unrestricted optimal ratio at every fee. The benchmark and the tight-instance construction come from Ekbatani, Niazadeh, Nuti and Vondrák. [STOC 2024](https://doi.org/10.1145/3618260.3649786) · [EC 2026](https://ec26.sigecom.org/program/main-technical-program/) · [Full version](https://arxiv.org/abs/2404.00527v3)

| Result | Where to find it |
|---|---|
| Deterministic order-agnostic optimum, including integrable laws and atoms | Section 2 |
| Exact three-arrival known-order ratio for every fee, with an attaining instance and LP dual | Section 3 |
| Four arrivals attain the unrestricted optimum from one quarter upward, with a quintic certificate at one quarter | Section 4 |
| Unrestricted loss has leading term $f\log(1/f)$ with an $O(f)$ remainder | Section 5 |
| Single-threshold greedy buyback loses throughout $1/3\le f<(1+\sqrt5)/2$, with upper bound $32/49$ at unit cost | Section 6 |
| Exact two-arrival uniform-random-order ratio $(2+3f)/(2+4f)$ and sharp fixed-horizon loss coefficients | Section 7 |

Section 8 records which smaller-cost order-agnostic, random-order, IID and threshold curves remain open.

## Reproduce the paper

Use pdfLaTeX, BibTeX and a standard TeX Live installation. Run from the repository root.

```sh
(cd paper && pdflatex -halt-on-error main.tex && bibtex main && pdflatex -halt-on-error main.tex && pdflatex -halt-on-error main.tex)
```

## Reproduce the certificates

The Python verifier uses only the standard library, including rational arithmetic for polynomial division and interval evaluation. Run with assertions enabled. A successful comparison prints nothing.

```bash
set -o pipefail
OPENBLAS_NUM_THREADS=1 python3 -B scripts/verify.py | diff -u scripts/results.txt -
```

Use Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. From this repository, the following command uses the preinstalled Mathlib environment.

```bash
PATH="$HOME/.elan/bin:$PATH" lake --dir "$HOME/open-math-agents/.oma/formal-conjectures" env lean lean/DeterministicBuybackProphet.lean
```

On another machine, replace the directory passed to `--dir` with a Lake project containing the same Mathlib revision. Each theorem prints its axiom dependencies. The saved transcript is [lean/verification.log](lean/verification.log).

The appendix identifies which algebraic statements Lean proves and which finite instances Python evaluates. The paper gives the probabilistic reductions, the optimality proofs uniform over priors, and the asymptotic arguments.

## Citation and licenses

Citation metadata for the preprint and its companion code is in [CITATION.cff](CITATION.cff). Zenodo metadata is prepared for a preprint deposit. The DOI is pending.

The manuscript sources and PDF are © 2026 Yuanhongde Wang under [CC BY 4.0](paper/LICENSE). The verification software and its associated documentation use the [MIT license](LICENSE).
