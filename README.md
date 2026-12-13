# Dissociated subsets of arbitrary real sets: a second-order estimate for Erdős problem 963

**Directed by Chris Ozols. GPT-6.3 Astra produced the mathematics and the original Lean development. See [PROVENANCE.md](PROVENANCE.md).**

> **Proved.** Let $L=\log_2 n$ and $J=\log_2 L$. Then $f(n)-L\to+\infty$. For every $\varepsilon>0$, eventually $L+(1/3-\varepsilon)J\le f(n)\le L+(1/2+\varepsilon)J$. Also $f(n)\ge\lfloor\log_2 n\rfloor$ for every $n\ge 2^{2^{163}+3}$. The all-size bound $f(n)\ge\lfloor\log_2 n\rfloor-3$ holds for every positive $n$.
>
> **Open.** Does $f(n)\ge\lfloor\log_2 n\rfloor$ hold for every positive integer $n$?
>
> **Trust model.** Lean kernel checking with only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. Independent human review is pending. See [VERIFICATION_REPORT.md](VERIFICATION_REPORT.md).

For [Erdős problem 963](https://www.erdosproblems.com/963), $f(n)$ is the largest size guaranteed for a dissociated subset of every $n$-element real set. A set is dissociated if its subset sums are all distinct, including the empty sum. The result transfers the cube-root saving from the integer interval construction for Erdős problem 1 to arbitrary real sets. See [PRIOR_ART.md](PRIOR_ART.md).

The all-size bound permits negative numbers and zero. For a finite set $P$ of positive reals, the stronger estimate is $|P|<8\cdot 2^{d(P)}$, where $d(P)$ is its largest dissociated subset size.

| Theorem | Lean declaration |
| --- | --- |
| Equality with the pinned Formal Conjectures extremal function | `Verification.f_eq` |
| Eventual floor bound | `Verification.erdos963_eventually` |
| Eventual floor bound plus any fixed natural gain | `Verification.erdos963_plus` |
| Explicit threshold $2^{2^{163}+3}$ for the floor bound | `Verification.erdos963_floor`, `Verification.erdos963_floor_of_pow` |
| All-size lower bound within three elements of the floor logarithm | `Verification.erdos963_three` |
| Selection of `d + 1` from at least `8 * 2^d` positive reals | `Astra963.erdos963_positive` |
| Divergence of $f(n)-\log_2 n$ | `Verification.erdos963_difference` |
| Two-sided second-order estimate for every positive $\varepsilon$ | `Verification.erdos963_second` |
| Explicit two-sided bounds | `Verification.f_bounds` |
| Asymptotic equivalence $f(n)\sim\log_2 n$, already implied by earlier results (see [PRIOR_ART.md](PRIOR_ART.md)) | `Verification.erdos963_asymptotic` |
| Recursive lower bound and its logarithmic consequences | `Astra963.erdos963_recursive`, `Astra963.f_iterated` |

The bridge is in [Verification.lean](Verification.lean). [PROOF.md](PROOF.md) gives the statements and arguments. [PROVENANCE.md](PROVENANCE.md) records authorship and upstream pins.

[Challenge.lean](Challenge.lean) states the main results against the Formal Conjectures definition, importing Mathlib only, with every proof left as `sorry`. [Solution.lean](Solution.lean) proves the same declarations from the bridge. [comparator.json](comparator.json) lists them for Lean's `lake comparator`, and [formalization.yaml](formalization.yaml) is the project's self-report. Every Lean file uses Lean's module system. This is the layout the [Palomar registry](https://palomar-registry.org/) checks; submissions go to https://submit.palomar-registry.org/.

Run `bash scripts/fetch-deps.sh` and `./verify.sh` with the Lean version in [lean-toolchain](lean-toolchain), then `./scripts/comparator.sh` to judge the solution against the challenge. See [REPRODUCE.md](REPRODUCE.md) for installation and [VERIFICATION_REPORT.md](VERIFICATION_REPORT.md) for the recorded run.

## Citation

Release v1.0.0 is archived on Zenodo, DOI [10.5281/zenodo.25137984](https://doi.org/10.5281/zenodo.25137984). Citation metadata is in [CITATION.cff](CITATION.cff).

## License

Copyright 2026 Chris Ozols. The Lean proofs, scripts, and documentation in this repository are licensed under the [Apache License, Version 2.0](LICENSE). The vendored Formal Conjectures problem file keeps its upstream copyright notice and [licence](provenance/formal-conjectures/LICENSE). Third-party dependencies retain their respective licenses.
