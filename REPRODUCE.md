# Reproduce the verification

Use the Lean release in [lean-toolchain](lean-toolchain), Git, Bash, Python 3, and SHA-256 utilities. The dependency lockfile pins Mathlib and its transitive dependencies.

On Linux x86-64, the repository includes a checksum-verifying Lean installer. It requires curl, tar and zstd.

```sh
bash scripts/install-lean.sh
export PATH="$PWD/.tools/lean-4.35.0-linux/bin:$PATH"
```

With the pinned Lean on your path, run the following from the repository root.

```sh
bash scripts/fetch-deps.sh
./verify.sh
```

The fetch step materializes the locked dependencies in `.lake/packages` and obtains the Mathlib build cache. The verifier removes project build products, rebuilds all local Lean modules, checks the frozen theorem signatures and audits their transitive axiom dependencies. Fresh transcripts go to `.build/`. The checked-in [evidence](evidence) records the local run.

Run `./scripts/comparator.sh` after a successful build to judge [Solution.lean](Solution.lean) against [Challenge.lean](Challenge.lean) with Lean's `lake comparator`. It needs bubblewrap (`bwrap`) with unprivileged user namespaces, and writes `.build/comparator.log`.

Run `./verify.sh --replay` to recheck the Astra963 modules in Lean's kernel and replay the import closure of `Astra963.Three` in a fresh environment.
