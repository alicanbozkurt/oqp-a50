# Independent verification

The verifier requires only a fresh extraction of this package, the tools below, a writable temporary directory and access to one pinned dependency. All source and certificate digests are checked before the proof build. No prebuilt project objects, research checkout, Mathlib, Python packages or Cargo crates are used.

## Tools

| Component | Reference installation |
| --- | --- |
| Python | CPython 3.12.14, standard library. Put this interpreter first on PATH. |
| Lean | `elan toolchain install leanprover/lean4:v4.37.0-rc2`. Use the supplied standard library and `leanchecker`. |
| Rust | `rustup toolchain install 1.100.1 --profile minimal`. Make this `rustc` and the system linker available. The tested Windows target was `1.100.1-x86_64-pc-windows-gnu`. |

See [toolchain](lean-toolchain) and [pins](pins.json) for the compiler commits and source revisions. The reference machine ran 64-bit Windows with an AMD Ryzen 5 7600 and about 64 GiB of memory. Allow several hours and a short system temporary path. Reduce `--jobs` from its default of five on smaller machines.

## Run

From the release root, run `./verify.sh`. On Windows without a POSIX shell use `python -I -B verification/verify.py`. To keep detailed logs add `--logs ../new-verification` with a new path outside the checkout. Keep the source tree unchanged, including its line endings. Write any PDF builds elsewhere.

The public workflow fetches [Kuprel's source archive](https://codeload.github.com/Kuprel/oqm-a50/zip/f20f6764e3a299194ce650d8b66b70e0c51f4710) at the recorded revision. For a disconnected run with installed tools, supply that download via `--kuprel-zip ../oqm-a50.zip`. Only the 43 specified Lean files and the earlier generator are used. [obtain.py](obtain.py) validates their individual raw digests and checks the Lean ports separately. The earlier generator runs only after digest verification. [Reuse terms](../proof/README.md#sources-and-reuse) apply.

Success ends with `VERIFIED both 38-CNOT theorems, minimum size 53, searchAt 9 17 = false`. The optional `--preflight` checks integrity, the dependency and import graph and the Lean version only. It establishes no theorem.

## Evidence and trust

1. [verify.py](verify.py) checks [SHA256SUMS](../SHA256SUMS), restores a temporary import tree and compares it with [modules.json](modules.json). Its 363 members are exactly the recursive imports of the conclusion, including the conclusion. All 363 match the LF-normalized research ledger. Eleven files outside this closure are absent.
2. [regenerate.py](generators/regenerate.py) recomputes the earlier graph certificate and the 27,783-star table, using the recorded integer charges. Lean checks each required inequality. The four standard-library Rust programs supply hints for the adjacency census, the single-tree test, the branch libraries and the denials. They regenerate [six tapes](../certificates/tapes.json). The generators compare every module with [finite.zip](../certificates/finite.zip) and install fresh copies for verification. The archive holds one star table, 18 census batches, 18 single-tree batches, 85 libraries, 85 trace batches and three index modules. Two Python checks replay the branch data. The programs also compare all 1,200 rank caps and check the split into 4,739 ordinary visits and one visit with three root choices.
3. [kernel.py](kernel.py) checks the exact import closure, rejects forbidden proof terms in source, clears inherited Lean search paths and compiles in an empty directory with `-DautoImplicit=false -DwarningAsError=true`. The proof checks finite decisions by kernel reduction. Neither generator output nor an optimizer's verdict is assumed true.
4. [Statements.lean](audit/Statements.lean) applies the main declarations at the required types and checks four corrupt inputs by kernel reduction. These cite the current or a future step, empty the first trace, or omit the third root of block 4588. [audit.py](audit.py) checks the axiom lists against `propext`, `Classical.choice` and `Quot.sound`. [Dependencies.lean](audit/Dependencies.lean) separately traverses types and bodies, including opaque proofs. It is an inspection program outside the proof imports.
5. [replay.py](replay.py) invokes the toolchain's `leanchecker --verbose` on each project module. This independently replays the compiled declarations with the same Lean kernel. The trusted base includes that kernel, the stated standard axioms and the execution environment. The [paper](../paper/main.pdf) explains the interpretation of the formal semantics.

The [signature transcript](evidence/axioms.txt) and [dependency audit](evidence/audit.txt) are plain text. [Detailed evidence](evidence/logs.zip) contains the generation, clean build and replay transcripts and the declaration graph. In `dependencies.tsv` the first two columns identify a module and declaration, followed by its project references. `AXIOM` and `VISITED` rows summarize the traversal including standard imports.

For the reference run, generation, compilation and replay were scheduled in stages. Eight compiler workers and five checker workers overlapped, with replay starting only after the corresponding module had compiled. The published layout was reconstructed separately and every input was compared byte for byte with this fresh build and the frozen source ledger. The audit was run again from that reconstruction. The convenience command runs the stages sequentially. Module order and timing may vary.

## Typeset

Copy [main.tex](../paper/main.tex) into an empty directory and run `tectonic main.tex` there. The reference PDF used Tectonic 0.17.0+20260731 with the v33 bundle. The source contains the bibliography and needs no external images or shell escape. PDF object numbering and timestamps may differ.
