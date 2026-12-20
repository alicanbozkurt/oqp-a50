# A Formally Verified 38-CNOT Lower Bound for Preparing the Quantum Golay Logical Zero

**[Ali Can Bozkurt](https://orcid.org/0009-0006-7073-3084)** · Independent Researcher · Version 1.0.0

Every exact ancilla-free Clifford preparation of the logical zero of the [[23,1,7]] quantum Golay code needs at least **38 CNOTs**, at any depth. This is partial progress on [Open Quantum Problems A50](https://openquantumproblems.com/p/A50). The optimal count at depth five and at unrestricted depth remains open.

[Preprint DOI 10.5281/zenodo.25442589](https://doi.org/10.5281/zenodo.25442589) · [Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Theorem and proofs](proof/GolayCensusConclusion.lean) · [Proof index and credits](proof/README.md) · [Axiom audit](verification/evidence/axioms.txt)

## Verify

Install the [pinned tools](verification/README.md) and run from the unchanged package root.

```sh
./verify.sh
```

The public edition retrieves Brett Kuprel's pinned source archive. The verifier checks the inputs, regenerates the finite certificates, builds the full Lean import closure from source, checks the signatures and four negative controls, audits dependencies and replays all 363 modules with `leanchecker`. Allow several hours. See [verification](verification/README.md) for Windows, local dependency input, resource settings and logs.

## Read the proof

The two arguments start with the physical circuit and a minimum network, respectively. Both use the same finite theorem `Phase2M.Coverage.search9_17_eq_false`. The [proof index](proof/README.md) maps each step to its Lean declarations. Generated proof data reside in [one archive](certificates/finite.zip). The verifier restores the required module layout in a fresh directory.

This work uses Anson Ye's circuit model and depth results, Brett Kuprel's graph reduction and bounds, and the constructions of Tolga Mert Gülebay and Kuprel. [Cite this version](CITATION.cff). The original work is licensed under [CC BY 4.0](LICENSE). The [upstream notices and terms](proof/README.md#sources-and-reuse) apply separately.
