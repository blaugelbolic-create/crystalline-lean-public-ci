# V018 conditional comparison result · 19 December 2026

[Checked source](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/tree/94c613da12d3f734a2d63993f3b85127822489c8/research/symmetry) · [Successful job](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/50497626521/job/155813688292) · [Actions artifact](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/50497626521/artifacts/17313732548)

GitHub reports SHA-256 `1027abc9ecdd326270edcabcf47c978e91c80715cf4f3ef138e405a75e8572b5` for the artifact. The job reused the compact build cache from run 50492723762 and built the required V017 closure on the patched Data integration. It replayed both AuditV018 modules with leanchecker. Each declaration below has precisely propext, Classical.choice and Quot.sound in its printed profile.

* `exists_comparison_forms_explicit` records the equality fixing A to the untwisted comparison map composed with the adjoint of the good lift. The original comparison guarantees hold for that witness.
* `V018.zero_leak` assumes PairingSymmetry at j. The block from the cut to its orthogonal complement in AA* vanishes.
* `V018.all_label_heights_of_pairing` assumes PairingSymmetry for every lift. A single fit family works for all lifts and all admissible label cuts with zero additional rank cost. The proof uses the fixed explicit map per lift. Only the family is existential in the conclusion.

## Boundary and next test

The remaining obligation is PairingSymmetry for the actual weighted table. A sufficient condition is commutation of AA* with the source action, since every label projector is a linear combination of group operators. The general isotypic projection formula is classical, see [Kowalski, Representation Theory, Propositions 4.3.23–24](https://people.math.ethz.ch/~kowalski/representation-theory-notes.pdf#page=122). For this construction check both translated theta factors, the glue coefficients and preservation of the Gram metric for the same reindexing in [the proposed argument](symmetry/Proof.md). Commutation with label sums alone need not imply commutation with every group element.

The local suite reproduced [the recorded output](symmetry/verification.log) exactly. Removing or reweighting an orbit entry broke the model symmetry. Those tests cannot establish the automorphic identity. Neither the unconditional simultaneous smaller denominator estimate nor an improved global remainder follows from this job.

## Earlier runs

Runs 50489520361, 50492723762 and 50495741123 stopped on import resolution or elaboration. Run 50496402985 hit the typeclass search limit. Run 50496948867 left the zero range rank unsimplified. The successful revision uses an explicit range equality and finrank_bot. Reproduction instructions are in [README](symmetry/README.md).

