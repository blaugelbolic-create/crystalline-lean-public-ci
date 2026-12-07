# Cross-branch independent audit (7 December 2026)

The latest successful common finite/asymptotic transfer is pinned at
17dbfbd2354746c945cf9cee2e4a19bfeb0d4b17 (run 47724705725).
The previous Copilot PRs target older copies of extensions. A comparison
of Git blob hashes found that every Lean file in PRs 5--8 already exists
in the newer verified branch; several hashes differ. No stale Lean
module is merged.

The four Python scripts in this branch are unchanged from:
- [research/counterexamples/linear_cost_arithmetic.py](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/blob/2f8783db1bd12761bcae561833687fbe8b4d7392/research/counterexamples/linear_cost_arithmetic.py)
- [research/counterexamples/test_linear_cost_surrogates.py](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/blob/2f8783db1bd12761bcae561833687fbe8b4d7392/research/counterexamples/test_linear_cost_surrogates.py)
- [research/counterexamples/test_jet_pointwise_replacement.py](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/blob/2f8783db1bd12761bcae561833687fbe8b4d7392/research/counterexamples/test_jet_pointwise_replacement.py)
- [research/alternatives/test_split_depth_bounds.py](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/blob/94775aa7870349bfd82b5a1b52c9bce437eadf82/research/alternatives/test_split_depth_bounds.py)

PR 6's superlinear obstruction applies to the old all-nonsplit
index charge (in particular the ramified prime). The current
served-only exact index is zero there, except for the disjoint
level branch; the zero is a statement about the *new budget*, not
a lower or upper estimate on the actual local optimum. Numerical
surrogates such as d=13 are not admissible Parameters and must
not be cited as counterexamples to the actual global theorem.
The argument from the old displayed majorant is distinct from
these surrogate checks.

PR 7 records the common-witness contract and integer floor rebate.
PR 8's local level exponent 3mfb is a separate improvement from
the Fourier index; candidate v06-exact-level-integration
45c9e04a798d9efd9cfe1b0d38ed55e93752bb1e reuses the already
certified exact-index witness. No claim until its own audit succeeds.

All test scripts are finite falsification regressions. None
replaces a proof of admissible data existence, the general-radius
prime window or the uniform asymptotic cost theorem.
