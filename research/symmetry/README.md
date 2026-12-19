# Comparison symmetry audit

Base [8bc4828](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/commit/8bc482887b005c976f6f54ad28b465717a92a9fe).
[Prior CI run](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/48306002309/job/148310459569) accepted V017JointCuts and V017RelativeGroup. Its artifact is audit evidence. The compiled checkpoint was managed separately by Actions.

**INSUFFICIENT for an unconditional source theorem.** The working claim in
[Proof.md](Proof.md) concerns the explicit comparison map. A zero leakage
rank would remove the additional cut cost, leaving the full-lift estimate
unchanged. The choice of witness matters.

## Local verification

Run from the repository root with Lean 4.35.0, Python 3 and NumPy.

    bash research/symmetry/verify.sh

[Verification log](verification.log) covers nine standalone declarations,
Lean kernel replay and finite regression checks. Fiber.lean proves a
bijection on the reduced first-order fibers assuming the chart equations
in Proof.md §3. Given the small component, recover T. Transport the big
component Z to D⁻¹(Z+ET)−ET. This avoids computing cardinalities for
each transformed fiber. The local reduction from IsGlued is still a
mathematical argument. Transfer.lean takes unitary covariance as input.
Missing an orbit member or changing its weight breaks the finite example.
The inverse-index control failed all 256 times as intended.

## Conditional source verification

V018Explicit.lean adapts the upstream proof by retaining the witness
equality. V018ZeroCost.lean asks for the pairing symmetry of that concrete
map, then targets the simultaneous height estimate from the fixed-witness
consumer. The [branch workflow](../../.github/workflows/comparison-symmetry.yml)
checks both modules, replays them with leanchecker and rejects unexpected
axioms. See the [run history](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/workflows/comparison-symmetry.yml?query=branch%3Aresearch%2Fcomparison-symmetry)
for the outcome at each revision. Only a successful run certifies all three
declarations for its exact sources.

Use a prepared checkout with the same relaxed Data integration and the
compiled V017JointCuts dependency. This separate check stages only the
two new modules in a temporary directory, preserving the original files.

    bash research/symmetry/check-source.sh /path/to/upstream/grh-compact

Formalizing the transport from the two actual theta
kernels, the glue weight, and the Gram action to PairingSymmetry remains
the main open task. The abstract unitary argument is standard. No novelty
or improved asymptotic remainder is claimed.
