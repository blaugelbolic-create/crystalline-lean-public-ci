# Lean environment for Copilot

For GitHub Actions-based agent sessions, the setup workflow prepares the pinned
upstream checkout and public research integration. It restores existing public
CI cache if available. A cache miss or setup failure is not a proof failure.
Do not start repeated full dependency builds or buy extra runner capacity.

Run targeted checks after editing tracked extensions:
`bash research/check-lean.sh New.Selmer.YourModule`

The helper copies tracked extension files into the prepared upstream tree, then
runs a bounded build for each specified module. For axiom audits use
`cd upstream/grh-compact && lake env lean /path/to/audit.lean`.
Do not commit generated upstream, candidate, cache, or log files. The setup
smoke test checks the baseline comparison only, not a new candidate. Report
actual command outputs and failures; no claim of kernel verification without a
successful build and axiom audit. If the branch lacks dependencies from another
PR, identify the exact pinned commit/module rather than silently changing the
theorem or fabricating a dependency. The setup workflow runs only on Actions
runners, not cloud sandboxes. Existing PRs may require a new session or syncing
the default branch to acquire these helper files.
