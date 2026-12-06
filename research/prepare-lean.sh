#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
mkdir -p candidate
unzip crystalline_integration_v4.zip -d candidate
sha256sum crystalline_integration_v4.zip
git init upstream
git -C upstream remote add origin https://github.com/lsernau/grh-lean.git
git -C upstream fetch --depth 1 origin 72fead102f663d5c7a407964a13dc0cf9d977207
git -C upstream checkout --detach FETCH_HEAD
git -C upstream rev-parse HEAD
test "$(git -C upstream rev-parse HEAD)" = 72fead102f663d5c7a407964a13dc0cf9d977207
DEST=upstream/grh-compact/src/New/Selmer
cp candidate/*.lean "$DEST/"
python - "$DEST/LocalLossInterface.lean" <<'PYTHON'
from pathlib import Path
import sys

p = Path(sys.argv[1])
src = p.read_text(encoding="utf-8")
edits = [
    ("{Γ : Type*}", "{Γ : Type}"),
    ("∀ s, IsWeilPair (toGp s) 0",
     "∀ s : Γ, IsWeilPair (𝒥.toGp s) 0"),
    ("LocalLossProvider D ℓ (_root_.loss D ℓ) := by\n  intro",
     "LocalLossProvider D ℓ (_root_.loss D ℓ) := by\n  unfold LocalLossProvider\n  intro"),
]
for old, new in edits:
    if src.count(old) != 1:
        raise SystemExit(f"Expected exactly one patch anchor: {old!r}")
    src = src.replace(old, new, 1)
p.write_text(src, encoding="utf-8")
PYTHON
sha256sum "$DEST/LocalLossInterface.lean"
rm "$DEST/OnePlaceDefectSharp.lean"
python candidate/generate_local.py upstream --out "$DEST/OnePlaceDefectSharp.lean"
python candidate/generate_consumers.py upstream --out "$DEST/CrystallineConsumers.lean"
python - "$DEST/CrystallineConsumers.lean" <<'PYTHON'
from pathlib import Path
import sys
import re

p = Path(sys.argv[1])
src = p.read_text(encoding="utf-8")

def replace_once(old, new):
    global src
    if src.count(old) != 1:
        raise SystemExit(f"Expected exactly one consumer patch anchor: {old!r}; got {src.count(old)}")
    src = src.replace(old, new, 1)

# Isolate opens of the three source modules, instead of accumulating them.
replace_once(
    "open Module CoeffRing ENNReal Filter Finset Fintype Function Lift Matrix NeZero NumberField\n"
    "  Polynomial Matrix.Module\nnamespace SharpCrystalline\nsection Ribet\n",
    "namespace SharpCrystalline\nsection Ribet\n"
    "open Module CoeffRing ENNReal Filter Finset Fintype Function Lift Matrix NeZero NumberField\n"
    "  Polynomial Matrix.Module\n")
replace_once(
    "end Ribet\n\nopen Polynomial Fintype Module Filter Isotypic Real LinearMap LevelPlaces.LevelForm Submodule IsApt\n"
    "  NeZero PadicInt Units\n",
    "end Ribet\n\nsection Denominator\n"
    "open Polynomial Fintype Module Filter Isotypic Real LinearMap LevelPlaces.LevelForm Submodule IsApt\n"
    "  NeZero PadicInt Units\n"
    "attribute [-simp] map_eq_zero nsmul_eq_mul Pi.smul_apply\n")
replace_once("theorem denominatorLe_rowBudget_with_loss ",
             "set_option maxHeartbeats 12000000 in\ntheorem denominatorLe_rowBudget_with_loss ")
replace_once("\nopen Submodule Data Polynomial Multiset Finset Real\n",
             "\nend Denominator\n\nsection Fit\nopen Submodule Data Polynomial Multiset Finset Real\n")
replace_once("\nend SharpCrystalline\n", "\nend Fit\nend SharpCrystalline\n")
# Explicit disambiguation, no change to the intended real-valued formula.
src, n_log = re.subn(r"(?<![\w.])log (ℓ|l)\b", r"Real.log \1", src)
if n_log != 6:
    raise SystemExit(f"Unexpected count of unqualified log applications: {n_log}; expected 6")
replace_once("eval (1 : EllAdicIntegers) _ = 1", "Polynomial.eval (1 : EllAdicIntegers) _ = 1")
p.write_text(src, encoding="utf-8")
print(f"Restored consumer proof context; qualified {n_log} real logarithms and polynomial evaluation.")
PYTHON
sha256sum "$DEST/CrystallineConsumers.lean"

# Proof-only adapter fixes against pinned Mathlib; leave research ZIP unchanged.
python - "$DEST/CrystallineDataBridge.lean" <<'PYTHON'
from pathlib import Path
import sys

p = Path(sys.argv[1])
src = p.read_text(encoding="utf-8")
edits = [
    ("log_mono .refl hp.out.one_lt he",
     "Nat.log_mono_right he"),
    ("log_mono .refl hp.out.one_lt (by omega)",
     "Nat.log_mono_right (by omega)"),
    ("          (11 : NNReal)*(μ*(a+1)+R*(W+1)) ≤\n"
     "              11*((R : NNReal)*((D.m : NNReal)/D.k)*(a+1)+R*(W+1)) := by gcongr\n"
     "          _ = _ := by ring",
     "          _ ≤ 11*((R : NNReal)*((D.m : NNReal)/D.k)*(a+1)+R*(4*(D.t : NNReal)+1)) := by\n"
     "            gcongr\n"
     "          _ = _ := by\n"
     "            have hW : (W : NNReal) = 4 * (D.t : NNReal) := by\n"
     "              change ((4 * D.t : ℕ) : NNReal) = 4 * (D.t : NNReal)\n"
     "              push_cast <;> rfl\n"
     "            simp only [Nat.cast_add, hW] <;> ring"),
]
for old, new in edits:
    if src.count(old) != 1:
        raise SystemExit(f"Expected exactly one DataBridge patch anchor: {old!r}")
    src = src.replace(old, new, 1)
p.write_text(src, encoding="utf-8")
PYTHON
sha256sum "$DEST/CrystallineDataBridge.lean"

# Elaborate the generated local proof without changing its statement.
python - "$DEST/OnePlaceDefectSharp.lean" <<'PYTHON'
from pathlib import Path
import sys

p = Path(sys.argv[1])
src = p.read_text(encoding="utf-8")
edits = [
    ("by cases c <;> simp [x, D.t_odd.pos]",
     "by cases c <;> simp [x, D.t_odd.pos] <;> omega", 2),
    ("        exact annihilator_fits hx.1 hx.2",
     "        have hfit := annihilator_fits (R := finrank O (L c))\n"
     "          (A := 3*D.r^2*((D.r+D.t)*D.r+1)^2+150*(localEta D+localWidth D+1)) hx.1 hx.2\n"
     "        simpa [localEta, localWidth, Nat.cast_mul, Nat.mul_assoc, mul_assoc] using hfit", 1),
    ("  calc\n    _ ≤ 𝒥.toGp.range.index * ↑(finrank O (L c).tateDual * (crystallineLossCandidate D ℓ / x)) := by",
     "  let crystallineDualBound : NNReal := (finrank O (L c).tateDual : NNReal) * (crystallineLossCandidate D ℓ / x)\n"
     "  let crystallineRankBound : NNReal := (finrank O (L c) : NNReal) * (crystallineLossCandidate D ℓ / x)\n"
     "  calc\n"
     "    _ ≤ 𝒥.toGp.range.index * (↑crystallineDualBound : ENNReal) := by", 1),
    ("    _ = 𝒥.toGp.range.index * ↑(finrank O (L c) * (crystallineLossCandidate D ℓ / x)) := by\n"
     "      simp [finrank_linearMap_self]\n"
     "    _ ≤ _ := by gcongr <;> exact crystallineLossCandidate_le_proposedLoss D ℓ",
     "    _ = 𝒥.toGp.range.index * (↑crystallineRankBound : ENNReal) := by\n"
     "      simp [crystallineDualBound, crystallineRankBound, finrank_linearMap_self]\n"
     "    _ ≤ _ := by\n"
     "      have hbound : crystallineRankBound ≤ (finrank O (L c) : NNReal) * (proposedLoss D ℓ / x) := by\n"
     "        dsimp only [crystallineRankBound]\n"
     "        exact _root_.mul_le_mul_right (_root_.div_le_div_of_nonneg_right (crystallineLossCandidate_le_proposedLoss D ℓ) (by positivity : 0 ≤ (x : NNReal))) _\n"
     "      exact _root_.mul_le_mul_right (ENNReal.coe_le_coe.mpr hbound) _", 1),
]
for old, new, count in edits:
    if src.count(old) != count:
        raise SystemExit(f"Expected {count} local patch anchors: {old!r}; got {src.count(old)}")
    src = src.replace(old, new)
p.write_text(src, encoding="utf-8")
PYTHON
sha256sum "$DEST/OnePlaceDefectSharp.lean"
cp extensions/CrystallineUniformCertificates.lean "$DEST/"
sha256sum "$DEST/CrystallineUniformCertificates.lean"
cp extensions/CrystallineWeightedBudget.lean "$DEST/"
sha256sum "$DEST/CrystallineWeightedBudget.lean"
cp extensions/CrystallineTransitionLower.lean "$DEST/"
sha256sum "$DEST/CrystallineTransitionLower.lean"
cp extensions/CrystallineWeightedUpper.lean "$DEST/"
sha256sum "$DEST/CrystallineWeightedUpper.lean"
cp extensions/CrystallineExceptionCounting.lean "$DEST/"
sha256sum "$DEST/CrystallineExceptionCounting.lean"
cp extensions/CrystallineMertensCore.lean "$DEST/"
sha256sum "$DEST/CrystallineMertensCore.lean"
cp extensions/CrystallineMertensInterval.lean "$DEST/"
sha256sum "$DEST/CrystallineMertensInterval.lean"
cp extensions/CrystallineTransitionAggregate.lean "$DEST/"
sha256sum "$DEST/CrystallineTransitionAggregate.lean"
cp extensions/CrystallineJointHeight.lean "$DEST/"
sha256sum "$DEST/CrystallineJointHeight.lean"
DEST=upstream/grh-compact/src/New/Selmer
cp extensions/CrystallineDirectCap.lean extensions/CrystallineSplit*.lean "$DEST/"
cp extensions/columns/CrystallineSplitLocal.lean upstream/grh-compact/src/New/Columns/
sha256sum "$DEST"/CrystallineDirectCap.lean "$DEST"/CrystallineSplit*.lean upstream/grh-compact/src/New/Columns/CrystallineSplitLocal.lean
