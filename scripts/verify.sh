#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

echo "=== 1. Scanning LSM/ for forbidden keywords ==="
if grep -rnE '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b' LSM.lean LSM/; then
  echo "ERROR: forbidden keyword found!" >&2
  exit 1
else
  echo "OK: zero forbidden keywords in LSM/"
fi

echo "=== 2. Building LSM from current sources ==="
# Avoid replaying transitive import warnings from the pinned dependencies.
lake --log-level=error build LSM

echo "=== 3. Checking 9 general-spin and 12 spin-1/2 targets ==="
lake env lean --run scripts/Gate.lean LSM \
  LSM.gen_main=LSM.Spec.Gen.Main \
  LSM.gen_ringBound=LSM.Spec.Gen.RingBound \
  LSM.gen_ringRates=LSM.Spec.Gen.RingRates \
  LSM.gen_ringExclusion=LSM.Spec.Gen.RingExclusion \
  LSM.gen_summableExclusion=LSM.Spec.Gen.SummableExclusion \
  LSM.gen_openBound=LSM.Spec.Gen.OpenBound \
  LSM.gen_openLimit=LSM.Spec.Gen.OpenLimit \
  LSM.gen_spinHalf=LSM.Spec.Gen.SpinHalf \
  LSM.gen_spinHalfExclusion=LSM.Spec.Gen.SpinHalfExclusion \
  LSM.open_noUGUGS=LSM.Spec.Open_noUGUGS \
  LSM.open_threshold_below=LSM.Spec.Open_threshold_below \
  LSM.t31_i=LSM.Spec.T31_i \
  LSM.t31_i_noUGUGS=LSM.Spec.T31_i_noUGUGS \
  LSM.t31_ii_bound=LSM.Spec.T31_ii_bound \
  LSM.t31_ii_noUGUGS=LSM.Spec.T31_ii_noUGUGS \
  LSM.t31_ii_ceiling=LSM.Spec.T31_ii_ceiling \
  LSM.t31_iii=LSM.Spec.T31_iii \
  LSM.t31_iii_noUGUGS=LSM.Spec.T31_iii_noUGUGS \
  LSM.t31_iv=LSM.Spec.T31_iv \
  LSM.t31_iv_BF_tendsto=LSM.Spec.T31_iv_BF_tendsto \
  LSM.t31_iv_monotone_noUGUGS=LSM.Spec.T31_iv_monotone_noUGUGS

echo "=== 4. Checking axioms for all-b spectral filter theorem LSM.t31_ii_filter ==="
lake env lean --stdin <<'EOF'
import LSM.T31.PartII
#print axioms LSM.t31_ii_filter
EOF

echo "=== ALL CHECKS COMPLETED ==="
