#!/usr/bin/env bash
set -euo pipefail

echo "=== 1. Scanning LSM/ for forbidden keywords ==="
if grep -rnE '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b' LSM.lean LSM/; then
  echo "ERROR: forbidden keyword found!" >&2
  exit 1
else
  echo "OK: zero forbidden keywords in LSM/"
fi

echo "=== 2. Building LSM from current sources ==="
lake build LSM

echo "=== 3. Running Gate.lean on all 10 locked targets ==="
lake env lean --run scripts/Gate.lean LSM \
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
