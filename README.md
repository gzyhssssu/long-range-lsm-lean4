# Long-Range Lieb–Schultz–Mattis Constraints Below Inverse-Square Decay (Lean 4)

End-to-end **Lean 4** formal verification and exact-diagonalization (ED) suite for Theorem 1 (T3.1) of *"Lieb–Schultz–Mattis constraints below inverse-square decay in spin-$\tfrac{1}{2}$ XXZ rings"* (Su Yiheng, Department of Physics, National University of Singapore).

## Main Result

Consider a translation-invariant spin-$\tfrac{1}{2}$ ring of even length $L = 2M \ge 4$ with two-body $O(2)$-symmetric XXZ exchange
$$H_L = \sum_{i < j} \left[ J_z(d_L(i,j))\, S_i^z S_j^z + J_\perp(d_L(i,j))\, (S_i^x S_j^x + S_i^y S_j^y) \right],$$
obeying $|J_z(r)| + |J_\perp(r)| \le C r^{-\alpha}$ for $1 < \alpha \le 2$ ($C > 0$). Feeding the double-commutator ($f$-sum) bound on the static transverse structure factor back into the LSM variational twist proves, without assuming spatial decay of correlations, that inverse-square decay $\alpha = 2$ is **not** the true LSM threshold on rings:

| Paper Statement | Formalized Lean 4 Target | File | Verified Property |
| :--- | :--- | :--- | :--- |
| Theorem 1(i), Eq. (4) | `LSM.t31_i` (`LSM.Spec.T31_i`) | [`LSM/T31/PartI.lean`](LSM/T31/PartI.lean) | $\delta \le C(b_\alpha/2)^{2/3}\zeta(\alpha)^{1/3} L^{1-2\alpha/3}$ (arbitrary signs) |
| Theorem 1(i), exclusion | `LSM.t31_i_noUGUGS` (`LSM.Spec.T31_i_noUGUGS`) | [`LSM/T31/PartI.lean`](LSM/T31/PartI.lean) | No uniformly gapped unique ground state for $3/2 < \alpha \le 2$ |
| Theorem 1(ii), Eq. (5) | `LSM.t31_ii_filter` | [`LSM/T31/PartII.lean`](LSM/T31/PartII.lean) | Gaussian spectral-filter + Lieb–Robinson bound for all $b > 0$ |
| Theorem 1(ii), $\alpha = 3/2$ size bound | `LSM.t31_ii_bound` (`LSM.Spec.T31_ii_bound`) | [`LSM/T31/PartII.lean`](LSM/T31/PartII.lean) | Explicit ring-size upper bound at $\alpha = 3/2$ for gap $\ge d_0 > 0$ |
| Theorem 1(ii), $\alpha = 3/2$ exclusion | `LSM.t31_ii_noUGUGS` (`LSM.Spec.T31_ii_noUGUGS`) | [`LSM/T31/PartII.lean`](LSM/T31/PartII.lean) | No uniformly gapped unique ground state at $\alpha = 3/2$ |
| Theorem 1(ii), gap ceiling | `LSM.t31_ii_ceiling` (`LSM.Spec.T31_ii_ceiling`) | [`LSM/T31/PartII.lean`](LSM/T31/PartII.lean) | Uniform gap ceiling $d_0 \le 4C\zeta(\alpha)\sqrt{(3/2-\alpha)/(\alpha-1)}$ on $1 < \alpha < 3/2$ |
| Theorem 1(iii), Eq. (6) | `LSM.t31_iii` (`LSM.Spec.T31_iii`) | [`LSM/T31/PartIII.lean`](LSM/T31/PartIII.lean) | $\delta \le C\sqrt{b_\alpha\zeta(\alpha)}\,L^{(1-\alpha)/2}$ for sign-gaugeable $J_\perp$ |
| Theorem 1(iii), exclusion | `LSM.t31_iii_noUGUGS` (`LSM.Spec.T31_iii_noUGUGS`) | [`LSM/T31/PartIII.lean`](LSM/T31/PartIII.lean) | No uniformly gapped unique ground state on $1 < \alpha \le 2$ (gaugeable $J_\perp$) |
| Theorem 1(iv), Fourier bound | `LSM.t31_iv` (`LSM.Spec.T31_iv`) | [`LSM/T31/PartIV.lean`](LSM/T31/PartIV.lean) | $\delta^2 \le L C\zeta(\alpha) B_F$ (arbitrary signs) |
| Theorem 1(iv), regular tail limit | `LSM.t31_iv_BF_tendsto` (`LSM.Spec.T31_iv_BF_tendsto`) | [`LSM/T31/BF.lean`](LSM/T31/BF.lean) | $L B_F \to 0$ for eventually one-sign, nonincreasing transverse tails |
| Theorem 1(iv), exclusion | `LSM.t31_iv_monotone_noUGUGS` (`LSM.Spec.T31_iv_monotone_noUGUGS`) | [`LSM/T31/PartIV.lean`](LSM/T31/PartIV.lean) | No uniformly gapped unique ground state on $1 < \alpha \le 2$ (regular tails) |

All proofs operate directly on the $2^L$-dimensional many-body spin Hilbert space (`Config L → ℂ`) with **zero `sorry`**, **zero custom axioms**, and **zero `native_decide`**, depending only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Trusted Computing Base (TCB)

To audit what has been machine-checked, only three compact components need to be inspected:

1. **Definitions and locked statements (~150 lines total):**
   - [`LSM/Spec/Defs.lean`](LSM/Spec/Defs.lean): spin-$\tfrac{1}{2}$ matrices `Sz`, `Sx`, `Sy`, ring distance `ringDist`, exchange Hamiltonian `exchangeH`, decay envelope `InClass`, `UniqueGapped`, `HasUGUGS`, twist coefficients `twistCoeff`, and `BF`.
   - [`LSM/Spec/Statements.lean`](LSM/Spec/Statements.lean): the 10 locked target propositions (`T31_i` through `T31_iv_monotone_noUGUGS`), plus the all-$b$ spectral-filter bound `LSM.t31_ii_filter` in [`LSM/T31/PartII.lean`](LSM/T31/PartII.lean).
2. **External ground-space and spectral-gap definitions (pinned dependency):**
   - `ManyBody.groundSpace` and `ManyBody.IsGapped` from [`LionSR/QICLean`](https://github.com/LionSR/QICLean/blob/476c99ebf3866f2ef16565926945b9892886720e/QICLean/ManyBody/Hamiltonian/GroundSpace.lean) (pinned at commit `476c99ebf3866f2ef16565926945b9892886720e`), together with `mathlib4` at `v4.37.0-rc2`.
3. **The Lean 4 kernel (`v4.37.0-rc2`)** and the standalone gate checker [`scripts/Gate.lean`](scripts/Gate.lean).

Note on exact scope: the 10 locked gate targets certify all headline finite-size bounds, the $\alpha=3/2$ cutoff and ceiling, the qualitative limit $LB_F \to 0$, and all no-UGUGS exclusions across Parts (i)–(iv); the all-$b$ filter inequality Eq. (5) is proved directly as `LSM.t31_ii_filter` (used by all three Part (ii) gate theorems), while the parenthetical logarithmic decay rates $O(L^{1-\alpha}\log L)$ / $O(L^{-1}\log^2 L)$ in Part (iv) are not separately locked as top-level targets.

## Reproducing the Lean 4 Verification

Requires [`elan`](https://github.com/leanprover/elan) (which automatically installs `leanprover/lean4:v4.37.0-rc2`).

```bash
lake exe cache get
lake build LSM
bash scripts/verify.sh
```

`scripts/verify.sh` runs `scripts/Gate.lean` on all 10 locked statements (verifying exact locked types and that only `propext`, `Classical.choice`, `Quot.sound` are used), checks axioms for `LSM.t31_ii_filter`, and confirms zero occurrences of `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe` across `LSM/`.

## Reproducing the Exact-Diagonalization (ED) Checks

The [`ed_check/`](ed_check/) directory contains deterministic, seeded Python/NumPy/SciPy scripts verifying every intermediate identity and inequality of the proof on rings up to $L = 18$ (3,669 unique-ground-state instances across 8 structured profiles and random-sign ensembles; 0 violations — full worst-case table in [`ed_check/SUMMARY.md`](ed_check/SUMMARY.md)):

```bash
cd ed_check
python ed_check_t31.py main   --Lmax 18 --alphas 1.2,1.5,1.6,1.75,2.0 --nrand 6 --out results_main.json
python ed_check_t31.py random --alphas 1.2,1.5,1.6,1.75,2.0 --samples 400 --out results_random.json
python ed_check_t31.py filter --alphas 1.2,1.5,1.75,2.0 --nrand 4 --out results_filter.json
python ed_check_t31.py lr     --alphas 1.2,1.5,2.0 --out results_lr.json
python ed_check_t31.py bf     --alphas 1.1,1.2,1.5,1.8,2.0 --out results_bf.json
python make_table.py
```

## Methodology Note

Frontier large language models were used to assist in exploring proof strategies and drafting intermediate Lean 4 proof modules (~4,110 lines across 23 files). All statements and TCB definitions were audited independently against the manuscript, corroborated by exact diagonalization, and machine-checked by the Lean 4 kernel with zero `sorry` and standard axioms only.

## License

Apache-2.0 (see [`LICENSE`](LICENSE)).
