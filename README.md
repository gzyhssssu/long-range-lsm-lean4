# Long-range Lieb–Schultz–Mattis theorem for XXZ rings

Lean 4 proofs and exact-diagonalization data for *Lieb–Schultz–Mattis theorem for XXZ rings with power-law exchange at all α > 1*, by Su Yiheng (National University of Singapore).

**Result.** A translation-invariant XXZ ring with one half-odd-integer spin per site, even length, and two-body exchange bounded by $|J^z(r)|+|J^\perp(r)|\le C r^{-\alpha}$ cannot have a unique ground state with a uniform gap for any $\alpha>1$. The exchange signs can be frustrated. The gap is measured in the full Hilbert space, not just a fixed magnetization sector.

**Idea.** A spectral gap bounds the twist energy by fluctuations of the spin current. A random partition of the sites lets us bound those fluctuations by a sum of *squared* current amplitudes. This is what makes the bound vanish even for $1<\alpha\le 2$, without a clustering assumption, area law or Lieb–Robinson bound.

## Where to start

- [Model and theorem statements](LSM/Spec/General.lean) · [Ring result](LSM/Spec/General.lean#L128-L152) · [Open-chain result](LSM/Spec/General.lean#L161-L179)
- [Twist and current](LSM/Gen/Main.lean) · [Random cuts](LSM/Gen/Average.lean) · [Single-bond estimate](LSM/Gen/Bond.lean) · [Current variance](LSM/Gen/Variance.lean)
- [Numerical checks and data](ed_check/) · [Earlier spin-1/2 result](https://github.com/gzyhssssu/long-range-lsm-lean4/tree/d0a21529e70b25a9789739b91f86dc59137d5295)

## Manuscript to Lean

The theorem names below are in the `LSM` namespace. The main bound allows arbitrary spin, real symmetric couplings and arbitrary twist angles. The ring exclusion additionally needs one-site translation symmetry and half-odd-integer spin. The open-chain corollary is a necessary condition for a unique gapped phase, **not** an exclusion theorem for open chains.

| Manuscript | Lean theorem(s) | Proof |
| --- | --- | --- |
| Theorem 1: real twist expectation and two-sided twist-energy bound, including the constant | `gen_main` | [Main](LSM/Gen/Main.lean) |
| Corollary 1: orthogonality, finite-size bound and all three gap rates | `gen_ringBound`, `gen_ringRates` | [Ring](LSM/Gen/Ring.lean), [Rates](LSM/Gen/Rates.lean) |
| Corollary 1: no uniformly gapped unique ground state, even for size-dependent profiles | `gen_ringExclusion` | [Corollaries](LSM/Gen/Corollaries.lean) |
| Fixed summable profiles with the additional weighted-square condition | `gen_summableExclusion` | [Ring](LSM/Gen/Ring.lean) |
| Corollary 2: open-chain bound and uniform limit of the twist expectation to +1 | `gen_openBound`, `gen_openLimit` | [Open](LSM/Gen/Open.lean) |
| Agreement with the original spin-1/2 model and exclusion in its notation | `gen_spinHalf`, `gen_spinHalfExclusion` | [Half](LSM/Gen/Half.lean), [Corollaries](LSM/Gen/Corollaries.lean) |
| Appendix A, Proposition 1: faster spin-1/2 bounds for $1<\alpha\le 2$ | `t31_i`, `t31_iii` | [Part I](LSM/T31/PartI.lean), [Part III](LSM/T31/PartIII.lean) |

The formal statements use a positive lower bound on the full gap and an upper bound on the interaction strength. The numerical data and discussion (including the ladder extension and the further rates above α = 2 in Appendix A) are not Lean theorems.

[LSM/Open](LSM/Open/Main.lean) is the intermediate spin-1/2 **ring** proof for the previously open range, not the open-chain corollary. [LSM/T31](LSM/T31/) contains the earlier spin-1/2 results. The general proof does not assume those results.

## Verify the proofs

Install [elan](https://github.com/leanprover/elan) and Git. The Lean toolchain and library revisions are pinned in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json). From the repository root:

```bash
lake exe cache get
bash scripts/verify.sh
```

The script builds `LSM` and runs [Gate.lean](scripts/Gate.lean) on **21 theorem/statement pairs**: 9 general-spin targets and 12 earlier spin-1/2 targets. It checks exact statement names and rejects dependencies on axioms other than `propext`, `Classical.choice` and `Quot.sound`. It also prints the axioms of the original spectral-filter lemma. To audit the meaning of the statements, compare the [model definitions](LSM/Spec/General.lean), [shared definitions](LSM/Spec/Defs.lean) and QICLean's [ground-space and gap definitions](https://github.com/LionSR/QICLean/blob/476c99ebf3866f2ef16565926945b9892886720e/QICLean/ManyBody/Hamiltonian/GroundSpace.lean) with the paper.

## Reproduce the numerical checks

The four `results_*.json` files in [ed_check](ed_check/) contain the data used in the paper. With Python 3, NumPy, SciPy and Matplotlib installed, regenerate the two figures and the LaTeX table without running any diagonalizations:

```bash
cd ed_check
python make_figs.py
```

This writes `fig_rates.pdf`, `fig_ed.pdf` and `ed_table.tex` in the repository root. For a fresh calculation, run the following **from `ed_check/` in a separate checkout** (this overwrites the supplied JSON):

```bash
python ed_check_current.py sector --Lmax 18 --nrand 6 --out results_sector.json
python ed_check_current.py cut --Lmax 8 --nrand 4 --out results_cut.json
python ed_check_general.py results_general.json
python ed_competing.py 0.93 1.9 18 results_competing.json
python make_figs.py
```

The three test sets include 761 spin-1/2 ring instances, 253 full-space cut instances and 688 general-coupling instances with unique ground states. The fourth script compares low-lying levels in magnetization sectors 0, 1 and 2 on rings and open chains. These are finite-size numerical checks, not proofs of the large-size limits. The older `SUMMARY.md` and `make_table.py` refer to the original T3.1 study only.

## Acknowledgment and license

AI agents found the current-fluctuation argument using the author's problem statement and earlier results. They also produced the Lean proofs, numerical scripts and a draft of the manuscript. The author is responsible for the work.

[Apache-2.0](LICENSE)
