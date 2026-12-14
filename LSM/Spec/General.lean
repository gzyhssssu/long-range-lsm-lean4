import LSM.Spec.Defs
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Locked targets: the current-fluctuation theorem for general spin, couplings and twist angles

Formal versions of Theorem 1, Corollary 1 and Corollary 2 of `lsm_all_alpha.tex`. The spin is `S = n / 2`
with `n : ℕ`. A site has the basis `k : Fin (n + 1)`, where `k` carries `S^z = n / 2 - k`; operators on `L`
sites are matrices indexed by configurations `Fin L → Fin (n + 1)`, entry `(σ, τ)` meaning `⟨σ| O |τ⟩`.
`ManyBody.groundSpace` and `ManyBody.IsGapped` are QICLean's, as in `LSM.Spec.Defs`.
-/

open Matrix Complex

namespace LSM.Spec.Gen

/-- Configurations of `L` spins `n / 2`. -/
abbrev Conf (n L : ℕ) := Fin L → Fin (n + 1)

/-- The `S^z` quantum number `n / 2 - k` of the basis state `k`. -/
noncomputable def mag (n : ℕ) (k : Fin (n + 1)) : ℝ := (n : ℝ) / 2 - (k : ℕ)

/-- One-site `S^z`. -/
noncomputable def locZ (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.diagonal fun k => (mag n k : ℂ)

/-- One-site raising operator: `S^+ |k⟩ = √(k (n + 1 - k)) |k - 1⟩`, which is
`√(S(S+1) - m(m+1)) |m + 1⟩` for `m = n / 2 - k`. -/
noncomputable def locP (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  fun a b => if (a : ℕ) + 1 = b then ((Real.sqrt ((b : ℕ) * ((n : ℝ) + 1 - (b : ℕ))) : ℝ) : ℂ) else 0

/-- One-site `S^x = (S^+ + S^-) / 2`. -/
noncomputable def locX (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (1 / 2 : ℂ) • (locP n + (locP n)ᴴ)

/-- One-site `S^y = (S^+ - S^-) / (2i)`. -/
noncomputable def locY (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (-I / 2 : ℂ) • (locP n - (locP n)ᴴ)

/-- The one-site operator `A` acting at site `j`. -/
noncomputable def onSite {n L : ℕ} (j : Fin L) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    Matrix (Conf n L) (Conf n L) ℂ :=
  fun σ τ => if ∀ k, k ≠ j → σ k = τ k then A (σ j) (τ j) else 0

/-- `S^x_j`, `S^y_j`, `S^z_j`. -/
noncomputable def SX {n L : ℕ} (j : Fin L) : Matrix (Conf n L) (Conf n L) ℂ := onSite j (locX n)
@[inherit_doc SX]
noncomputable def SY {n L : ℕ} (j : Fin L) : Matrix (Conf n L) (Conf n L) ℂ := onSite j (locY n)
@[inherit_doc SX]
noncomputable def SZ {n L : ℕ} (j : Fin L) : Matrix (Conf n L) (Conf n L) ℂ := onSite j (locZ n)

/-- The bond term `h_ij = J^z_ij S^z_i S^z_j + J^⊥_ij (S^x_i S^x_j + S^y_i S^y_j)`. -/
noncomputable def bond (n : ℕ) {L : ℕ} (Jz Jp : Fin L → Fin L → ℝ) (i j : Fin L) :
    Matrix (Conf n L) (Conf n L) ℂ :=
  (Jz i j : ℂ) • (SZ i * SZ j) + (Jp i j : ℂ) • (SX i * SX j + SY i * SY j)

/-- `H = ∑_{i<j} h_ij`, with couplings that may depend on position. -/
noncomputable def pairH (n : ℕ) {L : ℕ} (Jz Jp : Fin L → Fin L → ℝ) : Matrix (Conf n L) (Conf n L) ℂ :=
  ∑ i : Fin L, ∑ j : Fin L, if i < j then bond n Jz Jp i j else 0

/-- Symmetric couplings. -/
def Symm {L : ℕ} (Jc : Fin L → Fin L → ℝ) : Prop := ∀ i j, Jc i j = Jc j i

open scoped Matrix.Norms.L2Operator in
/-- `J` bounds the interaction strength at every site: `∑_{j ≠ i} ‖h_ij‖ ≤ J` (operator norm) for all `i`. -/
def Strength (n : ℕ) {L : ℕ} (Jz Jp : Fin L → Fin L → ℝ) (J : ℝ) : Prop :=
  ∀ i : Fin L, ∑ j ∈ Finset.univ.erase i, ‖bond n Jz Jp i j‖ ≤ J

/-- The ground space of `H` at `E₀` is a line and the gap above it is at least `Δ > 0`. -/
def UniqueGap {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (E₀ Δ : ℝ) : Prop :=
  0 < Δ ∧ ManyBody.IsGapped H E₀ Δ ∧ Module.finrank ℂ (ManyBody.groundSpace H E₀) = 1

/-- `⟨ψ| O |ψ⟩`. -/
noncomputable def expect {ι : Type*} [Fintype ι] (ψ : ι → ℂ) (O : Matrix ι ι ℂ) : ℂ :=
  ∑ σ, star (ψ σ) * (O *ᵥ ψ) σ

/-- `ψ` is a unit vector with `H ψ = E₀ ψ`. -/
def IsGroundVec {ι : Type*} [Fintype ι] (H : Matrix ι ι ℂ) (E₀ : ℝ) (ψ : ι → ℂ) : Prop :=
  ∑ σ, ‖ψ σ‖ ^ 2 = 1 ∧ H *ᵥ ψ = (E₀ : ℂ) • ψ

/-- The twist `U = exp(i ∑_j θ_j S^z_j)`. -/
noncomputable def twist (n : ℕ) {L : ℕ} (θ : Fin L → ℝ) : Matrix (Conf n L) (Conf n L) ℂ :=
  Matrix.diagonal fun σ => Complex.exp (I * ((∑ j, θ j * mag n (σ j) : ℝ) : ℂ))

/-- The LSM angles `θ_j = 2π j / L` for sites numbered `j = 1, …, L`. -/
noncomputable def lsmAngle (L : ℕ) (j : Fin L) : ℝ := 2 * Real.pi * (((j : ℕ) : ℝ) + 1) / L

/-- `ε = ½ ⟨U† H U + U H U†⟩ - E₀` in the state `ψ`. -/
noncomputable def twistEnergy {ι : Type*} [Fintype ι] (H U : Matrix ι ι ℂ) (E₀ : ℝ) (ψ : ι → ℂ) : ℝ :=
  (1 / 2) * (expect ψ (Uᴴ * H * U + U * H * Uᴴ)).re - E₀

/-- `W = ∑_{i ≠ j} (J^⊥_ij)² · 2 (1 - cos(θ_i - θ_j))`, over ordered pairs (diagonal terms vanish). -/
noncomputable def Wsum {L : ℕ} (Jp : Fin L → Fin L → ℝ) (θ : Fin L → ℝ) : ℝ :=
  ∑ i, ∑ j, Jp i j ^ 2 * (2 * (1 - Real.cos (θ i - θ j)))

/-- `K_S = 192 S⁴ (1 + S)` with `S = n / 2`; it is `18` for spin `1/2`. -/
noncomputable def Kspin (n : ℕ) : ℝ := 192 * ((n : ℝ) / 2) ^ 4 * (1 + (n : ℝ) / 2)

/-- Ring couplings: a profile evaluated at the ring distance. -/
def ringC {L : ℕ} (Jc : ℕ → ℝ) (i j : Fin L) : ℝ := Jc (ringDist i j)

/-- Open-chain envelope `|J^z_ij| + |J^⊥_ij| ≤ C |i - j|^{-α}` for `i ≠ j`. -/
def OpenClass {L : ℕ} (α C : ℝ) (Jz Jp : Fin L → Fin L → ℝ) : Prop :=
  ∀ i j : Fin L, i ≠ j → |Jz i j| + |Jp i j| ≤ C * |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| ^ (-α)

/-- A family of rings (profiles may depend on the size) with a uniformly gapped unique ground state at all
large even sizes `L = 2 M`. -/
def HasUGUGS (n : ℕ) (Jz Jp : ℕ → ℕ → ℝ) : Prop :=
  ∃ Δ : ℝ, ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∃ E₀ : ℝ,
    UniqueGap (pairH n (L := 2 * M) (ringC (Jz M)) (ringC (Jp M))) E₀ Δ

/-! ## Targets -/

/-- **Theorem 1.** For every spin, every `L`, symmetric couplings, angles `θ`, and every `Δ > 0` below the gap of a
unique ground state `ψ`: the twist expectation value `z` is real, `Δ (1 - |z|²) ≤ ε`, and `ε ≤ K_S J² W / Δ³`. -/
def Main : Prop :=
  ∀ (n L : ℕ) (Jz Jp : Fin L → Fin L → ℝ) (J : ℝ) (θ : Fin L → ℝ) (E₀ Δ : ℝ) (ψ : Conf n L → ℂ),
    Symm Jz → Symm Jp → Strength n Jz Jp J →
    UniqueGap (pairH n Jz Jp) E₀ Δ → IsGroundVec (pairH n Jz Jp) E₀ ψ →
    (expect ψ (twist n θ)).im = 0 ∧
    Δ * (1 - ‖expect ψ (twist n θ)‖ ^ 2) ≤ twistEnergy (pairH n Jz Jp) (twist n θ) E₀ ψ ∧
    twistEnergy (pairH n Jz Jp) (twist n θ) E₀ ψ ≤ Kspin n * J ^ 2 / Δ ^ 3 * Wsum Jp θ

/-- **Corollary 1, bound.** Half-odd-integer spin (`n` odd), rings with even `L = 2 M ≥ 2`, `α > 1`, arbitrary signs:
`z_L = 0`, the strength is at most `4 S² C ζ(α) = n² C ζ(α)`, and
`Δ⁴ ≤ (8 π² K_S C² J² / L) ∑_{d=1}^{L/2} d^{2 - 2α}`. -/
def RingBound : Prop :=
  ∀ (n M : ℕ) (α C : ℝ) (Jz Jp : ℕ → ℝ), Odd n → 1 ≤ M → 1 < α → 0 < C → InClass α C Jz Jp →
    Strength n (L := 2 * M) (ringC Jz) (ringC Jp) ((n : ℝ) ^ 2 * C * zeta α) ∧
    ∀ (J E₀ Δ : ℝ), Strength n (L := 2 * M) (ringC Jz) (ringC Jp) J →
      UniqueGap (pairH n (L := 2 * M) (ringC Jz) (ringC Jp)) E₀ Δ →
      (∀ ψ, IsGroundVec (pairH n (L := 2 * M) (ringC Jz) (ringC Jp)) E₀ ψ →
        expect ψ (twist n (lsmAngle (2 * M))) = 0) ∧
      Δ ^ 4 ≤ 8 * Real.pi ^ 2 * Kspin n * C ^ 2 * J ^ 2 / ((2 * M : ℕ) : ℝ) *
        ∑ d ∈ Finset.Icc 1 M, (d : ℝ) ^ (2 - 2 * α)

/-- **Corollary 1, rates.** The gap bound is `O(L^{-(α-1)/2})` for `1 < α < 3/2`, `O((log L / L)^{1/4})` at `α = 3/2`
and `O(L^{-1/4})` for `α > 3/2`, with a constant that depends only on the spin, `α` and `C`. -/
def RingRates : Prop :=
  ∀ (n : ℕ) (α C : ℝ), Odd n → 1 < α → 0 < C → ∃ B : ℝ, ∀ (M : ℕ) (Jz Jp : ℕ → ℝ) (E₀ Δ : ℝ),
    1 ≤ M → InClass α C Jz Jp → UniqueGap (pairH n (L := 2 * M) (ringC Jz) (ringC Jp)) E₀ Δ →
    (α < 3 / 2 → Δ ≤ B * ((2 * M : ℕ) : ℝ) ^ (-(α - 1) / 2)) ∧
    (α = 3 / 2 → Δ ≤ B * (Real.log ((2 * M : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ)) ^ (1 / 4 : ℝ)) ∧
    (3 / 2 < α → Δ ≤ B * ((2 * M : ℕ) : ℝ) ^ (-(1 / 4) : ℝ))

/-- **Corollary 1, exclusion.** For half-odd-integer spin no family of rings with `1/r^α` envelope, `α > 1`, has a
uniformly gapped unique ground state, whatever the signs, even if the profile depends on the size. -/
def RingExclusion : Prop :=
  ∀ (n : ℕ) (α C : ℝ) (Jz Jp : ℕ → ℕ → ℝ), Odd n → 1 < α → 0 < C → (∀ M, InClass α C (Jz M) (Jp M)) →
    ¬ HasUGUGS n Jz Jp

/-- **General profiles.** The same exclusion for a fixed summable profile with `L⁻¹ ∑_{d ≤ L/2} d² J^⊥(d)² → 0`. -/
def SummableExclusion : Prop :=
  ∀ (n : ℕ) (Jz Jp : ℕ → ℝ), Odd n → Summable (fun r => |Jz r| + |Jp r|) →
    Filter.Tendsto (fun M : ℕ => ((2 * M : ℕ) : ℝ)⁻¹ * ∑ d ∈ Finset.Icc 1 M, (d : ℝ) ^ 2 * Jp d ^ 2)
      Filter.atTop (nhds 0) →
    ¬ HasUGUGS n (fun _ => Jz) (fun _ => Jp)

/-- **Corollary 2, bound.** Open chains, any spin, position-dependent couplings with envelope `C |i - j|^{-α}`:
the strength is at most `n² C ζ(α)` and `1 - |z_L|² ≤ (8 π² K_S C² J² / (Δ⁴ L)) ∑_{d=1}^{L-1} d^{2 - 2α}`. -/
def OpenBound : Prop :=
  ∀ (n L : ℕ) (α C : ℝ) (Jz Jp : Fin L → Fin L → ℝ), 1 ≤ L → 1 < α → 0 < C →
    Symm Jz → Symm Jp → OpenClass α C Jz Jp →
    Strength n Jz Jp ((n : ℝ) ^ 2 * C * zeta α) ∧
    ∀ (J E₀ Δ : ℝ) (ψ : Conf n L → ℂ), Strength n Jz Jp J →
      UniqueGap (pairH n Jz Jp) E₀ Δ → IsGroundVec (pairH n Jz Jp) E₀ ψ →
      1 - ‖expect ψ (twist n (lsmAngle L))‖ ^ 2 ≤
        8 * Real.pi ^ 2 * Kspin n * C ^ 2 * J ^ 2 / (Δ ^ 4 * L) *
          ∑ d ∈ Finset.Icc 1 (L - 1), (d : ℝ) ^ (2 - 2 * α)

/-- **Corollary 2, limit.** On open chains with a unique ground state and gap at least `Δ`, `z_L → +1` as `L → ∞`,
uniformly over all couplings in the class. -/
def OpenLimit : Prop :=
  ∀ (n : ℕ) (α C Δ : ℝ), 1 < α → 0 < C → 0 < Δ → ∀ η : ℝ, 0 < η → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    ∀ (Jz Jp : Fin L → Fin L → ℝ) (E₀ : ℝ) (ψ : Conf n L → ℂ),
      Symm Jz → Symm Jp → OpenClass α C Jz Jp →
      UniqueGap (pairH n Jz Jp) E₀ Δ → IsGroundVec (pairH n Jz Jp) E₀ ψ →
      ‖expect ψ (twist n (lsmAngle L)) - 1‖ < η

/-- **Bridge to the spin-1/2 definitions.** For `n = 1` the ring Hamiltonian is `LSM.Spec.exchangeH`. -/
def SpinHalf : Prop :=
  ∀ (L : ℕ) (Jz Jp : ℕ → ℝ), pairH 1 (L := L) (ringC Jz) (ringC Jp) = exchangeH L Jz Jp

/-- **Spin 1/2 in the original definitions.** No UGUGS for any `α > 1` and arbitrary exchange signs. -/
def SpinHalfExclusion : Prop :=
  ∀ (α C : ℝ) (Jz Jp : ℕ → ℝ), 1 < α → 0 < C → InClass α C Jz Jp → ¬ LSM.Spec.HasUGUGS Jz Jp

end LSM.Spec.Gen
