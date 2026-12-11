import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import QICLean.ManyBody.Hamiltonian.GroundSpace

/-!
# Definitions for the locked statement of T3.1 (CM-06, shard 3)

Spin-1/2 ring of `L` sites. A configuration is `σ : Fin L → Fin 2` with `0` = spin up and `1` = spin down;
operators are matrices indexed by configurations, entry `(σ, τ)` meaning `⟨σ| O |τ⟩`. Everything the targets
depend on is defined here explicitly so that it can be read against `shard3.tex`, Sec. "LSM for the exchange
class". The ground space and the gap condition are QICLean's `ManyBody.groundSpace` and `ManyBody.IsGapped`:
`IsGapped H E₀ Δ` says the eigenspace at `E₀` is nonzero and every other eigenvalue is real and `≥ E₀ + Δ`, so a
target of the form `IsGapped H E₀ Δ → … → Δ ≤ B` bounds the actual gap above the (unique) ground line by `B`.
-/

open Matrix Complex

namespace LSM.Spec

/-- Configurations of the ring: `σ j = 0` is spin up at site `j`, `σ j = 1` spin down. -/
abbrev Config (L : ℕ) := Fin L → Fin 2

/-- Flip the spin at site `j`. -/
def flipAt {L : ℕ} (j : Fin L) (σ : Config L) : Config L := Function.update σ j (σ j + 1)

/-- `S^z_j = σ^z_j / 2`, diagonal: `+1/2` on spin up, `-1/2` on spin down. -/
noncomputable def Sz {L : ℕ} (j : Fin L) : Matrix (Config L) (Config L) ℂ :=
  Matrix.diagonal fun σ => if σ j = 0 then (1 / 2 : ℂ) else -(1 / 2 : ℂ)

/-- `S^x_j = σ^x_j / 2`: `⟨σ|S^x_j|τ⟩ = 1/2` exactly when `τ` is `σ` with the spin at `j` flipped. -/
noncomputable def Sx {L : ℕ} (j : Fin L) : Matrix (Config L) (Config L) ℂ :=
  fun σ τ => if τ = flipAt j σ then (1 / 2 : ℂ) else 0

/-- `S^y_j = σ^y_j / 2` with `σ^y = [[0, -i], [i, 0]]` in the basis (up, down):
`⟨up|S^y|down⟩ = -i/2`, `⟨down|S^y|up⟩ = i/2`. -/
noncomputable def Sy {L : ℕ} (j : Fin L) : Matrix (Config L) (Config L) ℂ :=
  fun σ τ => if τ = flipAt j σ then (if σ j = 0 then -I / 2 else I / 2) else 0

/-- Ring distance `d_L(i, j) = min(|j - i|, L - |j - i|)`, using subtraction modulo `L` in `Fin L`. -/
def ringDist {L : ℕ} (i j : Fin L) : ℕ := min (j - i).val (i - j).val

/-- The exchange Hamiltonian of the class `𝔥_α(C)`:
`H_L = ∑_{i<j} [J^z(d_L(i,j)) S^z_i S^z_j + J^⊥(d_L(i,j)) (S^x_i S^x_j + S^y_i S^y_j)]`. -/
noncomputable def exchangeH (L : ℕ) (Jz Jp : ℕ → ℝ) : Matrix (Config L) (Config L) ℂ :=
  ∑ i : Fin L, ∑ j : Fin L,
    if i < j then
      ((Jz (ringDist i j) : ℂ) • (Sz i * Sz j) + (Jp (ringDist i j) : ℂ) • (Sx i * Sx j + Sy i * Sy j))
    else 0

/-- The decay envelope of `𝔥_α(C)`: `|J^z(r)| + |J^⊥(r)| ≤ C r^{-α}` for every distance `r ≥ 1`. -/
def InClass (α C : ℝ) (Jz Jp : ℕ → ℝ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → |Jz r| + |Jp r| ≤ C * (r : ℝ) ^ (-α)

/-- `ζ(α) = ∑_{r ≥ 1} r^{-α}` (real; summable for `α > 1`). -/
noncomputable def zeta (α : ℝ) : ℝ := ∑' r : ℕ, ((r : ℝ) + 1) ^ (-α)

/-- `b_α = 2^{α-1} π²`. -/
noncomputable def bconst (α : ℝ) : ℝ := (2 : ℝ) ^ (α - 1) * Real.pi ^ 2

/-- `𝒥 = C ζ(α)`. -/
noncomputable def Jcal (α C : ℝ) : ℝ := C * zeta α

/-- `G = b_α C / 2`. -/
noncomputable def Gconst (α C : ℝ) : ℝ := bconst α * C / 2

/-- At ring size `L`, the ground space at `E₀` is a single line and the gap above it is at least `Δ > 0`
(so `E₀` is the ground energy). -/
def UniqueGapped (L : ℕ) (Jz Jp : ℕ → ℝ) (E₀ Δ : ℝ) : Prop :=
  0 < Δ ∧ ManyBody.IsGapped (exchangeH L Jz Jp) E₀ Δ ∧
    Module.finrank ℂ (ManyBody.groundSpace (exchangeH L Jz Jp) E₀) = 1

/-- A uniformly gapped unique ground state (UGUGS) for a fixed family: there are `Δ > 0` and `M₀` such that at
every even size `L = 2M ≥ 2M₀` the ground line is unique with gap at least `Δ`. -/
def HasUGUGS (Jz Jp : ℕ → ℝ) : Prop :=
  ∃ Δ : ℝ, ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∃ E₀ : ℝ, UniqueGapped (2 * M) Jz Jp E₀ Δ

/-- Transverse twist coefficients `a_r = J^⊥(d(r)) (1 - cos(2π r / L))` for `0 < r < L`, `a_0 = 0`. -/
noncomputable def twistCoeff (L : ℕ) (Jp : ℕ → ℝ) (r : ℕ) : ℝ :=
  if r = 0 ∨ L ≤ r then 0 else Jp (min r (L - r)) * (1 - Real.cos (2 * Real.pi * r / L))

/-- `B_F = L⁻¹ ∑_n |â_n|` with `â_n = ∑_{r<L} a_r e^{-2πi n r / L}`. -/
noncomputable def BF (L : ℕ) (Jp : ℕ → ℝ) : ℝ :=
  (L : ℝ)⁻¹ * ∑ n ∈ Finset.range L,
    ‖∑ r ∈ Finset.range L, (twistCoeff L Jp r : ℂ) * Complex.exp (-(2 * Real.pi * I * n * r / L))‖

end LSM.Spec
