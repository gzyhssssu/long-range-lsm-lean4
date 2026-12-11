import LSM.Spec.Statements
import Mathlib

/-!
# Spin calculus on amplitude functions

Basic definitions shared by all T3.1 files. Amplitudes are plain functions `Config L → ℂ`;
`Matrix.mulVec` connects them to the locked matrices `Sx`, `Sy`, `Sz`, `exchangeH`.

Conventions: `flipAt j σ` flips site `j`; `zv a = ⟨a|S^z|a⟩`; `yv a` is the `S^y` coefficient
`⟨a|S^y|a+1⟩`; `hop a b` is the matrix element of `K_ij = S^x_iS^x_j + S^y_iS^y_j` between
`σ` and `flipAt i (flipAt j σ)` when `σ i = a`, `σ j = b` (with `i ≠ j`).
-/

open Matrix Complex Finset
open LSM.Spec

namespace LSM

variable {L : ℕ}

/-- `⟨φ, χ⟩ = ∑ σ, conj (φ σ) * χ σ`. -/
noncomputable def ip (φ χ : Config L → ℂ) : ℂ := ∑ σ, star (φ σ) * χ σ

/-- `⟨a|S^z|a⟩`. -/
noncomputable def zv (a : Fin 2) : ℂ := if a = 0 then 1 / 2 else -(1 / 2)

/-- `⟨a|S^y|a+1⟩`. -/
noncomputable def yv (a : Fin 2) : ℂ := if a = 0 then -I / 2 else I / 2

/-- Matrix element of `K_ij` for spins `a = σ i`, `b = σ j`. -/
noncomputable def hop (a b : Fin 2) : ℂ := if a = b then 0 else 1 / 2

/-- `⟨φ| S^z_i S^z_j |φ⟩`. -/
noncomputable def zz (φ : Config L → ℂ) (i j : Fin L) : ℂ :=
  ∑ σ, zv (σ i) * zv (σ j) * (star (φ σ) * φ σ)

/-- `⟨φ| K_ij |φ⟩` for `i ≠ j`. -/
noncomputable def kk (φ : Config L → ℂ) (i j : Fin L) : ℂ :=
  ∑ σ, hop (σ i) (σ j) * (star (φ σ) * φ (flipAt i (flipAt j σ)))

/-- The transverse correlation matrix `G_ij = 2 Re ⟨ψ|S^x_i S^x_j|ψ⟩`
(`= 1/2` on the diagonal for a unit vector). -/
noncomputable def G (ψ : Config L → ℂ) (i j : Fin L) : ℝ :=
  (∑ σ, star (ψ σ) * ψ (flipAt i (flipAt j σ))).re / 2

/-- Number of down spins. -/
def ndown (σ : Config L) : ℕ := (univ.filter fun k => σ k = 1).card

theorem flipAt_apply_self (j : Fin L) (σ : Config L) : flipAt j σ j = σ j + 1 := by
  exact Function.update_self ..

theorem flipAt_apply_of_ne {i j : Fin L} (h : i ≠ j) (σ : Config L) : flipAt j σ i = σ i := by
  exact Function.update_of_ne h ..

theorem flipAt_flipAt (j : Fin L) (σ : Config L) : flipAt j (flipAt j σ) = σ := by
  funext k
  by_cases h : k = j
  · subst k
    simp only [flipAt_apply_self]
    exact (show ∀ a : Fin 2, a + 1 + 1 = a by decide) _
  · simp [flipAt_apply_of_ne h]

theorem flipAt_comm (i j : Fin L) (σ : Config L) :
    flipAt i (flipAt j σ) = flipAt j (flipAt i σ) := by
  by_cases h : i = j
  · subst j; rfl
  funext k
  by_cases hi : k = i
  · subst k
    simp [flipAt_apply_self, flipAt_apply_of_ne h]
  by_cases hj : k = j
  · subst k
    simp [flipAt_apply_self, flipAt_apply_of_ne hi]
  · simp [flipAt_apply_of_ne hi, flipAt_apply_of_ne hj]

theorem flipAt_involutive (j : Fin L) : Function.Involutive (flipAt j) :=
  flipAt_flipAt j

theorem Sx_mulVec (j : Fin L) (ψ : Config L → ℂ) :
    Sx j *ᵥ ψ = fun σ => (1 / 2 : ℂ) * ψ (flipAt j σ) := by
  funext σ
  simp [Matrix.mulVec, dotProduct, Sx, ite_mul]

theorem Sy_mulVec (j : Fin L) (ψ : Config L → ℂ) :
    Sy j *ᵥ ψ = fun σ => yv (σ j) * ψ (flipAt j σ) := by
  funext σ
  simp [Matrix.mulVec, dotProduct, Sy, yv, ite_mul]

theorem Sz_mulVec (j : Fin L) (ψ : Config L → ℂ) :
    Sz j *ᵥ ψ = fun σ => zv (σ j) * ψ σ := by
  funext σ
  exact Matrix.mulVec_diagonal _ _ _

private lemma hop_eq_xy (a b : Fin 2) :
    hop a b = (1 / 2 : ℂ) * (1 / 2) + yv a * yv b := by
  fin_cases a <;> fin_cases b <;> norm_num [hop, yv, div_mul_div_comm, Complex.I_mul_I]

private lemma transverse_mulVec {i j : Fin L} (h : i ≠ j) (ψ : Config L → ℂ) (σ : Config L) :
    ((Sx i * Sx j + Sy i * Sy j) *ᵥ ψ) σ = hop (σ i) (σ j) * ψ (flipAt i (flipAt j σ)) := by
  simp only [Matrix.add_mulVec, Pi.add_apply, ← Matrix.mulVec_mulVec, Sx_mulVec, Sy_mulVec,
    flipAt_apply_of_ne h.symm, flipAt_comm j i, hop_eq_xy]
  ring

/-- The action of the exchange Hamiltonian on amplitudes. -/
theorem exchangeH_mulVec (Jz Jp : ℕ → ℝ) (ψ : Config L → ℂ) :
    exchangeH L Jz Jp *ᵥ ψ = fun σ => ∑ i : Fin L, ∑ j : Fin L,
      if i < j then
        ((Jz (ringDist i j) : ℂ) * (zv (σ i) * zv (σ j)) * ψ σ +
          (Jp (ringDist i j) : ℂ) * hop (σ i) (σ j) * ψ (flipAt i (flipAt j σ)))
      else 0 := by
  classical
  funext σ
  simp only [exchangeH, Matrix.sum_mulVec, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hij
  · rw [Matrix.add_mulVec, Pi.add_apply, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Pi.smul_apply, Pi.smul_apply, transverse_mulVec hij.ne, ← Matrix.mulVec_mulVec,
      Sz_mulVec, Sz_mulVec]
    simp only [smul_eq_mul]
    ring
  · simp

/-- The energy of an amplitude, bond by bond. -/
theorem ip_exchangeH (Jz Jp : ℕ → ℝ) (φ : Config L → ℂ) :
    ip φ (exchangeH L Jz Jp *ᵥ φ) = ∑ i : Fin L, ∑ j : Fin L,
      if i < j then (Jz (ringDist i j) : ℂ) * zz φ i j + (Jp (ringDist i j) : ℂ) * kk φ i j
      else 0 := by
  classical
  rw [ip, exchangeH_mulVec]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i < j
  · simp only [h, ite_true, zz, kk, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ => by ring
  · simp [h]

private lemma Sx_isHermitian (j : Fin L) : (Sx j).IsHermitian := by
  refine Matrix.IsHermitian.ext fun σ τ => ?_
  have hf : σ = flipAt j τ ↔ τ = flipAt j σ := eq_comm.trans (flipAt_involutive j).eq_iff
  by_cases h : τ = flipAt j σ <;> simp [Sx, hf, h, flipAt_flipAt]

private lemma star_yv_flip (a : Fin 2) : star (yv (a + 1)) = yv a := by
  fin_cases a <;> norm_num [yv, Complex.star_def]

private lemma Sy_isHermitian (j : Fin L) : (Sy j).IsHermitian := by
  refine Matrix.IsHermitian.ext fun σ τ => ?_
  have hf : σ = flipAt j τ ↔ τ = flipAt j σ := eq_comm.trans (flipAt_involutive j).eq_iff
  change star (if σ = flipAt j τ then yv (τ j) else 0) =
    (if τ = flipAt j σ then yv (σ j) else 0)
  simp only [hf]
  split_ifs with h
  · subst τ; rw [flipAt_apply_self, star_yv_flip]
  · exact star_zero ℂ

private lemma Sz_isHermitian (j : Fin L) : (Sz j).IsHermitian := by
  apply Matrix.isHermitian_diagonal_iff.mpr
  intro σ
  by_cases h : σ j = 0 <;> simp [h, IsSelfAdjoint]

private lemma transverse_isHermitian {i j : Fin L} (h : i ≠ j) :
    (Sx i * Sx j + Sy i * Sy j).IsHermitian := by
  simp only [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    (Sx_isHermitian _).eq, (Sy_isHermitian _).eq]
  apply Matrix.mulVec_injective
  funext ψ σ
  rw [transverse_mulVec h.symm, transverse_mulVec h, flipAt_comm j i]
  simp [hop, eq_comm]

theorem exchangeH_isHermitian (Jz Jp : ℕ → ℝ) : (exchangeH L Jz Jp).IsHermitian := by
  classical
  unfold exchangeH
  refine isSelfAdjoint_sum _ fun i _ => isSelfAdjoint_sum _ fun j _ => ?_
  split_ifs with h
  · have hz : (Sz i * Sz j).IsHermitian :=
      ((Sz_isHermitian i).commute_iff (Sz_isHermitian j)).mp (Matrix.commute_diagonal _ _)
    exact (hz.smul (Complex.conj_ofReal _)).add <|
      (transverse_isHermitian h.ne).smul (Complex.conj_ofReal _)
  · exact Matrix.isHermitian_zero

end LSM
