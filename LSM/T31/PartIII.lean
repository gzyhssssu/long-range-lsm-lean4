import LSM.T31.Common
import LSM.Core.Gauge

/-! # T3.1(iii): sign gauges give `δ ≤ C √(b_α ζ(α)) L^{(1-α)/2}` -/

open Finset
open LSM.Spec

namespace LSM

theorem t31_iii : LSM.Spec.T31_iii := by
  intro M α C Jz Jp E₀ Δ η hM hα hα2 hC hJ hη hJη hU
  obtain ⟨ψ, hg⟩ := exists_groundData hU
  have hΔ := hg.pos
  have hz := zeta_pos hα
  have hb : 0 < bconst α := by unfold bconst; positivity
  have : NeZero (2 * M) := ⟨by omega⟩
  set Lr : ℝ := ((2 * M : ℕ) : ℝ) with hLr
  have hL : 0 < Lr := by rw [hLr]; exact_mod_cast (show 0 < 2 * M by omega)
  set K₁ := C * bconst α * Lr ^ (-α) with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hηsq : ∀ i, η i * η i = 1 := fun i => by rcases hη i with h | h <;> rw [h] <;> norm_num
  have hpt : ∀ i j : Fin (2 * M), |twistCoeff (2 * M) Jp (j - i).val| * |G ψ i j| ≤
      K₁ * (η i * η j * G ψ i j) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [sub_self, Fin.val_zero, twistCoeff_zero, abs_zero, zero_mul, hηsq, one_mul, hg.G_self]
      positivity
    · have hnn := hg.gauge_nonneg η hη hJη hij
      have habs : |G ψ i j| = η i * η j * G ψ i j := by
        have h1 : |η i * η j| = 1 := by
          rcases hη i with h | h <;> rcases hη j with h' | h' <;> rw [h, h'] <;> norm_num
        rw [← abs_of_nonneg hnn, abs_mul, h1, one_mul]
      rw [habs]
      exact mul_le_mul_of_nonneg_right (abs_twistCoeff_le hα hα2 hC hJ _) hnn
  have hQ := hg.quad_le hα hC hJ η
  have hη2 : ∑ k, η k ^ 2 = Lr := by
    simp [sq, hηsq, hLr]
  have h1 := hg.twist_abs_le hM
  have h2 : Δ ≤ (1 / 2) * (K₁ * (2 * (C * zeta α) / Δ * Lr)) := by
    refine le_trans h1 ?_
    gcongr
    calc ∑ i : Fin (2 * M), ∑ j : Fin (2 * M), |twistCoeff (2 * M) Jp (j - i).val| * |G ψ i j|
        ≤ ∑ i : Fin (2 * M), ∑ j : Fin (2 * M), K₁ * (η i * η j * G ψ i j) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
      _ = K₁ * ∑ k, ∑ l, η k * η l * G ψ k l := by simp only [Finset.mul_sum]
      _ ≤ K₁ * (2 * (C * zeta α) / Δ * Lr) := by rw [← hη2]; gcongr
  have h3 : Δ ^ 2 ≤ C ^ 2 * (bconst α * zeta α) * Lr ^ (1 - α) := by
    have e : (1 / 2) * (K₁ * (2 * (C * zeta α) / Δ * Lr)) =
        (C ^ 2 * (bconst α * zeta α) * (Lr ^ (-α) * Lr)) / Δ := by
      rw [hK₁]; field_simp
    rw [e, le_div_iff₀ hΔ] at h2
    have e2 : Lr ^ (-α) * Lr = Lr ^ (1 - α) := by
      rw [show (1 - α) = -α + 1 by ring, Real.rpow_add hL, Real.rpow_one]
    rw [e2] at h2
    nlinarith
  apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity)
  refine le_trans h3 (le_of_eq ?_)
  have e3 : (Lr ^ ((1 - α) / 2)) ^ 2 = Lr ^ (1 - α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]; norm_num
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), e3]

theorem t31_iii_noUGUGS : LSM.Spec.T31_iii_noUGUGS := by
  intro α C Jz Jp hα hα2 hC hJ hgauge
  have hy : 0 < (α - 1) / 2 := by linarith
  refine not_hasUGUGS_of_bound (fun M => ∃ η : Fin (2 * M) → ℝ,
      (∀ i, η i = 1 ∨ η i = -1) ∧ (∀ i j, i ≠ j → η i * η j * Jp (ringDist i j) ≤ 0)) hgauge
    id (fun _ h => h) _
    (tendsto_const_mul_two_mul_rpow_neg (C * Real.sqrt (bconst α * zeta α)) hy) ?_
  rintro M E₀ Δ hM ⟨η, hη, hJη⟩ hU
  have := t31_iii M α C Jz Jp E₀ Δ η hM hα hα2 hC hJ hη hJη hU
  simp only [id]
  convert this using 3
  ring

end LSM
