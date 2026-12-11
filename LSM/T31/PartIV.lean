import LSM.T31.Common
import LSM.Core.DFT
import LSM.T31.BF

/-! # T3.1(iv): `δ² ≤ L C ζ(α) B_F` and no UGUGS for regular transverse tails -/

open Finset
open LSM.Spec

namespace LSM

theorem t31_iv : LSM.Spec.T31_iv := by
  intro M α C Jz Jp E₀ Δ hM hα hα2 hC hJ hU
  obtain ⟨ψ, hg⟩ := exists_groundData hU
  have hΔ := hg.pos
  have hz := zeta_pos hα
  set Lr : ℝ := ((2 * M : ℕ) : ℝ) with hLr
  have hL : 0 < Lr := by rw [hLr]; exact_mod_cast (show 0 < 2 * M by omega)
  have htw := hg.twist_le hM
  have hdft := abs_sum_circulant_le (twistCoeff (2 * M) Jp) (G ψ) (G_symm ψ) (G_quad_nonneg ψ)
    _ (hg.quad_le hα hC hJ)
  set X := ∑ i : Fin (2 * M), ∑ j : Fin (2 * M), twistCoeff (2 * M) Jp (j - i).val * G ψ i j with hX
  set S := ∑ n ∈ range (2 * M), ‖∑ r ∈ range (2 * M), (twistCoeff (2 * M) Jp r : ℂ) *
    Complex.exp (-(2 * Real.pi * Complex.I * n * r / ((2 * M : ℕ) : ℂ)))‖ with hS
  have hBF : BF (2 * M) Jp = Lr⁻¹ * S := by rw [BF, hS]
  have hSBF : S = Lr * BF (2 * M) Jp := by rw [hBF]; field_simp
  have h1 : Δ ≤ (1 / 2) * |X| := by
    have := neg_le_abs X
    linarith
  have h2 : Δ ≤ (1 / 2) * (2 * (C * zeta α) / Δ * S) := le_trans h1 (by gcongr)
  have h3 : Δ ≤ (Lr * C * zeta α * BF (2 * M) Jp) / Δ := by
    calc Δ ≤ (1 / 2) * (2 * (C * zeta α) / Δ * S) := h2
      _ = (Lr * C * zeta α * BF (2 * M) Jp) / Δ := by rw [hSBF]; field_simp
  rw [le_div_iff₀ hΔ] at h3
  nlinarith

theorem t31_iv_monotone_noUGUGS : LSM.Spec.T31_iv_monotone_noUGUGS := by
  intro α C s R₀ Jz Jp u hα hα2 hC hJ hR₀ hs hJp hu
  have hT := t31_iv_BF_tendsto α C s R₀ Jz Jp u hα hα2 hC hJ hR₀ hs hJp hu
  refine not_hasUGUGS_of_bound (fun _ => True) (fun N => ⟨max N 2, le_max_left _ _, le_max_right _ _,
    trivial⟩) (fun Δ => Δ ^ 2) (fun Δ h => by positivity)
    (fun M => C * zeta α * (((2 * M : ℕ) : ℝ) * BF (2 * M) Jp)) ?_ ?_
  · simpa using hT.const_mul (C * zeta α)
  · intro M E₀ Δ hM _ hU
    have := t31_iv M α C Jz Jp E₀ Δ hM hα hα2 hC hJ hU
    linarith

end LSM
