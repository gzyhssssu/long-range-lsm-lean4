import LSM.Core.Twist
import LSM.Core.FSum
import LSM.Core.Corr

/-! # Consequences shared by (i), (iii), (iv): capped spin-wave form, row bound, absolute twist bound -/

open Finset
open LSM.Spec

namespace LSM

variable {M : ℕ} {α C : ℝ} {Jz Jp : ℕ → ℝ} {E₀ Δ : ℝ} {ψ : Config (2 * M) → ℂ}

/-- `cᵀ G c ≤ (2 C ζ(α) / Δ) ‖c‖²`. -/
theorem GroundData.quad_le (hα : 1 < α) (hC : 0 < C) (hJ : InClass α C Jz Jp)
    (hg : GroundData (2 * M) Jz Jp E₀ Δ ψ) (c : Fin (2 * M) → ℝ) :
    ∑ k, ∑ l, c k * c l * G ψ k l ≤ (2 * (C * zeta α) / Δ) * ∑ k, c k ^ 2 := by
  have h := hg.fsum hα hC hJ c
  have hΔ := hg.pos
  rw [div_mul_eq_mul_div, le_div_iff₀ hΔ]
  linarith

/-- `∑_l G_il² ≤ C ζ(α) / Δ`. -/
theorem GroundData.row_le (hα : 1 < α) (hC : 0 < C) (hJ : InClass α C Jz Jp)
    (hg : GroundData (2 * M) Jz Jp E₀ Δ ψ) (i : Fin (2 * M)) :
    ∑ l, G ψ i l ^ 2 ≤ C * zeta α / Δ := by
  have h := row_sq_le (G ψ) (G_symm ψ) (G_quad_nonneg ψ) _ (hg.quad_le hα hC hJ) i
  rw [hg.G_self] at h
  calc ∑ l, G ψ i l ^ 2 ≤ 2 * (C * zeta α) / Δ * (1 / 2) := h
    _ = C * zeta α / Δ := by ring

/-- `Δ ≤ ½ ∑_{i,j} |a_{j-i}| |G_ij|`. -/
theorem GroundData.twist_abs_le (hM : 2 ≤ M) (hg : GroundData (2 * M) Jz Jp E₀ Δ ψ) :
    Δ ≤ (1 / 2) * ∑ i : Fin (2 * M), ∑ j : Fin (2 * M),
      |twistCoeff (2 * M) Jp (j - i).val| * |G ψ i j| := by
  have h := hg.twist_le hM
  have h2 : -(∑ i : Fin (2 * M), ∑ j : Fin (2 * M), twistCoeff (2 * M) Jp (j - i).val * G ψ i j) ≤
      ∑ i : Fin (2 * M), ∑ j : Fin (2 * M), |twistCoeff (2 * M) Jp (j - i).val| * |G ψ i j| := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← abs_mul]
    exact neg_le_abs _
  linarith

/-- A gap bound `g Δ ≤ f M` that tends to zero along sizes where it applies excludes a UGUGS. -/
theorem not_hasUGUGS_of_bound {Jz Jp : ℕ → ℝ} (P : ℕ → Prop)
    (hP : ∀ N : ℕ, ∃ M : ℕ, N ≤ M ∧ 2 ≤ M ∧ P M)
    (g : ℝ → ℝ) (hg : ∀ Δ, 0 < Δ → 0 < g Δ) (f : ℕ → ℝ)
    (hf : Filter.Tendsto f Filter.atTop (nhds 0))
    (hb : ∀ (M : ℕ) (E₀ Δ : ℝ), 2 ≤ M → P M → UniqueGapped (2 * M) Jz Jp E₀ Δ → g Δ ≤ f M) :
    ¬ HasUGUGS Jz Jp := by
  rintro ⟨Δ, M₀, h⟩
  obtain ⟨E₀', hU'⟩ := h M₀ le_rfl
  have hΔ : 0 < g Δ := hg Δ hU'.1
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hf.eventually (gt_mem_nhds hΔ))
  obtain ⟨M, hM, hM2, hPM⟩ := hP (max N M₀)
  obtain ⟨E₀, hU⟩ := h M (le_trans (le_max_right _ _) hM)
  have h1 := hb M E₀ Δ hM2 hPM hU
  have h2 := hN M (le_trans (le_max_left _ _) hM)
  linarith

/-- `K (2M)^{-y} → 0` for `y > 0`. -/
theorem tendsto_const_mul_two_mul_rpow_neg (K : ℝ) {y : ℝ} (hy : 0 < y) :
    Filter.Tendsto (fun M : ℕ => K * ((2 * M : ℕ) : ℝ) ^ (-y)) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun M : ℕ => ((2 * M : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun M => ?_) tendsto_natCast_atTop_atTop
    push_cast; linarith [(M.cast_nonneg : (0 : ℝ) ≤ M)]
  have h2 := (tendsto_rpow_neg_atTop hy).comp h1
  simpa using h2.const_mul K

end LSM
