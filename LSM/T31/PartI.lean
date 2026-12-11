import LSM.T31.Common

/-! # T3.1(i): `δ ≤ C (b_α/2)^{2/3} ζ(α)^{1/3} L^{1-2α/3}` and no UGUGS for `3/2 < α ≤ 2` -/

open Finset
open LSM.Spec

namespace LSM

/-- The cubic inequality `Δ³ ≤ ¼ (C b_α L^{-α})² L³ C ζ(α)` at a unique size. -/
theorem t31_i_cube {M : ℕ} {α C : ℝ} {Jz Jp : ℕ → ℝ} {E₀ Δ : ℝ} (hM : 2 ≤ M) (hα : 1 < α)
    (hα2 : α ≤ 2) (hC : 0 < C) (hJ : InClass α C Jz Jp) (hU : UniqueGapped (2 * M) Jz Jp E₀ Δ) :
    Δ ^ 3 ≤ (1 / 4) * (C * bconst α * ((2 * M : ℕ) : ℝ) ^ (-α)) ^ 2 * ((2 * M : ℕ) : ℝ) ^ 3 *
      (C * zeta α) := by
  obtain ⟨ψ, hg⟩ := exists_groundData hU
  have hΔ := hg.pos
  set Lr : ℝ := ((2 * M : ℕ) : ℝ) with hLr
  set K₁ := C * bconst α * Lr ^ (-α) with hK₁
  have hK₁0 : 0 ≤ K₁ := by
    have : 0 < bconst α := by unfold bconst; positivity
    positivity
  have hz := zeta_pos hα
  set s := ∑ i : Fin (2 * M), ∑ j : Fin (2 * M), |G ψ i j| with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have h1 := hg.twist_abs_le hM
  have h2 : ∑ i : Fin (2 * M), ∑ j : Fin (2 * M), |twistCoeff (2 * M) Jp (j - i).val| * |G ψ i j| ≤
      K₁ * s := by
    rw [hs, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    exact mul_le_mul_of_nonneg_right (abs_twistCoeff_le hα hα2 hC hJ _) (abs_nonneg _)
  have hcard : ((univ : Finset (Fin (2 * M))).card : ℝ) = Lr := by simp [hLr]
  have h3 : ∀ i : Fin (2 * M), (∑ j, |G ψ i j|) ^ 2 ≤ Lr * (C * zeta α / Δ) := by
    intro i
    calc (∑ j, |G ψ i j|) ^ 2 ≤ ((univ : Finset (Fin (2 * M))).card : ℝ) * ∑ j, |G ψ i j| ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ = Lr * ∑ j, G ψ i j ^ 2 := by rw [hcard]; simp [sq_abs]
      _ ≤ Lr * (C * zeta α / Δ) := by
          apply mul_le_mul_of_nonneg_left (hg.row_le hα hC hJ i); positivity
  have h4 : s ^ 2 ≤ Lr * (Lr * (Lr * (C * zeta α / Δ))) := by
    calc s ^ 2 ≤ ((univ : Finset (Fin (2 * M))).card : ℝ) * ∑ i : Fin (2 * M), (∑ j, |G ψ i j|) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ Lr * (((univ : Finset (Fin (2 * M))).card : ℝ) * (Lr * (C * zeta α / Δ))) := by
          rw [hcard]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have := Finset.sum_le_card_nsmul (univ : Finset (Fin (2 * M)))
            (fun i => (∑ j, |G ψ i j|) ^ 2) _ (fun i _ => h3 i)
          refine le_trans this (le_of_eq ?_)
          rw [nsmul_eq_mul, hcard]
      _ = Lr * (Lr * (Lr * (C * zeta α / Δ))) := by rw [hcard]
  have hΔs : Δ ≤ (1 / 2) * (K₁ * s) := le_trans h1 (by linarith)
  have hΔ2 : Δ ^ 2 ≤ (1 / 4) * K₁ ^ 2 * s ^ 2 := by
    have : Δ ^ 2 ≤ ((1 / 2) * (K₁ * s)) ^ 2 := pow_le_pow_left₀ hΔ.le hΔs 2
    nlinarith
  have hΔ3 : Δ ^ 2 ≤ (1 / 4) * K₁ ^ 2 * (Lr * (Lr * (Lr * (C * zeta α / Δ)))) := by
    calc Δ ^ 2 ≤ (1 / 4) * K₁ ^ 2 * s ^ 2 := hΔ2
      _ ≤ _ := by gcongr
  have e : (1 / 4) * K₁ ^ 2 * (Lr * (Lr * (Lr * (C * zeta α / Δ)))) =
      ((1 / 4) * K₁ ^ 2 * Lr ^ 3 * (C * zeta α)) / Δ := by
    field_simp
  rw [e, le_div_iff₀ hΔ] at hΔ3
  calc Δ ^ 3 = Δ ^ 2 * Δ := by ring
    _ ≤ _ := hΔ3

theorem t31_i : LSM.Spec.T31_i := by
  intro M α C Jz Jp E₀ Δ hM hα hα2 hC hJ hU
  have hcube := t31_i_cube hM hα hα2 hC hJ hU
  have hΔ := hU.1
  set Lr : ℝ := ((2 * M : ℕ) : ℝ) with hLr
  have hL : 0 < Lr := by rw [hLr]; exact_mod_cast (show 0 < 2 * M by omega)
  have hb : 0 < bconst α := by unfold bconst; positivity
  have hz := zeta_pos hα
  set X := C * (bconst α / 2) ^ ((2 : ℝ) / 3) * zeta α ^ ((1 : ℝ) / 3) * Lr ^ (1 - 2 * α / 3)
    with hX
  have hX0 : 0 ≤ X := by positivity
  apply le_of_pow_le_pow_left₀ (n := 3) (by norm_num) hX0
  refine le_trans hcube (le_of_eq ?_)
  -- both sides equal `C³ (b/2)² ζ L^{3-2α}`
  have r1 : ((bconst α / 2) ^ ((2 : ℝ) / 3)) ^ 3 = (bconst α / 2) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have r2 : (zeta α ^ ((1 : ℝ) / 3)) ^ 3 = zeta α := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz.le]; norm_num
  have r3 : (Lr ^ (1 - 2 * α / 3)) ^ 3 = Lr ^ (3 - 2 * α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]; congr 1; push_cast; ring
  have r4 : (Lr ^ (-α)) ^ 2 * Lr ^ 3 = Lr ^ (3 - 2 * α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le, ← Real.rpow_natCast Lr 3, ← Real.rpow_add hL]
    congr 1; push_cast; ring
  have : X ^ 3 = C ^ 3 * (bconst α / 2) ^ 2 * zeta α * Lr ^ (3 - 2 * α) := by
    rw [hX, mul_pow, mul_pow, mul_pow, r1, r2, r3]
  rw [this]
  calc (1 / 4) * (C * bconst α * Lr ^ (-α)) ^ 2 * Lr ^ 3 * (C * zeta α)
      = C ^ 3 * (bconst α / 2) ^ 2 * zeta α * ((Lr ^ (-α)) ^ 2 * Lr ^ 3) := by ring
    _ = _ := by rw [r4]

theorem t31_i_noUGUGS : LSM.Spec.T31_i_noUGUGS := by
  intro α C Jz Jp hα hα2 hC hJ
  have hy : 0 < 2 * α / 3 - 1 := by linarith
  refine not_hasUGUGS_of_bound (fun _ => True) (fun N => ⟨max N 2, le_max_left _ _, le_max_right _ _,
    trivial⟩) id (fun _ h => h) _
    (tendsto_const_mul_two_mul_rpow_neg (C * (bconst α / 2) ^ ((2 : ℝ) / 3) * zeta α ^ ((1 : ℝ) / 3)) hy)
    ?_
  intro M E₀ Δ hM _ hU
  have := t31_i M α C Jz Jp E₀ Δ hM (by linarith) hα2 hC hJ hU
  simp only [id]
  convert this using 3
  ring

end LSM
