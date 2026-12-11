import LSM.T31.BFAuxVariation

/-! # T3.1(iv): `L B_F → 0` for eventually monotone one-sign transverse tails -/

open Finset Filter LSM.Spec
open scoped Topology

namespace LSM

open BFAux

private lemma size_mul_BF_eq {L : ℕ} (hL : 0 < L) (Jp : ℕ → ℝ) :
    (L : ℝ) * BF L Jp = ∑ n ∈ range L, ‖coeff (twistCoeff L Jp) L n‖ := by
  rw [BF, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hL.ne'), one_mul]
  simp_rw [coeff_eq]

/-- Any quadratic polynomial in `log x` is negligible against a positive power. -/
private lemma log_bound_tendsto {β : ℝ} (hβ : 0 < β) (k : ℝ) :
    Tendsto (fun x : ℝ => (1 + k * (1 + Real.log x)^2) / x^β) atTop (𝓝 0) := by
  have h₀ : Tendsto (fun x : ℝ => 1 / x^β) atTop (𝓝 0) := by
    exact (tendsto_rpow_atTop hβ).inv_tendsto_atTop.congr (fun x => by simp [one_div])
  have h₁ : Tendsto (fun x : ℝ => Real.log x / x^β) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hβ).tendsto_div_nhds_zero
  have h₂ : Tendsto (fun x : ℝ => (Real.log x)^2 / x^β) atTop (𝓝 0) := by
    simpa only [Real.rpow_two] using (isLittleO_log_rpow_rpow_atTop 2 hβ).tendsto_div_nhds_zero
  convert h₀.add (((h₀.add (h₁.const_mul 2)).add h₂).const_mul k) using 1
  · ext x; ring
  · simp

theorem t31_iv_BF_tendsto : LSM.Spec.T31_iv_BF_tendsto := by
  intro α C s R Jz Jp u hα hα₂ hC hJ hR hs htail hu
  let c := C * bconst α
  let k : ℝ := 16 * R
  have hbound : Tendsto (fun x : ℝ => c * ((1 + k * (1 + Real.log x)^2) / x^(α-1)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (log_bound_tendsto (sub_pos.mpr hα) k).const_mul c
  have hsize : Tendsto (fun M : ℕ => ((2*M : ℕ) : ℝ)) atTop atTop := by
    push_cast
    exact tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hbound.comp hsize) ?_ ?_
  · filter_upwards with M
    unfold BF; positivity
  · filter_upwards [eventually_ge_atTop R] with M hM
    let L := 2*M
    let A := c * (L : ℝ)^(-α)
    have hpos : 0 < L := by dsimp [L]; omega
    have hL : (0 : ℝ) < L := by exact_mod_cast hpos
    have hlog : 0 ≤ 1 + Real.log L := by
      have h₁ : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
      linarith [Real.log_nonneg h₁]
    have hA (r : ℕ) : |twistCoeff L Jp r| ≤ A := abs_twistCoeff_le hα hα₂ hC hJ r
    have hV := variation_twist_le hR hM hs htail hu hA
    have hp : (L : ℝ) * (L : ℝ)^(-α) = ((L : ℝ)^(α-1))⁻¹ := calc
      _ = (L : ℝ)^(1 + -α) := by rw [Real.rpow_add hL, Real.rpow_one]
      _ = _ := by rw [← Real.rpow_neg hL.le]; congr 1; ring
    change (L : ℝ) * BF L Jp ≤ c * ((1 + k * (1 + Real.log L)^2) / (L : ℝ)^(α-1))
    rw [size_mul_BF_eq hpos]
    calc
      _ ≤ (L : ℝ) * A + 2 * (L * variation (twistCoeff L Jp) L) * (1 + Real.log L) :=
        sum_norm_coeff_le _ hpos (twistCoeff_zero _) (by simp [twistCoeff]) (fun r _ => hA r)
      _ ≤ (L : ℝ) * A + 2 * (L * (8 * R * A * (1 + Real.log L))) * (1 + Real.log L) := by
        gcongr
      _ = c * (1 + k * (1 + Real.log L)^2) * ((L : ℝ) * (L : ℝ)^(-α)) := by
        dsimp only [A,k]; ring
      _ = _ := by rw [hp]; ring

end LSM
