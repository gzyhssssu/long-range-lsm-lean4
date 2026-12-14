import LSM.Gen.Geometry
import LSM.Gen.Rates

/-!
# Open-chain twist bound and limit

The estimate on the twist expectation holds for the entire path from the identity to
one full twist. For large chains the real expectation cannot cross zero along this path,
which fixes the sign of the limit.
-/

namespace LSM.Gen

open LSM.Spec.Gen LSM.Spec Matrix Complex

variable {n L : ℕ} {α C J E₀ Δ : ℝ} {Jz Jp : Fin L → Fin L → ℝ} {ψ : Conf n L → ℂ}

private noncomputable def zPath (ψ : Conf n L → ℂ) (t : ℝ) : ℂ :=
  expect ψ (twist n (fun j => t * lsmAngle L j))

/-- Reality and the uniform bound for all partial twists. -/
private theorem path_bound (hm : Main) (hL : 1 ≤ L) (hα : 1 < α) (hC : 0 < C)
    (hz : Symm Jz) (hp : Symm Jp) (h : OpenClass α C Jz Jp) (hJ : Strength n Jz Jp J)
    (hg : UniqueGap (pairH n Jz Jp) E₀ Δ) (hψ : IsGroundVec (pairH n Jz Jp) E₀ ψ)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (zPath ψ t).im = 0 ∧ 1 - ‖zPath ψ t‖ ^ 2 ≤
      8 * Real.pi ^ 2 * Kspin n * C ^ 2 * J ^ 2 / (Δ ^ 4 * L) *
        ∑ d ∈ Finset.Icc 1 (L - 1), (d : ℝ) ^ (2 - 2 * α) := by
  obtain ⟨him, hlow, hupp⟩ := hm n L Jz Jp J (fun j => t * lsmAngle L j) E₀ Δ ψ hz hp hJ hg hψ
  have hΔ := hg.1
  refine ⟨him, (mul_le_mul_iff_right₀ hΔ).mp ((hlow.trans hupp).trans ?_)⟩
  have hK : 0 ≤ Kspin n * J ^ 2 / Δ ^ 3 := by unfold Kspin; positivity
  refine (mul_le_mul_of_nonneg_left (openW hL hα hC h ht) hK).trans_eq ?_
  field_simp

/-- Corollary 2: the finite open-chain estimate at one full twist. -/
theorem openBound_of_main (hm : Main) (hb : ∀ n, BondNorm n) : OpenBound := by
  intro n L α C Jz Jp hL hα hC hz hp h
  refine ⟨openStrength (hb n) hL hα hC h, ?_⟩
  intro J E₀ Δ ψ hJ hg hψ
  simpa only [zPath, one_mul] using
    (path_bound hm hL hα hC hz hp h hJ hg hψ 1 ⟨zero_le_one, le_rfl⟩).2

private theorem continuous_zPath (ψ : Conf n L → ℂ) : Continuous (zPath ψ) := by
  unfold zPath expect twist
  simp only [mulVec_diagonal]
  fun_prop

private theorem zPath_zero (hψ : ∑ σ, ‖ψ σ‖ ^ 2 = 1) : zPath ψ 0 = 1 := by
  simpa only [zPath, expect, twist, mulVec_diagonal, zero_mul, Finset.sum_const_zero,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, Complex.star_def, Complex.conj_mul',
    Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_one] using congrArg Complex.ofReal hψ

private theorem norm_zPath_le_one (hψ : ∑ σ, ‖ψ σ‖ ^ 2 = 1) (t : ℝ) : ‖zPath ψ t‖ ≤ 1 := by
  simp only [zPath, expect, twist, mulVec_diagonal]
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [norm_mul, norm_star, Complex.norm_exp_I_mul_ofReal, one_mul, ← pow_two, hψ]

/-- A continuous real path starting at `1` stays positive if its squared modulus
has deficit strictly less than `1`. At the endpoint this also controls the distance to `1`. -/
private theorem path_close {z : ℝ → ℂ} {δ η : ℝ} (hc : Continuous z) (h0 : z 0 = 1)
    (hle : ‖z 1‖ ≤ 1) (hδ : δ < min 1 η)
    (hz : ∀ t ∈ Set.Icc (0 : ℝ) 1, (z t).im = 0 ∧ 1 - ‖z t‖ ^ 2 ≤ δ) :
    ‖z 1 - 1‖ < η := by
  obtain ⟨hδ₁, hδη⟩ := lt_min_iff.mp hδ
  have hpos : 0 < (z 1).re := by
    by_contra! hn
    have hc' : Continuous (fun t => (z t).re) := Complex.continuous_re.comp hc
    obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc' zero_le_one hc'.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (z 1).re (z 0).re from ⟨hn, by simp [h0]⟩)
    obtain ⟨him, hbound⟩ := hz t ht
    have he : z t = 0 := Complex.ext ht' him
    exact hδ₁.not_ge (by simpa [he] using hbound)
  obtain ⟨him, hbound⟩ := hz 1 ⟨zero_le_one, le_rfl⟩
  have he : z 1 = ((z 1).re : ℂ) := Complex.ext rfl him
  rw [he, Complex.norm_of_nonneg hpos.le] at hle hbound
  rw [he, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  exact (sub_le_sub_left (pow_le_of_le_one hpos.le hle (by decide : 2 ≠ 0)) 1).trans_lt
    (hbound.trans_lt hδη)

/-- Corollary 2: convergence to `+1`, uniformly in the couplings and ground vector. -/
theorem openLimit_of_main (hm : Main) (hb : ∀ n, BondNorm n) : OpenLimit := by
  intro n α C Δ hα hC _ η hη
  let J := (n : ℝ) ^ 2 * C * zeta α
  have hlim := (powerSum_limit hα).const_mul
    (8 * Real.pi ^ 2 * Kspin n * C ^ 2 * J ^ 2 / Δ ^ 4)
  rw [mul_zero] at hlim
  obtain ⟨L₀, hsmall⟩ := Filter.eventually_atTop.mp
    (hlim.eventually_lt_const (lt_min zero_lt_one hη))
  refine ⟨max 1 L₀, ?_⟩
  intro L hL Jz Jp E₀ ψ hz hp h hg hψ
  obtain ⟨hL₁, hL₀⟩ := max_le_iff.mp hL
  specialize hsmall L hL₀
  rw [← mul_assoc, ← div_eq_mul_inv, div_div] at hsmall
  have hJ := openStrength (hb n) hL₁ hα hC h
  simpa only [zPath, one_mul] using path_close (continuous_zPath ψ) (zPath_zero hψ.1)
    (norm_zPath_le_one hψ.1 1) hsmall (path_bound hm hL₁ hα hC hz hp h hJ hg hψ)

end LSM.Gen
