import Mathlib

/-!
# The sine–Gaussian filter

`gfilt b ω = (2/π) ∫_0^∞ e^{-t²/(4b²)} sin(ωt)/t dt` equals `erf(bω)`; we need
`gfilt b ω ≤ 1`, `1 - gfilt b ω ≤ e^{-b²ω²}` for `ω ≥ 0`, and the Gaussian-weighted growth integral
`∫_0^∞ e^{-t²/(4b²)} (e^{vt} - 1)/t dt ≤ 2 v b √π e^{v²b²}`.
-/

open MeasureTheory Set

namespace LSM

/-- The sine–Gaussian filter `(2/π) ∫_0^∞ e^{-t²/(4b²)} sin(ωt)/t dt` (`= erf(bω)`). -/
noncomputable def gfilt (b ω : ℝ) : ℝ :=
  (2 / Real.pi) * ∫ t in Ioi (0 : ℝ), Real.exp (-(t ^ 2 / (4 * b ^ 2))) * (Real.sin (ω * t) / t)

private noncomputable def weight (b t : ℝ) := Real.exp (-(t ^ 2 / (4 * b ^ 2)))

private lemma weight_eq (b t : ℝ) :
    weight b t = Real.exp (-(1 / (4 * b ^ 2)) * t ^ 2) := by
  unfold weight
  congr 1
  ring

private lemma weight_pos (b t : ℝ) : 0 < weight b t := Real.exp_pos _

private lemma weight_integrable {b : ℝ} (hb : 0 < b) : Integrable (weight b) := by
  rw [funext (weight_eq b)]
  exact integrable_exp_neg_mul_sq (by positivity)

private lemma sqrt_pi_div_coeff {b : ℝ} (hb : 0 < b) :
    Real.sqrt (Real.pi / (1 / (4 * b ^ 2))) = 2 * b * Real.sqrt Real.pi := by
  rw [one_div, div_inv_eq_mul, Real.sqrt_mul Real.pi_pos.le,
    show 4 * b ^ 2 = (2 * b) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  ring

private lemma weight_integral {b : ℝ} (hb : 0 < b) :
    (∫ t, weight b t) = 2 * b * Real.sqrt Real.pi := by
  simp_rw [weight_eq, integral_gaussian]
  exact sqrt_pi_div_coeff hb

theorem integrableOn_gauss_sin_div {b : ℝ} (hb : 0 < b) (ω : ℝ) :
    IntegrableOn (fun t => Real.exp (-(t ^ 2 / (4 * b ^ 2))) * (Real.sin (ω * t) / t)) (Ioi 0) := by
  apply ((weight_integrable hb).mul_const |ω|).integrableOn.mono' (by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change ‖weight b t * (Real.sin (ω * t) / t)‖ ≤ weight b t * |ω|
  have ht' : 0 < t := ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (weight_pos _ _), abs_div, abs_of_pos ht']
  apply mul_le_mul_of_nonneg_left _ (weight_pos _ _).le
  apply (div_le_iff₀ ht').2
  simpa [abs_mul, abs_of_pos ht'] using (Real.abs_sin_le_abs (x := ω * t))

/-- Take the real part of the Gaussian integral with imaginary linear coefficient. -/
private lemma gaussian_cos_integral {a : ℝ} (ha : 0 < a) (u : ℝ) :
    (∫ t : ℝ, Real.exp (-a * t ^ 2) * Real.cos (u * t)) =
      Real.sqrt (Real.pi / a) * Real.exp (-(u ^ 2 / (4 * a))) := by
  let c : ℂ := u * Complex.I
  let f := fun t : ℝ => Complex.exp (-(a : ℂ) * (t : ℂ) ^ 2 + c * t + 0)
  have hint : Integrable f := integrable_cexp_quadratic (b := (a : ℂ)) ha c 0
  have hre (t : ℝ) : (f t).re = Real.exp (-a * t ^ 2) * Real.cos (u * t) := by
    simp [f, c, Complex.exp_re, ← Complex.ofReal_pow, Complex.mul_re, Complex.mul_im]
  have hpow : ((Real.pi : ℂ) / a) ^ (1 / 2 : ℂ) = (Real.sqrt (Real.pi / a) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  have hc : 0 - c ^ 2 / (4 * -(a : ℂ)) = ((-(u ^ 2 / (4 * a)) : ℝ) : ℂ) := by
    dsimp [c]
    push_cast
    rw [mul_pow, Complex.I_sq]
    ring
  calc
    _ = ∫ t, RCLike.re (f t) := by simp only [RCLike.re_eq_complex_re, hre]
    _ = (∫ t, f t).re := integral_re hint
    _ = _ := by
      dsimp only [f]
      rw [integral_cexp_quadratic (by simpa using ha : (-(a : ℂ)).re < 0), neg_neg,
        hpow, hc, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma weight_cos_Ioi {b : ℝ} (hb : 0 < b) (u : ℝ) :
    (∫ t in Ioi (0 : ℝ), weight b t * Real.cos (u * t)) =
      b * Real.sqrt Real.pi * Real.exp (-(b ^ 2 * u ^ 2)) := by
  have heven (t : ℝ) : weight b |t| * Real.cos (u * |t|) = weight b t * Real.cos (u * t) := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · simp [abs_of_nonpos ht, weight]
  have hhalf := integral_comp_abs (f := fun t => weight b t * Real.cos (u * t))
  simp only [heven] at hhalf
  have hfull : (∫ t, weight b t * Real.cos (u * t)) =
      2 * b * Real.sqrt Real.pi * Real.exp (-(b ^ 2 * u ^ 2)) := by
    have he : u ^ 2 / (4 * (1 / (4 * b ^ 2))) = b ^ 2 * u ^ 2 := by
      field_simp [hb.ne']
    simp_rw [weight_eq]
    rw [gaussian_cos_integral (a := 1 / (4 * b ^ 2)) (by positivity) u, sqrt_pi_div_coeff hb, he]
  rw [hfull] at hhalf
  linarith

private lemma integral_cos_scaled (ω : ℝ) {t : ℝ} (ht : t ≠ 0) :
    (∫ u in (0 : ℝ)..ω, Real.cos (u * t)) = Real.sin (ω * t) / t := by
  rw [intervalIntegral.integral_comp_mul_right Real.cos ht, integral_cos]
  simp [div_eq_mul_inv, mul_comm]

/-- Write the sine quotient as an integral of cosines and apply Fubini. -/
private lemma sine_filter_integral {b ω : ℝ} (hb : 0 < b) (hω : 0 ≤ ω) :
    (∫ t in Ioi (0 : ℝ), weight b t * (Real.sin (ω * t) / t)) =
      (b * Real.sqrt Real.pi) * ∫ u in (0 : ℝ)..ω, Real.exp (-(b ^ 2 * u ^ 2)) := by
  let f (t u : ℝ) := weight b t * Real.cos (u * t)
  have hint : Integrable (Function.uncurry f)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc 0 ω))) := by
    have hg : IntegrableOn (weight b) (Ioi (0 : ℝ)) := (weight_integrable hb).integrableOn
    apply (hg.comp_fst (volume.restrict (Ioc 0 ω))).mono'
    · dsimp [Function.uncurry, f, weight]
      fun_prop
    · apply ae_of_all
      intro p
      change ‖weight b p.1 * Real.cos (p.2 * p.1)‖ ≤ weight b p.1
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (weight_pos _ _)]
      exact mul_le_of_le_one_right (weight_pos _ _).le (Real.abs_cos_le_one _)
  calc
    _ = ∫ t in Ioi (0 : ℝ), ∫ u in Ioc 0 ω, f t u := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [← integral_cos_scaled ω (ne_of_gt ht), intervalIntegral.integral_of_le hω,
        ← integral_const_mul]
    _ = ∫ u in Ioc 0 ω, ∫ t in Ioi (0 : ℝ), f t u := integral_integral_swap hint
    _ = _ := by
      simp_rw [f, weight_cos_Ioi hb, integral_const_mul, intervalIntegral.integral_of_le hω]

private noncomputable def profile (b u : ℝ) := Real.exp (-(b ^ 2 * u ^ 2))
private noncomputable def tailScale (b : ℝ) := (2 / Real.pi) * (b * Real.sqrt Real.pi)

private lemma profile_integrable {b : ℝ} (hb : 0 < b) : Integrable (profile b) := by
  change Integrable (fun u : ℝ => Real.exp (-(b ^ 2 * u ^ 2)))
  simpa only [neg_mul] using integrable_exp_neg_mul_sq (b := b ^ 2) (by positivity)

private lemma profile_mass {b : ℝ} (hb : 0 < b) :
    tailScale b * (∫ u in Ioi (0 : ℝ), profile b u) = 1 := by
  simp_rw [profile, ← neg_mul, integral_gaussian_Ioi]
  rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq hb.le]
  calc
    _ = (Real.sqrt Real.pi) ^ 2 / Real.pi := by
      unfold tailScale
      field_simp [hb.ne', Real.pi_ne_zero]
    _ = 1 := by rw [Real.sq_sqrt Real.pi_pos.le, div_self Real.pi_ne_zero]

/-- The filter deficit is the normalized tail of a Gaussian. -/
private lemma one_sub_gfilt_eq {b ω : ℝ} (hb : 0 < b) (hω : 0 ≤ ω) :
    1 - gfilt b ω = tailScale b * ∫ u in Ioi ω, profile b u := by
  have hs : gfilt b ω = tailScale b * ∫ u in (0 : ℝ)..ω, profile b u := by
    change (2 / Real.pi) * (∫ t in Ioi (0 : ℝ), weight b t * (Real.sin (ω * t) / t)) = _
    rw [sine_filter_integral hb hω]
    exact (mul_assoc ..).symm
  rw [hs, ← intervalIntegral.integral_Ioi_sub_Ioi (profile_integrable hb).integrableOn hω,
    mul_sub, profile_mass hb]
  ring

theorem gfilt_le_one {b ω : ℝ} (hb : 0 < b) (hω : 0 ≤ ω) : gfilt b ω ≤ 1 := by
  apply sub_nonneg.mp
  rw [one_sub_gfilt_eq hb hω]
  exact mul_nonneg (by unfold tailScale; positivity) (integral_nonneg fun _ => (Real.exp_pos _).le)

theorem one_sub_gfilt_le {b ω : ℝ} (hb : 0 < b) (hω : 0 ≤ ω) :
    1 - gfilt b ω ≤ Real.exp (-(b ^ 2 * ω ^ 2)) := by
  have hshift : (∫ s in Ioi (0 : ℝ), profile b (s + ω)) = ∫ u in Ioi ω, profile b u := by
    have hs : (fun s : ℝ => s + ω) ⁻¹' Ioi ω = Ioi (0 : ℝ) := by ext; simp
    rw [← hs]
    exact (measurePreserving_add_right volume ω).setIntegral_preimage_emb
      (Homeomorph.addRight ω).measurableEmbedding (profile b) (Ioi ω)
  have htail : (∫ u in Ioi ω, profile b u) ≤ profile b ω * ∫ s in Ioi (0 : ℝ), profile b s := by
    rw [← hshift, ← integral_const_mul]
    refine setIntegral_mono_on ((profile_integrable hb).comp_add_right ω).integrableOn
      ((profile_integrable hb).const_mul _).integrableOn measurableSet_Ioi fun s hs => ?_
    simp only [profile, ← Real.exp_add, Real.exp_le_exp]
    nlinarith only [mul_nonneg (sq_nonneg b) (mul_nonneg (le_of_lt hs) hω)]
  calc
    1 - gfilt b ω = tailScale b * ∫ u in Ioi ω, profile b u := one_sub_gfilt_eq hb hω
    _ ≤ tailScale b * (profile b ω * ∫ s in Ioi (0 : ℝ), profile b s) :=
      mul_le_mul_of_nonneg_left htail (by unfold tailScale; positivity)
    _ = _ := by rw [mul_left_comm, profile_mass hb, mul_one, profile]

private lemma weight_shift {b : ℝ} (hb : 0 < b) (v t : ℝ) :
    weight b t * Real.exp (v * t) = Real.exp (v ^ 2 * b ^ 2) * weight b (t - 2 * v * b ^ 2) := by
  simp only [weight, ← Real.exp_add]
  congr 1
  field_simp [hb.ne']
  ring

private lemma weight_exp_integrable {b : ℝ} (hb : 0 < b) (v : ℝ) :
    Integrable (fun t => weight b t * Real.exp (v * t)) := by
  simp_rw [weight_shift hb]
  exact ((weight_integrable hb).comp_sub_right _).const_mul _

private lemma abs_expm1_div_le (v : ℝ) {t : ℝ} (ht : 0 < t) :
    |(Real.exp (v * t) - 1) / t| ≤ |v| * Real.exp (|v| * t) := by
  have h (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
    simpa [← Complex.ofReal_exp, ← Complex.ofReal_sub, ← Complex.ofReal_one, Real.norm_eq_abs] using
      Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 1
  rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
  calc
    _ ≤ |v * t| * Real.exp |v * t| := h _
    _ = _ := by rw [abs_mul, abs_of_pos ht]; ring

private lemma weighted_expm1_bound (b v : ℝ) {t : ℝ} (ht : 0 < t) :
    ‖weight b t * ((Real.exp (v * t) - 1) / t)‖ ≤
      |v| * (weight b t * Real.exp (|v| * t)) := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (weight_pos _ _), mul_left_comm |v|]
  exact mul_le_mul_of_nonneg_left (abs_expm1_div_le v ht) (weight_pos _ _).le

theorem integrableOn_gauss_expm1_div {b : ℝ} (hb : 0 < b) (v : ℝ) :
    IntegrableOn (fun t => Real.exp (-(t ^ 2 / (4 * b ^ 2))) * ((Real.exp (v * t) - 1) / t))
      (Ioi 0) := by
  apply ((weight_exp_integrable hb |v|).const_mul |v|).integrableOn.mono' (by fun_prop)
  exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht => weighted_expm1_bound b v ht

theorem integral_gauss_expm1_div_le {b v : ℝ} (hb : 0 < b) (hv : 0 ≤ v) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(t ^ 2 / (4 * b ^ 2))) * ((Real.exp (v * t) - 1) / t) ≤
      2 * v * b * Real.sqrt Real.pi * Real.exp (v ^ 2 * b ^ 2) := by
  have hint := (weight_exp_integrable hb v).const_mul v
  calc
    _ ≤ ∫ t in Ioi (0 : ℝ), v * (weight b t * Real.exp (v * t)) := by
      refine setIntegral_mono_on (integrableOn_gauss_expm1_div hb v) hint.integrableOn
        measurableSet_Ioi fun t ht => (le_abs_self _).trans ?_
      simpa only [weight, Real.norm_eq_abs, abs_of_nonneg hv] using weighted_expm1_bound b v ht
    _ ≤ ∫ t : ℝ, v * (weight b t * Real.exp (v * t)) :=
      setIntegral_le_integral hint (ae_of_all _ fun t =>
        mul_nonneg hv (mul_nonneg (weight_pos _ _).le (Real.exp_pos _).le))
    _ = _ := by
      simp_rw [weight_shift hb, integral_const_mul]
      rw [integral_sub_right_eq_self (weight b), weight_integral hb]
      ring

end LSM
