import LSM.Spec.General
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Power sums and the general-spin ring corollary

The rate estimates use an integral comparison, the harmonic bound and convergence of
p-series. For exclusion and the open-chain limit it suffices to use Cesàro convergence.
-/

namespace LSM.Gen

open LSM.Spec.Gen LSM.Spec Filter Finset

/-- The open-chain power sum is a Cesàro mean of a sequence converging to zero. -/
theorem powerSum_limit {α : ℝ} (hα : 1 < α) :
    Tendsto (fun L : ℕ => (L : ℝ)⁻¹ * ∑ d ∈ Icc 1 (L - 1), (d : ℝ) ^ (2 - 2 * α))
      atTop (nhds 0) := by
  have hp : 2 - 2 * α < 0 := by linarith
  have ht : Tendsto (fun d : ℕ => (d : ℝ) ^ (2 - 2 * α)) atTop (nhds 0) := by
    simpa only [Function.comp_def, neg_neg] using
      (tendsto_rpow_neg_atTop (neg_pos.mpr hp)).comp tendsto_natCast_atTop_atTop
  refine ht.cesaro.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with L hL
  rw [Nat.range_eq_Icc_zero_sub_one _ hL, ← insert_Icc_add_one_left_eq_Icc (Nat.zero_le _),
    Nat.zero_add, sum_insert (by simp), Nat.cast_zero, Real.zero_rpow hp.ne, zero_add]

/-- The right-endpoint sum is bounded by the integral from zero, including when the
integrand is singular at zero. -/
private theorem powerSum_integral (M : ℕ) {p : ℝ} (hp : -1 < p) (hp' : p ≤ 0) :
    ∑ d ∈ Icc 1 M, (d : ℝ) ^ p ≤ (M : ℝ) ^ (p + 1) / (p + 1) := by
  have ha : AntitoneOn (fun x : ℝ => x ^ p) (Set.Ioc 0 (0 + (M : ℝ))) :=
    (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos hp').mono Set.Ioc_subset_Ioi_self
  have hi := ha.sum_le_integral_of_integrableOn (by
    rw [← intervalIntegrable_iff_integrableOn_Icc_of_le (by positivity)]
    exact intervalIntegral.intervalIntegrable_rpow' hp)
  simp only [zero_add] at hi
  rw [integral_rpow (Or.inl hp), Real.zero_rpow (by linarith : p + 1 ≠ 0), sub_zero,
    range_eq_Ico, sum_Ico_add' (fun i : ℕ => (i : ℝ) ^ p) 0 M 1, zero_add,
    Ico_add_one_right_eq_Icc] at hi
  exact hi

/-- Bounds for all three regimes, with a constant independent of the ring size. -/
private theorem powerSum_bounds {α : ℝ} (hα : 1 < α) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ M : ℕ, 1 ≤ M →
      let L := ((2 * M : ℕ) : ℝ)
      let s := ∑ d ∈ Icc 1 M, (d : ℝ) ^ (2 - 2 * α)
      (α < 3 / 2 → s ≤ D * L ^ (2 - 2 * α + 1)) ∧
      (α = 3 / 2 → s ≤ D * Real.log L) ∧
      (3 / 2 < α → s ≤ D) := by
  rcases lt_trichotomy α (3 / 2) with ha | ha | ha
  · have hp : -1 < 2 - 2 * α := by linarith
    have hp' : 0 < 2 - 2 * α + 1 := by linarith
    refine ⟨(2 - 2 * α + 1)⁻¹, by positivity, fun M _ =>
      ⟨fun _ => ?_, fun h => (ha.ne h).elim, fun h => (ha.not_gt h).elim⟩⟩
    rw [inv_mul_eq_div]
    exact (powerSum_integral M hp (by linarith)).trans
      (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (by omega)) hp'.le) hp'.le)
  · refine ⟨2, by norm_num, fun M hM =>
      ⟨fun h => (h.ne ha).elim, fun _ => ?_, fun h => (h.ne' ha).elim⟩⟩
    have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hsum := harmonic_le_one_add_log M
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hsum
    simp only [show 2 - 2 * α = -1 by linarith, Real.rpow_neg_one, Nat.cast_mul, Nat.cast_ofNat]
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_nonneg hM', Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  · have hs : Summable (fun d : ℕ => (d : ℝ) ^ (2 - 2 * α)) :=
      Real.summable_nat_rpow.mpr (by linarith)
    exact ⟨_, tsum_nonneg (fun _ => by positivity), fun M _ =>
      ⟨fun h => (ha.not_gt h).elim, fun h => (ha.ne' h).elim,
        fun _ => hs.sum_le_tsum _ (fun _ _ => by positivity)⟩⟩

private noncomputable def ringCoeff (n : ℕ) (α C : ℝ) : ℝ :=
  8 * Real.pi ^ 2 * Kspin n * C ^ 2 * ((n : ℝ) ^ 2 * C * zeta α) ^ 2

private theorem ringCoeff_nonneg (n : ℕ) (α C : ℝ) : 0 ≤ ringCoeff n α C := by
  unfold ringCoeff Kspin
  positivity

/-- Substitute the uniform strength estimate in the finite-size inequality. -/
private theorem gap_fourth_bound (hb : RingBound) {n M : ℕ} {α C E₀ Δ : ℝ} {Jz Jp : ℕ → ℝ}
    (hn : Odd n) (hM : 1 ≤ M) (hα : 1 < α) (hC : 0 < C) (hJ : InClass α C Jz Jp)
    (hg : UniqueGap (pairH n (L := 2 * M) (ringC Jz) (ringC Jp)) E₀ Δ) :
    Δ ^ 4 ≤ ringCoeff n α C / ((2 * M : ℕ) : ℝ) *
      ∑ d ∈ Icc 1 M, (d : ℝ) ^ (2 - 2 * α) := by
  obtain ⟨hS, h⟩ := hb n M α C Jz Jp hn hM hα hC hJ
  exact (h _ E₀ Δ hS hg).2

private theorem fourth_root_bound {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : x ^ 4 ≤ a * b) : x ≤ a ^ (1 / 4 : ℝ) * b ^ (1 / 4 : ℝ) := by
  rw [← Real.mul_rpow ha hb, one_div,
    Real.le_rpow_inv_iff_of_pos hx (mul_nonneg ha hb) (by norm_num)]
  exact_mod_cast h

/-- The three gap rates follow by taking fourth roots of the corresponding sum bounds. -/
theorem ringRates_of_bound (hb : RingBound) : RingRates := by
  intro n α C hn hα hC
  obtain ⟨D, hD, hs⟩ := powerSum_bounds hα
  let A := ringCoeff n α C
  have hA : 0 ≤ A := ringCoeff_nonneg n α C
  refine ⟨(A * D) ^ (1 / 4 : ℝ), ?_⟩
  intro M Jz Jp E₀ Δ hM hJ hg
  let L := ((2 * M : ℕ) : ℝ)
  have hL : 1 ≤ L := by unfold L; exact_mod_cast (show 1 ≤ 2 * M by omega)
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have step (f : ℝ) (hf : 0 ≤ f) (hsum : ∑ d ∈ Icc 1 M, (d : ℝ) ^ (2 - 2 * α) ≤ D * f) :
      Δ ≤ (A * D) ^ (1 / 4 : ℝ) * (f / L) ^ (1 / 4 : ℝ) := by
    apply fourth_root_bound hg.1.le (by positivity) (by positivity)
    calc
      Δ ^ 4 ≤ A / L * ∑ d ∈ Icc 1 M, (d : ℝ) ^ (2 - 2 * α) :=
        gap_fourth_bound hb hn hM hα hC hJ hg
      _ ≤ A / L * (D * f) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = A * D * (f / L) := by ring
  obtain ⟨h₁, h₂, h₃⟩ := hs M hM
  refine ⟨fun ha => ?_, fun ha => step _ (Real.log_nonneg hL) (h₂ ha), fun ha => ?_⟩
  · have h := step (L ^ (2 - 2 * α + 1)) (by positivity) (h₁ ha)
    rw [Real.rpow_add_one hLp.ne', mul_div_cancel_right₀ _ hLp.ne', ← Real.rpow_mul hLp.le,
      show (2 - 2 * α) * (1 / 4) = -(α - 1) / 2 by ring] at h
    exact h
  · have h := step 1 zero_le_one (by simpa only [mul_one] using h₃ ha)
    rw [one_div L, Real.inv_rpow hLp.le, ← Real.rpow_neg hLp.le] at h
    exact h

/-- Even for size-dependent profiles the right-hand side tends to zero for `α > 1`. -/
theorem ringExclusion_of_bound (hb : RingBound) : RingExclusion := by
  rintro n α C Jz Jp hn hα hC hJ ⟨Δ, M₀, hgap⟩
  obtain ⟨_, hg₀⟩ := hgap M₀ le_rfl
  have hlim := (powerSum_limit hα).const_mul (ringCoeff n α C)
  rw [mul_zero] at hlim
  obtain ⟨L₀, hsmall⟩ := eventually_atTop.mp (hlim.eventually_lt_const (pow_pos hg₀.1 4))
  let M := max M₀ (max 1 L₀)
  have hM : 1 ≤ M := by unfold M; omega
  obtain ⟨E₀, hg⟩ := hgap M (le_max_left _ _)
  apply (hsmall (2 * M) (by unfold M; omega)).not_ge
  rw [← mul_assoc, ← div_eq_mul_inv]
  refine (gap_fourth_bound hb hn hM hα hC (hJ M) hg).trans ?_
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (by omega)) (fun _ _ _ => by positivity))
    (div_nonneg (ringCoeff_nonneg n α C) (by positivity))

end LSM.Gen
