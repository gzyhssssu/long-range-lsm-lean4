import LSM.Core.Analysis

/-! # An ℓ¹ Fourier estimate from discrete variation

For a real sequence with vanishing endpoint values, summation by parts bounds the
nonzero Fourier modes in terms of its total variation. -/

open Finset Complex

namespace LSM.BFAux

noncomputable def variation (a : ℕ → ℝ) (L : ℕ) : ℝ :=
  ∑ r ∈ range L, |a (r + 1) - a r|

lemma variation_nonneg (a : ℕ → ℝ) (L : ℕ) : 0 ≤ variation a L := by
  unfold variation
  exact sum_nonneg fun _ _ => abs_nonneg _

private noncomputable def root (L n : ℕ) : ℂ :=
  exp (I * ((-(2 * Real.pi * n / L) : ℝ) : ℂ))

private lemma norm_root (L n : ℕ) : ‖root L n‖ = 1 :=
  norm_exp_I_mul_ofReal _

noncomputable def coeff (a : ℕ → ℝ) (L n : ℕ) : ℂ :=
  ∑ r ∈ range L, (a r : ℂ) * root L n ^ r

lemma coeff_eq (a : ℕ → ℝ) (L n : ℕ) : coeff a L n =
    ∑ r ∈ range L, (a r : ℂ) * exp (-(2 * Real.pi * I * n * r / L)) := by
  apply sum_congr rfl
  intro r _
  congr 1
  unfold root
  rw [← Complex.exp_mul_natCast]
  congr 1
  push_cast
  ring

private lemma coeff_trivial (a : ℕ → ℝ) (L n : ℕ) {A : ℝ}
    (hA : ∀ r ∈ range L, |a r| ≤ A) : ‖coeff a L n‖ ≤ L * A := by
  calc ‖coeff a L n‖ ≤ ∑ r ∈ range L, ‖(a r : ℂ) * root L n ^ r‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ range L, A := sum_le_sum fun r hr => by
      simpa only [norm_mul, norm_pow, norm_root, one_pow, mul_one, norm_real, Real.norm_eq_abs]
        using hA r hr
    _ = _ := by simp

/-- Discrete summation by parts. Endpoint terms vanish, so no condition on `w ^ L`
   is needed. -/
private lemma by_parts (a : ℕ → ℝ) (L : ℕ) (w : ℂ) (h0 : a 0 = 0) (hL : a L = 0) :
    (1 - w) * (∑ r ∈ range L, (a r : ℂ) * w ^ r) =
      ∑ r ∈ range L, ((a (r+1) - a r : ℝ) : ℂ) * w ^ (r+1) := by
  have shift := sum_range_succ' (fun r => (a r : ℂ) * w ^ r) L
  rw [sum_range_succ] at shift
  simp only [h0, hL, ofReal_zero, zero_mul, add_zero] at shift
  rw [sub_mul, one_mul]
  nth_rw 1 [shift]
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro r _
  push_cast
  rw [pow_succ]
  ring

private lemma norm_chord_mul_coeff_le (a : ℕ → ℝ) (L n : ℕ) (h0 : a 0 = 0) (hL : a L = 0) :
    ‖1 - root L n‖ * ‖coeff a L n‖ ≤ variation a L := by
  rw [← norm_mul, coeff, by_parts a L _ h0 hL]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro r _
  simp only [norm_mul, norm_pow, norm_root, one_pow, mul_one, norm_real, Real.norm_eq_abs,
    le_refl]

/-- Jordan's inequality gives a lower bound on the chord at frequency `n`,
   in terms of its distance from zero modulo `L`. -/
private lemma min_le_chord (L n : ℕ) (hL : 0 < L) (hn : n ≤ L) :
    ((min n (L - n) : ℕ) : ℝ) ≤ L * ‖1 - root L n‖ := by
  let d := min n (L - n)
  have hd : 2 * d ≤ L := by dsimp [d]; omega
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hd' : 2 * (d : ℝ) ≤ L := by exact_mod_cast hd
  have hangle : Real.pi * d / L ≤ Real.pi / 2 := by
    apply (div_le_iff₀ hL').2
    nlinarith [mul_le_mul_of_nonneg_left hd' Real.pi_pos.le]
  have hJ : 2 * (d : ℝ) / L ≤ Real.sin (Real.pi * d / L) := by
    convert Real.mul_le_sin (by positivity) hangle using 1
    field_simp
  have he : Real.sin (Real.pi * n / L) = Real.sin (Real.pi * d / L) := by
    dsimp [d]
    rcases min_choice n (L - n) with h | h <;> rw [h]
    rw [Nat.cast_sub hn, show Real.pi * (L - n) / L = Real.pi - Real.pi * n / L by field_simp,
      Real.sin_pi_sub]
  rw [norm_sub_rev, root, norm_exp_I_mul_ofReal_sub_one,
    show -(2 * Real.pi * n / L) / 2 = -(Real.pi * n / L) by ring, Real.sin_neg, he,
    Real.norm_eq_abs, mul_neg, abs_neg,
    abs_of_nonneg (mul_nonneg (by norm_num) ((by positivity : 0 ≤ 2 * (d : ℝ) / L).trans hJ))]
  change (d : ℝ) ≤ _
  nlinarith [(div_le_iff₀ hL').mp hJ, (by positivity : 0 ≤ (d : ℝ))]

private lemma coeff_le_reciprocals (a : ℕ → ℝ) {L n : ℕ} (hn0 : 0 < n) (hnL : n < L)
    (h0 : a 0 = 0) (hL : a L = 0) :
    ‖coeff a L n‖ ≤ (L * variation a L) * ((n : ℝ)⁻¹ + ((L - n : ℕ) : ℝ)⁻¹) := by
  let d := min n (L - n)
  have hd : 0 < d := by dsimp [d]; omega
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h : (d : ℝ) * ‖coeff a L n‖ ≤ L * variation a L := calc
    _ ≤ (L * ‖1 - root L n‖) * ‖coeff a L n‖ :=
      mul_le_mul_of_nonneg_right (min_le_chord L n (by omega) hnL.le) (norm_nonneg _)
    _ = (L : ℝ) * (‖1 - root L n‖ * ‖coeff a L n‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_chord_mul_coeff_le a L n h0 hL) (by positivity)
  calc
    ‖coeff a L n‖ ≤ (L * variation a L) * (d : ℝ)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hd']
      rwa [mul_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) (variation_nonneg ..))
      dsimp [d]
      rcases min_choice n (L - n) with h | h <;> rw [h]
      · exact le_add_of_nonneg_right (by positivity)
      · exact le_add_of_nonneg_left (by positivity)

/-- Bound a (possibly shorter) harmonic sum at scale `L`. -/
lemma sum_inv_succ_le {k L : ℕ} (hk : k ≤ L) :
    (∑ r ∈ range k, ((r + 1 : ℕ) : ℝ)⁻¹) ≤ 1 + Real.log L := by
  calc _ ≤ ∑ r ∈ range L, ((r + 1 : ℕ) : ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg (range_mono hk) (fun _ _ _ => by positivity)
    _ ≤ _ := by simpa only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
                  using harmonic_le_one_add_log L

/-- ℓ¹ norm of the unnormalized DFT bounded by the zero-mode estimate and the
   variation estimate on all nonzero frequencies. -/
lemma sum_norm_coeff_le (a : ℕ → ℝ) {L : ℕ} (hpos : 0 < L) (h0 : a 0 = 0) (hL : a L = 0)
    {A : ℝ} (hA : ∀ r ∈ range L, |a r| ≤ A) :
    (∑ n ∈ range L, ‖coeff a L n‖) ≤ L * A + 2 * (L * variation a L) * (1 + Real.log L) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  let B : ℝ := (k+1 : ℕ) * variation a (k+1)
  have hB : 0 ≤ B := mul_nonneg (by positivity) (variation_nonneg ..)
  let f := fun i : ℕ => ((i+1 : ℕ) : ℝ)⁻¹
  have hsum : (∑ i ∈ range k, (f i + f (k - 1 - i))) ≤ 2 * (1 + Real.log (k + 1 : ℕ)) := by
    rw [sum_add_distrib, sum_range_reflect]
    linarith [sum_inv_succ_le (Nat.le_succ k)]
  rw [sum_range_succ']
  calc _ ≤ (∑ i ∈ range k, B * (f i + f (k - 1 - i))) + (k + 1 : ℕ) * A := by
          apply add_le_add _ (coeff_trivial a _ _ hA)
          apply sum_le_sum
          intro i hi
          have hi' := mem_range.mp hi
          have hh := coeff_le_reciprocals a (n := i+1) (L := k+1) (by omega) (by omega) h0 hL
          simpa only [f, B, show k - 1 - i + 1 = k + 1 - (i+1) by omega] using hh
    _ ≤ B * (2 * (1 + Real.log (k + 1 : ℕ))) + (k + 1 : ℕ) * A := by
          rw [← mul_sum]
          exact add_le_add (mul_le_mul_of_nonneg_left hsum hB) le_rfl
    _ = _ := by dsimp [B]; ring

end LSM.BFAux
