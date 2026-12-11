import LSM.T31.Filter

/-! # T3.1(ii): no UGUGS at `α = 3/2`, explicit size bound, and the ceiling below `3/2` -/

open Finset
open LSM.Spec

namespace LSM

/-- The filtered gap inequality (paper eq. `s3-filter`), valid at every unique size and every `b > 0`. -/
theorem t31_ii_filter {M : ℕ} {α C : ℝ} {Jz Jp : ℕ → ℝ} {E₀ Δ b : ℝ} (hM : 2 ≤ M) (hα : 1 < α)
    (hα2 : α ≤ 2) (hC : 0 < C) (hJ : InClass α C Jz Jp) (hU : UniqueGapped (2 * M) Jz Jp E₀ Δ)
    (hb : 0 < b) :
    Δ ≤ Gconst α C * ((2 * M : ℕ) : ℝ) ^ (1 - α) *
      (2 * (4 * (C * zeta α)) * b / Real.sqrt Real.pi * Real.exp ((4 * (C * zeta α)) ^ 2 * b ^ 2) +
        Real.sqrt (((2 * M : ℕ) : ℝ) * (C * zeta α) / Δ) * Real.exp (-(b ^ 2 * Δ ^ 2))) := by
  obtain ⟨ψ, hg⟩ := exists_groundData hU
  set Lr : ℝ := ((2 * M : ℕ) : ℝ) with hLr
  have hL : 0 < Lr := by rw [hLr]; exact_mod_cast (show 0 < 2 * M by omega)
  have hbc : 0 < bconst α := by unfold bconst; positivity
  set K₁ := C * bconst α * Lr ^ (-α) with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  set T := 2 * (4 * (C * zeta α)) * b / Real.sqrt Real.pi * Real.exp ((4 * (C * zeta α)) ^ 2 * b ^ 2) +
        Real.sqrt (Lr * (C * zeta α) / Δ) * Real.exp (-(b ^ 2 * Δ ^ 2)) with hT
  have hrow : ∀ i : Fin (2 * M), ∑ j, |G ψ i j| ≤ T := fun i => hg.row_abs_le_filter hα hC hJ hb i
  have h1 := hg.twist_abs_le hM
  have h2 : ∑ i : Fin (2 * M), ∑ j : Fin (2 * M), |twistCoeff (2 * M) Jp (j - i).val| * |G ψ i j| ≤
      K₁ * (Lr * T) := by
    calc ∑ i : Fin (2 * M), ∑ j : Fin (2 * M), |twistCoeff (2 * M) Jp (j - i).val| * |G ψ i j|
        ≤ ∑ i : Fin (2 * M), ∑ j : Fin (2 * M), K₁ * |G ψ i j| :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (abs_twistCoeff_le hα hα2 hC hJ _) (abs_nonneg _)
      _ = K₁ * ∑ i : Fin (2 * M), ∑ j, |G ψ i j| := by simp only [Finset.mul_sum]
      _ ≤ K₁ * ∑ _i : Fin (2 * M), T := by gcongr with i; exact hrow i
      _ = K₁ * (Lr * T) := by simp [hLr]
  have e : (1 / 2) * (K₁ * (Lr * T)) = Gconst α C * Lr ^ (1 - α) * T := by
    rw [hK₁, Gconst, show (1 - α) = -α + 1 by ring, Real.rpow_add hL, Real.rpow_one]; ring
  calc Δ ≤ (1 / 2) * (K₁ * (Lr * T)) := le_trans h1 (by linarith)
    _ = _ := e

/-- `log x ≤ π x^{1/4}` for `x > 0` (from `log y ≤ y/e`). -/
theorem log_le_pi_mul_rpow_quarter {x : ℝ} (hx : 0 < x) : Real.log x ≤ Real.pi * x ^ ((1 : ℝ) / 4) := by
  have hy : 0 < x ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hx _
  have hlog : Real.log x = 4 * Real.log (x ^ ((1 : ℝ) / 4)) := by
    rw [Real.log_rpow hx]; ring
  have h1 : Real.log (x ^ ((1 : ℝ) / 4)) ≤ x ^ ((1 : ℝ) / 4) / Real.exp 1 := by
    have := Real.add_one_le_exp (Real.log (x ^ ((1 : ℝ) / 4)) - 1)
    rw [Real.exp_sub, Real.exp_log hy] at this
    linarith
  have he : (4 : ℝ) / Real.exp 1 ≤ Real.pi := by
    rw [div_le_iff₀ (Real.exp_pos 1)]
    have := Real.add_one_le_exp (1 : ℝ)
    nlinarith [Real.pi_gt_three]
  calc Real.log x = 4 * Real.log (x ^ ((1 : ℝ) / 4)) := hlog
    _ ≤ 4 * (x ^ ((1 : ℝ) / 4) / Real.exp 1) := by linarith
    _ = (4 / Real.exp 1) * x ^ ((1 : ℝ) / 4) := by ring
    _ ≤ Real.pi * x ^ ((1 : ℝ) / 4) := by gcongr

/-- `x < y^p`, `p > 0` from `x^{1/p} < y`, in the form used twice below. -/
theorem lt_rpow_of_rpow_inv_lt {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 < p)
    (h : x ^ p < y) : x < y ^ p⁻¹ := by
  have := Real.rpow_lt_rpow (Real.rpow_nonneg hx p) h (inv_pos.mpr hp)
  rwa [← Real.rpow_mul hx, mul_inv_cancel₀ hp.ne', Real.rpow_one] at this

theorem t31_ii_bound : LSM.Spec.T31_ii_bound := by
  intro M C d₀ Jz Jp E₀ hM hC hJ hU
  have hd : 0 < d₀ := hU.1
  have hα : (1 : ℝ) < 3 / 2 := by norm_num
  have hz := zeta_pos hα
  set Lr : ℝ := ((2 * M : ℕ) : ℝ) with hLr
  have hL4 : 4 ≤ Lr := by
    rw [hLr]; push_cast
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hL : 0 < Lr := by linarith
  set J := C * zeta (3 / 2) with hJdef
  have hJcal : Jcal (3 / 2) C = J := rfl
  set G := Gconst (3 / 2) C with hGdef
  have hJ0 : 0 < J := by positivity
  have hG0 : 0 < G := by rw [hGdef, Gconst, bconst]; positivity
  set v := 4 * J with hv
  have hv0 : 0 < v := by positivity
  have hlog : 0 < Real.log Lr := Real.log_pos (by linarith)
  set b := Real.sqrt (Real.log Lr) / (2 * v) with hb
  have hb0 : 0 < b := by positivity
  have hfilt := t31_ii_filter (b := b) hM hα (by norm_num) hC hJ hU hb0
  rw [hJcal]
  by_contra hcon
  push Not at hcon
  have hA : (2 * G / d₀) ^ (8 : ℝ) < Lr :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hcon
  have hB : (2 * G * Real.sqrt (J / d₀) / d₀) ^ (4 * (4 * J) ^ 2 / d₀ ^ 2) < Lr :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hcon
  -- the two thresholds
  have hA' : 2 * G / d₀ < Lr ^ ((8 : ℝ)⁻¹) := lt_rpow_of_rpow_inv_lt (by positivity) hL.le
    (by norm_num) hA
  have hp : 0 < 4 * (4 * J) ^ 2 / d₀ ^ 2 := by positivity
  have hB' : 2 * G * Real.sqrt (J / d₀) / d₀ < Lr ^ ((4 * (4 * J) ^ 2 / d₀ ^ 2)⁻¹) :=
    lt_rpow_of_rpow_inv_lt (by positivity) hL.le hp hB
  -- evaluate the filter bound at `b = √(log L)/(2v)`
  have hb2 : b ^ 2 = Real.log Lr / (4 * v ^ 2) := by
    rw [hb, div_pow, Real.sq_sqrt hlog.le]; ring
  have hexp1 : Real.exp (v ^ 2 * b ^ 2) = Lr ^ ((1 : ℝ) / 4) := by
    rw [hb2, Real.rpow_def_of_pos hL]; congr 1; field_simp
  have hexp2 : Real.exp (-(b ^ 2 * d₀ ^ 2)) = Lr ^ (-(4 * (4 * J) ^ 2 / d₀ ^ 2)⁻¹) := by
    rw [hb2, Real.rpow_def_of_pos hL, hv]; congr 1; field_simp
  have h2vb : 2 * v * b = Real.sqrt (Real.log Lr) := by
    rw [hb]; field_simp
  have hsq : Real.sqrt (Real.log Lr) / Real.sqrt Real.pi ≤ Lr ^ ((8 : ℝ)⁻¹) := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr Real.pi_pos)]
    rw [show Real.sqrt (Real.log Lr) = Real.sqrt (Real.log Lr) from rfl]
    have h1 := log_le_pi_mul_rpow_quarter hL
    have h2 : Lr ^ ((1 : ℝ) / 4) = (Lr ^ ((8 : ℝ)⁻¹)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]; norm_num
    rw [h2] at h1
    calc Real.sqrt (Real.log Lr) ≤ Real.sqrt (Real.pi * (Lr ^ ((8 : ℝ)⁻¹)) ^ 2) :=
          Real.sqrt_le_sqrt h1
      _ = Lr ^ ((8 : ℝ)⁻¹) * Real.sqrt Real.pi := by
          rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq (by positivity)]; ring
  have hsqrtL : Real.sqrt (Lr * J / d₀) = Real.sqrt Lr * Real.sqrt (J / d₀) := by
    rw [mul_div_assoc, Real.sqrt_mul hL.le]
  have hLhalf : Lr ^ (1 - (3 / 2 : ℝ)) * Real.sqrt Lr = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL]; norm_num
  -- the two terms
  have hT1 : G * Lr ^ (1 - (3 / 2 : ℝ)) *
      (2 * v * b / Real.sqrt Real.pi * Real.exp (v ^ 2 * b ^ 2)) < d₀ / 2 := by
    rw [h2vb, hexp1]
    have hle : G * Lr ^ (1 - (3 / 2 : ℝ)) *
        (Real.sqrt (Real.log Lr) / Real.sqrt Real.pi * Lr ^ ((1 : ℝ) / 4)) ≤
        G * Lr ^ (1 - (3 / 2 : ℝ)) * (Lr ^ ((8 : ℝ)⁻¹) * Lr ^ ((1 : ℝ) / 4)) := by gcongr
    have he : G * Lr ^ (1 - (3 / 2 : ℝ)) * (Lr ^ ((8 : ℝ)⁻¹) * Lr ^ ((1 : ℝ) / 4)) =
        G / Lr ^ ((8 : ℝ)⁻¹) := by
      rw [eq_div_iff (Real.rpow_pos_of_pos hL _).ne']
      rw [mul_assoc, mul_assoc, ← Real.rpow_add hL, ← Real.rpow_add hL, ← Real.rpow_add hL]
      norm_num
    have hlt : G / Lr ^ ((8 : ℝ)⁻¹) < d₀ / 2 := by
      rw [div_lt_iff₀ (Real.rpow_pos_of_pos hL _)]
      rw [div_lt_iff₀ hd] at hA'
      linarith
    linarith
  have hT2 : G * Lr ^ (1 - (3 / 2 : ℝ)) *
      (Real.sqrt (Lr * J / d₀) * Real.exp (-(b ^ 2 * d₀ ^ 2))) < d₀ / 2 := by
    rw [hexp2, hsqrtL]
    have he : G * Lr ^ (1 - (3 / 2 : ℝ)) * (Real.sqrt Lr * Real.sqrt (J / d₀) *
        Lr ^ (-(4 * (4 * J) ^ 2 / d₀ ^ 2)⁻¹)) =
        G * Real.sqrt (J / d₀) / Lr ^ ((4 * (4 * J) ^ 2 / d₀ ^ 2)⁻¹) := by
      rw [Real.rpow_neg hL.le]
      calc G * Lr ^ (1 - (3 / 2 : ℝ)) * (Real.sqrt Lr * Real.sqrt (J / d₀) *
            (Lr ^ ((4 * (4 * J) ^ 2 / d₀ ^ 2)⁻¹))⁻¹)
          = G * Real.sqrt (J / d₀) * (Lr ^ ((4 * (4 * J) ^ 2 / d₀ ^ 2)⁻¹))⁻¹ *
            (Lr ^ (1 - (3 / 2 : ℝ)) * Real.sqrt Lr) := by ring
        _ = _ := by rw [hLhalf, mul_one]; rfl
    rw [he, div_lt_iff₀ (Real.rpow_pos_of_pos hL _)]
    rw [div_lt_iff₀ hd] at hB'
    linarith
  have : d₀ < d₀ := by
    calc d₀ ≤ _ := hfilt
      _ = G * Lr ^ (1 - (3 / 2 : ℝ)) *
            (2 * v * b / Real.sqrt Real.pi * Real.exp (v ^ 2 * b ^ 2)) +
          G * Lr ^ (1 - (3 / 2 : ℝ)) *
            (Real.sqrt (Lr * J / d₀) * Real.exp (-(b ^ 2 * d₀ ^ 2))) := by ring
      _ < d₀ / 2 + d₀ / 2 := add_lt_add hT1 hT2
      _ = d₀ := by ring
  exact lt_irrefl _ this

theorem t31_ii_noUGUGS : LSM.Spec.T31_ii_noUGUGS := by
  intro C Jz Jp hC hJ ⟨Δ, M₀, hU⟩
  set K := max 4 (max ((2 * Gconst (3 / 2) C / Δ) ^ (8 : ℝ))
        ((2 * Gconst (3 / 2) C * Real.sqrt (Jcal (3 / 2) C / Δ) / Δ) ^
          (4 * (4 * Jcal (3 / 2) C) ^ 2 / Δ ^ 2))) with hK
  obtain ⟨n, hn⟩ := exists_nat_gt K
  set M := max n (max M₀ 2) with hMdef
  obtain ⟨E₀, hUM⟩ := hU M (le_trans (le_max_left _ _) (le_max_right _ _))
  have h := t31_ii_bound M C Δ Jz Jp E₀ (le_trans (le_max_right _ _) (le_max_right _ _)) hC hJ hUM
  have hnM : (n : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by
    push_cast
    have : (n : ℝ) ≤ M := by exact_mod_cast le_max_left n _
    have : (0 : ℝ) ≤ M := by positivity
    linarith
  linarith

theorem t31_ii_ceiling : LSM.Spec.T31_ii_ceiling := by
  intro α C d₀ Jz Jp hα hα2 hC hJ hd hU
  obtain ⟨M₀, hM₀⟩ := hU
  by_contra hcon
  push Not at hcon
  have hz := zeta_pos hα
  set J := C * zeta α with hJdef
  have hJ0 : 0 < J := by positivity
  set v := 4 * J with hvdef
  have hv : 0 < v := by positivity
  set G := Gconst α C with hGdef
  have hG0 : 0 < G := by rw [hGdef, Gconst, bconst]; positivity
  have hα1 : 0 < α - 1 := by linarith
  have hq : 0 ≤ (3 / 2 - α) / (α - 1) := div_nonneg (by linarith) hα1.le
  have hkey : v ^ 2 * (3 / 2 - α) < d₀ ^ 2 * (α - 1) := by
    have h1 : v * Real.sqrt ((3 / 2 - α) / (α - 1)) < d₀ := by
      have : v * Real.sqrt ((3 / 2 - α) / (α - 1)) =
          4 * C * zeta α * Real.sqrt ((3 / 2 - α) / (α - 1)) := by rw [hvdef, hJdef]; ring
      linarith
    have h2 : (v * Real.sqrt ((3 / 2 - α) / (α - 1))) ^ 2 < d₀ ^ 2 :=
      pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
    rw [mul_pow, Real.sq_sqrt hq] at h2
    have := mul_lt_mul_of_pos_right h2 hα1
    rwa [mul_assoc, div_mul_cancel₀ _ hα1.ne'] at this
  have hd2 : 0 < d₀ ^ 2 := by positivity
  have hv2 : 0 < v ^ 2 := by positivity
  set t := ((3 / 2 - α) * v ^ 2 / d₀ ^ 2 + (α - 1)) / 2 with htdef
  have hlow : (3 / 2 - α) * v ^ 2 / d₀ ^ 2 < α - 1 := by
    rw [div_lt_iff₀ hd2]; linarith
  have hlow0 : 0 ≤ (3 / 2 - α) * v ^ 2 / d₀ ^ 2 := by
    apply div_nonneg _ hd2.le
    exact mul_nonneg (by linarith) hv2.le
  have ht : 0 < t := by rw [htdef]; linarith
  set u := α - 1 - t with hudef
  have hu : 0 < u := by rw [hudef, htdef]; linarith
  set w := t * d₀ ^ 2 / v ^ 2 - (3 / 2 - α) with hwdef
  have hw : 0 < w := by
    have h3 : (3 / 2 - α) * v ^ 2 / d₀ ^ 2 < t := by rw [htdef]; linarith
    rw [div_lt_iff₀ hd2] at h3
    rw [hwdef, sub_pos, lt_div_iff₀ hv2]; linarith
  set f : ℝ → ℝ := fun x => 2 * G * Real.sqrt (t / Real.pi) *
      Real.sqrt (Real.log x / x ^ (2 * u)) + G * Real.sqrt (J / d₀) * x ^ (-w) with hfdef
  have hf : Filter.Tendsto f Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ (2 * u)) Filter.atTop (nhds 0) :=
      (isLittleO_log_rpow_atTop (by positivity)).tendsto_div_nhds_zero
    have h2 : Filter.Tendsto (fun x : ℝ => Real.sqrt (Real.log x / x ^ (2 * u))) Filter.atTop
        (nhds 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp h1
      simpa [Real.sqrt_zero, Function.comp_def] using this
    have h3 : Filter.Tendsto (fun x : ℝ => x ^ (-w)) Filter.atTop (nhds 0) :=
      tendsto_rpow_neg_atTop hw
    have := (h2.const_mul (2 * G * Real.sqrt (t / Real.pi))).add
      (h3.const_mul (G * Real.sqrt (J / d₀)))
    simpa [hfdef] using this
  have hsize : Filter.Tendsto (fun M : ℕ => ((2 * M : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
    push_cast
    exact tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have hev := (hf.comp hsize).eventually (gt_mem_nhds hd)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  set M := max N (max M₀ 2) with hMdef
  have hM2 : 2 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨E₀, hUM⟩ := hM₀ M (le_trans (le_max_left _ _) (le_max_right _ _))
  have hfM : f ((2 * M : ℕ) : ℝ) < d₀ := hN M (le_max_left _ _)
  set Lr : ℝ := ((2 * M : ℕ) : ℝ) with hLr
  have hL4 : 4 ≤ Lr := by
    rw [hLr]; push_cast
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM2
    linarith
  have hL : 0 < Lr := by linarith
  have hlog : 0 < Real.log Lr := Real.log_pos (by linarith)
  have htl : 0 < t * Real.log Lr := mul_pos ht hlog
  set b := Real.sqrt (t * Real.log Lr) / v with hb
  have hb0 : 0 < b := div_pos (Real.sqrt_pos.mpr htl) hv
  have hfilt := t31_ii_filter (b := b) hM2 hα (by linarith) hC hJ hUM hb0
  have hb2 : b ^ 2 = t * Real.log Lr / v ^ 2 := by rw [hb, div_pow, Real.sq_sqrt htl.le]
  have hexp1 : Real.exp (v ^ 2 * b ^ 2) = Lr ^ t := by
    rw [hb2, Real.rpow_def_of_pos hL]; congr 1; field_simp
  have hexp2 : Real.exp (-(b ^ 2 * d₀ ^ 2)) = Lr ^ (-(t * d₀ ^ 2 / v ^ 2)) := by
    rw [hb2, Real.rpow_def_of_pos hL]; congr 1; field_simp
  have h2vb : 2 * v * b = 2 * Real.sqrt (t * Real.log Lr) := by rw [hb]; field_simp
  have hs1 : Real.sqrt (t * Real.log Lr) = Real.sqrt t * Real.sqrt (Real.log Lr) :=
    Real.sqrt_mul ht.le _
  have hs2 : Real.sqrt (t / Real.pi) = Real.sqrt t / Real.sqrt Real.pi := Real.sqrt_div ht.le _
  have hs3 : Real.sqrt (Real.log Lr / Lr ^ (2 * u)) = Real.sqrt (Real.log Lr) * Lr ^ (-u) := by
    rw [Real.sqrt_div hlog.le, Real.rpow_neg hL.le, div_eq_mul_inv]
    congr 2
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL.le]; ring_nf
  have hs4 : Real.sqrt (Lr * J / d₀) = Lr ^ ((1 : ℝ) / 2) * Real.sqrt (J / d₀) := by
    rw [mul_div_assoc, Real.sqrt_mul hL.le, Real.sqrt_eq_rpow]
  have hr1 : Lr ^ (-u) = Lr ^ (1 - α) * Lr ^ t := by
    rw [← Real.rpow_add hL]; congr 1; rw [hudef]; ring
  have hr2 : Lr ^ (-w) = Lr ^ (1 - α) * (Lr ^ ((1 : ℝ) / 2) * Lr ^ (-(t * d₀ ^ 2 / v ^ 2))) := by
    rw [← Real.rpow_add hL, ← Real.rpow_add hL]; congr 1; rw [hwdef]; ring
  have hEq : G * Lr ^ (1 - α) * (2 * v * b / Real.sqrt Real.pi * Real.exp (v ^ 2 * b ^ 2) +
      Real.sqrt (Lr * J / d₀) * Real.exp (-(b ^ 2 * d₀ ^ 2))) = f Lr := by
    rw [h2vb, hexp1, hexp2, hfdef]
    simp only []
    rw [hs1, hs2, hs3, hs4, hr1, hr2]
    ring
  have : d₀ < d₀ := lt_of_le_of_lt (le_trans hfilt (le_of_eq hEq)) hfM
  exact lt_irrefl _ this

end LSM
