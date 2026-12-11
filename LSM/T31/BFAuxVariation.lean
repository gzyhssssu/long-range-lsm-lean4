import LSM.T31.BFAuxFourier

/-! # Variation of the twist coefficients

Write `χ r = 1 - cos (2πr/L)`. Concavity of sine bounds the *relative*
increment of `χ`: `χ (r+1) - χ r ≤ 2 χ (r+1) / (r+1)`. Consequently the
upward increments of the sign-adjusted monotone tail cost at most a harmonic
sum times the uniform bound on the coefficients. The downward increments are
then controlled by telescoping. -/

open Finset LSM.Spec

namespace LSM.BFAux

private noncomputable def chi (L r : ℕ) : ℝ := 1 - Real.cos (2 * Real.pi * r / L)

private lemma chi_nonneg (L r : ℕ) : 0 ≤ chi L r :=
  sub_nonneg.mpr (Real.cos_le_one _)

private lemma chi_eq (L r : ℕ) : chi L r = 2 * Real.sin (Real.pi * r / L) ^ 2 := by
  rw [chi, Real.sin_sq_eq_half_sub, show 2 * (Real.pi * r / L) = 2 * Real.pi * r / L by ring]
  ring

/-- Relative growth of the twist factor, without dividing by `χ r` at zero. -/
private lemma chi_step {L r : ℕ} (hr : r + 1 ≤ L) :
    chi L (r+1) - chi L r ≤ (2 * ((r + 1 : ℕ) : ℝ)⁻¹) * chi L (r+1) := by
  let t : ℝ := r / (r+1 : ℕ)
  let x := Real.pi * (r+1 : ℕ) / L
  have hk : 0 < ((r+1 : ℕ) : ℝ) := by positivity
  have hL : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have ht₀ : 0 ≤ t := by dsimp [t]; positivity
  have ht₁ : t ≤ 1 := (div_le_one hk).mpr (by exact_mod_cast Nat.le_succ r)
  have hx₀ : 0 ≤ x := by dsimp [x]; positivity
  have hxπ : x ≤ Real.pi := (div_le_iff₀ hL).mpr
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hr) Real.pi_pos.le)
  have hsx : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx₀ hxπ
  have hconc : t * Real.sin x ≤ Real.sin (t*x) := by
    simpa using strictConcaveOn_sin_Icc.concaveOn.2
      (show (0 : ℝ) ∈ Set.Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)
      (show x ∈ Set.Icc 0 Real.pi from ⟨hx₀, hxπ⟩) (sub_nonneg.mpr ht₁) ht₀ (sub_add_cancel ..)
  have he : t * x = Real.pi * r / L := by dsimp [t,x]; field_simp
  rw [he] at hconc
  have hsquare := pow_le_pow_left₀ (mul_nonneg ht₀ hsx) hconc 2
  have hχ : t ^ 2 * chi L (r+1) ≤ chi L r := by
    rw [chi_eq, chi_eq]
    dsimp [x] at hsquare
    nlinarith only [hsquare]
  calc
    _ ≤ (1 - t^2) * chi L (r+1) := by linarith only [hχ]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (chi_nonneg ..)
      calc
        1 - t^2 ≤ 2 * (1-t) := by nlinarith [sq_nonneg (1-t)]
        _ = _ := by dsimp [t]; push_cast; field_simp; ring

private lemma twist_reflect (L : ℕ) (Jp : ℕ → ℝ) {r : ℕ} (hr : r ≤ L) :
    twistCoeff L Jp (L-r) = twistCoeff L Jp r := by
  rcases eq_or_ne r 0 with rfl | hr₀
  · simp [twistCoeff]
  rcases eq_or_lt_of_le hr with rfl | hrL
  · simp [twistCoeff]
  have hL : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  simp only [twistCoeff, ite_eq_right (show ¬(r = 0 ∨ L ≤ r) by omega),
    ite_eq_right (show ¬(L - r = 0 ∨ L ≤ L - r) by omega), show L-(L-r) = r by omega]
  rw [min_comm, Nat.cast_sub hr,
    show 2 * Real.pi * (L-r) / L = 2 * Real.pi - 2 * Real.pi * r / L by field_simp,
    Real.cos_two_pi_sub]

/-- The two semicircles make equal contributions to the variation. -/
private lemma variation_reflect {M : ℕ} (a : ℕ → ℝ)
    (h : ∀ r ≤ 2 * M, a (2*M-r) = a r) : variation a (2*M) = 2 * variation a M := by
  let f (r : ℕ) := |a (r+1) - a r|
  change (∑ r ∈ range (2*M), f r) = 2 * ∑ r ∈ range M, f r
  rw [two_mul M, sum_range_add]
  have he : ∀ i ∈ range M, f (M+i) = f (M-1-i) := by
    intro i hi
    have hiM := mem_range.mp hi
    dsimp [f]
    rw [← h (M+i+1) (by omega), ← h (M+i) (by omega),
      show 2*M-(M+i+1) = M-1-i by omega, show 2*M-(M+i) = M-1-i+1 by omega, abs_sub_comm]
  rw [sum_congr rfl he, sum_range_reflect]
  ring

/-- Control total variation by upper bounds on the *signed* increments, whenever
   the last value is at least the first. -/
private lemma variation_of_steps (b : ℕ → ℝ) (M : ℕ) {K : ℝ} (hK : 0 ≤ K) (hb : b 0 ≤ b M)
    (hstep : ∀ r ∈ range M, b (r+1) - b r ≤ K * ((r+1 : ℕ) : ℝ)⁻¹) :
    variation b M ≤ 2 * K * ∑ r ∈ range M, ((r+1 : ℕ) : ℝ)⁻¹ := by
  calc
    _ ≤ ∑ r ∈ range M, (2*K * ((r+1 : ℕ) : ℝ)⁻¹ - (b (r+1) - b r)) := by
      apply sum_le_sum
      intro r hr
      have hk : 0 ≤ K * ((r+1 : ℕ) : ℝ)⁻¹ := by positivity
      exact abs_le.mpr ⟨by linarith only [hk], by linarith only [hstep r hr]⟩
    _ = (2*K * ∑ r ∈ range M, ((r+1 : ℕ) : ℝ)⁻¹) - (b M - b 0) := by
      rw [sum_sub_distrib, ← mul_sum, sum_range_sub]
    _ ≤ _ := sub_le_self _ (sub_nonneg.mpr hb)

/-- The total variation is bounded by a logarithmic factor times the maximum
   absolute coefficient. `R` absorbs the finitely many unrestricted increments. -/
lemma variation_twist_le {M R : ℕ} {Jp u : ℕ → ℝ} {s A : ℝ}
    (hR : 1 ≤ R) (hM : R ≤ M) (hs : s = 1 ∨ s = -1)
    (hJ : ∀ r, R ≤ r → Jp r = s * u r) (hu : ∀ r, R ≤ r → 0 ≤ u r ∧ u (r+1) ≤ u r)
    (ha : ∀ r, |twistCoeff (2*M) Jp r| ≤ A) :
    variation (twistCoeff (2*M) Jp) (2*M) ≤ 8 * R * A * (1 + Real.log (2*M : ℕ)) := by
  let L := 2*M
  let a := twistCoeff L Jp
  let b (r : ℕ) := s * a r
  have hsabs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hA : 0 ≤ A := (abs_nonneg _).trans (ha 0)
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have habs (r : ℕ) : |b r| ≤ A := by
    dsimp only [b]; rw [abs_mul, hsabs, one_mul]; exact ha r
  have htail (r : ℕ) (hr₁ : R ≤ r) (hr₂ : r ≤ M) : b r = u r * chi L r := by
    have hm : min r (L-r) = r := by dsimp [L]; omega
    have hrL : ¬(r = 0 ∨ L ≤ r) := by dsimp [L]; omega
    dsimp only [b,a,twistCoeff,chi]
    rw [ite_eq_right hrL, hm, hJ r hr₁]
    rcases hs with rfl | rfl <;> ring
  have hb : b 0 ≤ b M := by
    rw [htail M hM le_rfl, show b 0 = 0 by simp [b,a,twistCoeff_zero]]
    exact mul_nonneg (hu M hM).1 (chi_nonneg ..)
  have hstep (r : ℕ) (hr : r ∈ range M) :
      b (r+1) - b r ≤ (2 * R * A) * ((r+1 : ℕ) : ℝ)⁻¹ := by
    have hrM := mem_range.mp hr
    have hk : (0 : ℝ) < (r+1 : ℕ) := by positivity
    by_cases h : R ≤ r
    · -- Monotonicity of `u` controls upward increments by the gain in `χ`.
      have h' : R ≤ r+1 := by omega
      have hu' := (hu (r+1) h').1
      have hm := mul_le_mul_of_nonneg_right (hu r h).2 (chi_nonneg L r)
      have hc := chi_step (L := L) (r := r) (by dsimp [L]; omega)
      have hbk : b (r+1) ≤ A := (le_abs_self _).trans (habs _)
      calc
        b (r+1) - b r ≤ u (r+1) * (chi L (r+1) - chi L r) := by
          rw [htail r h (by omega), htail (r+1) h' (by omega)]
          linarith only [hm]
        _ ≤ u (r+1) * ((2 * ((r+1 : ℕ) : ℝ)⁻¹) * chi L (r+1)) := mul_le_mul_of_nonneg_left hc hu'
        _ = (2 * b (r+1)) * ((r+1 : ℕ) : ℝ)⁻¹ := by rw [htail (r+1) h' (by omega)]; ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith [mul_le_mul_of_nonneg_right hR' hA]
    · -- On the finite head, `r+1 ≤ R` absorbs the reciprocal.
      have hd : b (r+1) - b r ≤ 2 * A := by
        have h₁ := (abs_le.mp (habs r)).1
        have h₂ := (abs_le.mp (habs (r+1))).2
        linarith
      rw [← div_eq_mul_inv, le_div_iff₀ hk]
      calc
        _ ≤ (2*A) * (r+1 : ℕ) := mul_le_mul_of_nonneg_right hd hk.le
        _ ≤ (2*A) * R := mul_le_mul_of_nonneg_left (by exact_mod_cast (show r+1 ≤ R by omega))
          (by positivity)
        _ = _ := by ring
  have hvar : variation a M = variation b M := by
    apply sum_congr rfl
    intro r _
    dsimp only [b]
    rw [← mul_sub, abs_mul, hsabs, one_mul]
  have hhalf := variation_of_steps b M (K := 2*R*A) (by positivity) hb hstep
  calc
    variation a L = 2 * variation a M := variation_reflect a fun _ hr => twist_reflect _ _ hr
    _ = 2 * variation b M := by rw [hvar]
    _ ≤ 2 * (2 * (2*R*A) * ∑ r ∈ range M, ((r+1 : ℕ) : ℝ)⁻¹) := by linarith only [hhalf]
    _ ≤ 2 * (2 * (2*R*A) * (1 + Real.log L)) := by
      gcongr
      exact sum_inv_succ_le (by dsimp [L]; omega)
    _ = _ := by ring

end LSM.BFAux
