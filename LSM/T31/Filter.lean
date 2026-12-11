import LSM.T31.Common
import LSM.T31.Spectral
import LSM.Core.Gauss

/-!
# Filtered absolute row sums of the transverse correlations (paper, Proof of (ii))

Expand `G_ij = 2 Re ∑_k w_k`, `w_k = conj⟨u_k, X_i ψ⟩ ⟨u_k, X_j ψ⟩` over an eigenbasis `u_k` of `H`
(`ω_k = λ_k - E₀ ≥ Δ` on the terms that do not vanish). Split with the sine–Gaussian filter `F = gfilt b`:
`G = G^b + R^b`, `G^b_ij = 2 ∑_k F(ω_k) Re w_k`, `R^b_ij = 2 ∑_k (1 - F(ω_k)) Re w_k`.
* `G^b_ij = (2/π) ∫_0^∞ e^{-t²/4b²} (i/2)(D_ij(t) + D_ji(t)) dt/t` with
  `D_ij(t) = ⟨ψ, [τ_t(X_i), X_j] ψ⟩`, `D_ji(t) = -D_ij(-t)`; Lieb–Robinson and
  `integral_gauss_expm1_div_le` give `∑_j |G^b_ij| ≤ (2vb/√π) e^{v²b²}`.
* `R^b` is positive semidefinite with `cᵀR^bc ≤ e^{-b²Δ²} cᵀGc ≤ e^{-b²Δ²} (2Cζ/Δ) ‖c‖²` and
  `R^b_ii ≤ e^{-b²Δ²}/2`, so `row_sq_le` and Cauchy–Schwarz give
  `∑_j |R^b_ij| ≤ √(L C ζ / Δ) e^{-b²Δ²}`.
-/

open Matrix Complex Finset
open LSM.Spec
open scoped Matrix.Norms.L2Operator

namespace LSM

namespace FilterAux

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- `∑∑ c_k c_l Re(conj z_k z_l) = |∑ c_k z_k|²`. -/
theorem quad_re (c : ι → ℝ) (z : ι → ℂ) :
    ∑ k, ∑ l, c k * c l * (star (z k) * z l).re = Complex.normSq (∑ k, (c k : ℂ) * z k) := by
  have h : (Complex.normSq (∑ k, (c k : ℂ) * z k) : ℂ) =
      star (∑ k, (c k : ℂ) * z k) * ∑ k, (c k : ℂ) * z k := by
    rw [Complex.normSq_eq_conj_mul_self]; rfl
  have h2 : Complex.normSq (∑ k, (c k : ℂ) * z k) =
      (star (∑ k, (c k : ℂ) * z k) * ∑ k, (c k : ℂ) * z k).re := by
    rw [← h, Complex.ofReal_re]
  rw [h2, star_sum, Finset.sum_mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [star_mul', Complex.star_def, Complex.conj_ofReal]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem re_star_mul_comm (x y : ℂ) : (star x * y).re = (star y * x).re := by
  rw [← Complex.conj_re (star x * y), ← Complex.star_def, star_mul', star_star, mul_comm]

end FilterAux

open FilterAux MeasureTheory Set

theorem GroundData.row_abs_le_filter {M : ℕ} {α C : ℝ} {Jz Jp : ℕ → ℝ} {E₀ Δ : ℝ}
    {ψ : Config (2 * M) → ℂ} (hα : 1 < α) (hC : 0 < C) (hJ : InClass α C Jz Jp)
    (hg : GroundData (2 * M) Jz Jp E₀ Δ ψ) {b : ℝ} (hb : 0 < b) (i : Fin (2 * M)) :
    ∑ j, |G ψ i j| ≤
      2 * (4 * (C * zeta α)) * b / Real.sqrt Real.pi * Real.exp ((4 * (C * zeta α)) ^ 2 * b ^ 2) +
        Real.sqrt (((2 * M : ℕ) : ℝ) * (C * zeta α) / Δ) * Real.exp (-(b ^ 2 * Δ ^ 2)) := by
  obtain ⟨ω, a, hS1, hS2, hS3⟩ := hg.exists_spectral
  have hΔ := hg.pos
  have hz := zeta_pos hα
  set J := C * zeta α with hJdef
  have hJ0 : 0 < J := by positivity
  set v := 4 * J with hvdef
  have hv0 : 0 ≤ v := by positivity
  set F : Config (2 * M) → ℝ := fun k => gfilt b (ω k) with hFdef
  set w : Fin (2 * M) → Fin (2 * M) → Config (2 * M) → ℝ :=
    fun i j k => (star (a i k) * a j k).re with hwdef
  set Gb : Fin (2 * M) → Fin (2 * M) → ℝ := fun i j => 2 * ∑ k, F k * w i j k with hGbdef
  set R : Fin (2 * M) → Fin (2 * M) → ℝ := fun i j => 2 * ∑ k, (1 - F k) * w i j k with hRdef
  have hsplit : ∀ i j, G ψ i j = Gb i j + R i j := by
    intro i j
    rw [hS2, hGbdef, hRdef]
    simp only []
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hwdef]; ring
  ------------------------------------------------------------------
  -- A. the low-pass part
  ------------------------------------------------------------------
  set gs : ℝ → ℝ := fun t => Real.exp (-(t ^ 2 / (4 * b ^ 2))) with hgsdef
  set g : Config (2 * M) → ℝ → ℝ := fun k t => gs t * (Real.sin (ω k * t) / t) with hgdef
  have hgint : ∀ k, IntegrableOn (g k) (Ioi 0) := fun k => integrableOn_gauss_sin_div hb (ω k)
  have hF : ∀ k, F k = (2 / Real.pi) * ∫ t in Ioi (0 : ℝ), g k t := fun k => rfl
  set sg : Fin (2 * M) → ℝ := fun j => if 0 ≤ Gb i j then 1 else -1 with hsgdef
  have hsg_abs : ∀ j, |Gb i j| = sg j * Gb i j := by
    intro j; simp only [hsgdef]
    split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  have hsg_le : ∀ j (x : ℝ), sg j * x ≤ |x| := by
    intro j x; simp only [hsgdef]
    split_ifs
    · rw [one_mul]; exact le_abs_self x
    · rw [neg_one_mul]; exact neg_le_abs x
  set cc : Fin (2 * M) → Config (2 * M) → ℝ :=
    fun j k => (2 / Real.pi) * (2 * sg j * w i j k) with hccdef
  have hlin : ∫ t in Ioi (0 : ℝ), ∑ j, ∑ k, cc j k * g k t =
      ∑ j, ∑ k, cc j k * ∫ t in Ioi (0 : ℝ), g k t := by
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun k _ => ?_
        exact integral_const_mul _ _
      · intro k _; exact (hgint k).const_mul _
    · intro j _
      exact integrable_finsetSum _ fun k _ => (hgint k).const_mul _
  have hA1 : ∑ j, |Gb i j| = ∫ t in Ioi (0 : ℝ), ∑ j, ∑ k, cc j k * g k t := by
    rw [hlin]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsg_abs, hGbdef]
    simp only [hF, hccdef, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  set rhs : ℝ → ℝ := fun t => (1 / Real.pi) * (gs t * ((Real.exp (v * t) - 1) / t)) with hrhsdef
  have hrhs_int : IntegrableOn rhs (Ioi 0) := (integrableOn_gauss_expm1_div hb v).const_mul _
  have hlr : ∀ t : ℝ, ∑ j, ‖xcomm (2 * M) Jz Jp t i j‖ ≤ (Real.exp (v * |t|) - 1) / 2 :=
    fun t => lr_row_bound hα hC hJ i t
  have hpt : ∀ t ∈ Ioi (0 : ℝ), ∑ j, ∑ k, cc j k * g k t ≤ rhs t := by
    intro t ht
    have ht0 : 0 < t := ht
    have hfac : ∑ j, ∑ k, cc j k * g k t = (2 / Real.pi) * (gs t / t) *
        ∑ j, sg j * (2 * ∑ k, Real.sin (ω k * t) * w i j k) := by
      simp only [hccdef, hgdef, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      field_simp
    have hsum : ∑ j, sg j * (2 * ∑ k, Real.sin (ω k * t) * w i j k) ≤
        (Real.exp (v * t) - 1) / 2 := by
      calc ∑ j, sg j * (2 * ∑ k, Real.sin (ω k * t) * w i j k)
          ≤ ∑ j, |2 * ∑ k, Real.sin (ω k * t) * w i j k| :=
            Finset.sum_le_sum fun j _ => hsg_le j _
        _ ≤ ∑ j, (‖xcomm (2 * M) Jz Jp t i j‖ + ‖xcomm (2 * M) Jz Jp (-t) i j‖) / 2 :=
            Finset.sum_le_sum fun j _ => hS3 i j t
        _ = (∑ j, ‖xcomm (2 * M) Jz Jp t i j‖ + ∑ j, ‖xcomm (2 * M) Jz Jp (-t) i j‖) / 2 := by
            rw [← Finset.sum_add_distrib, Finset.sum_div]
        _ ≤ ((Real.exp (v * |t|) - 1) / 2 + (Real.exp (v * |-t|) - 1) / 2) / 2 := by
            gcongr
            · exact hlr t
            · exact hlr (-t)
        _ = (Real.exp (v * t) - 1) / 2 := by
            rw [abs_neg, abs_of_pos ht0]; ring
    have hpos : 0 ≤ (2 / Real.pi) * (gs t / t) := by
      have : 0 < gs t := Real.exp_pos _
      positivity
    rw [hfac]
    calc (2 / Real.pi) * (gs t / t) * ∑ j, sg j * (2 * ∑ k, Real.sin (ω k * t) * w i j k)
        ≤ (2 / Real.pi) * (gs t / t) * ((Real.exp (v * t) - 1) / 2) :=
          mul_le_mul_of_nonneg_left hsum hpos
      _ = rhs t := by simp only [hrhsdef]; field_simp
  have hA : ∑ j, |Gb i j| ≤ 2 * v * b / Real.sqrt Real.pi * Real.exp (v ^ 2 * b ^ 2) := by
    rw [hA1]
    have hint : IntegrableOn (fun t => ∑ j, ∑ k, cc j k * g k t) (Ioi 0) :=
      integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => (hgint k).const_mul _
    calc ∫ t in Ioi (0 : ℝ), ∑ j, ∑ k, cc j k * g k t ≤ ∫ t in Ioi (0 : ℝ), rhs t :=
          setIntegral_mono_on hint hrhs_int measurableSet_Ioi hpt
      _ = (1 / Real.pi) * ∫ t in Ioi (0 : ℝ), gs t * ((Real.exp (v * t) - 1) / t) :=
          integral_const_mul _ _
      _ ≤ (1 / Real.pi) * (2 * v * b * Real.sqrt Real.pi * Real.exp (v ^ 2 * b ^ 2)) := by
          gcongr
          exact integral_gauss_expm1_div_le hb hv0
      _ = 2 * v * b / Real.sqrt Real.pi * Real.exp (v ^ 2 * b ^ 2) := by
          have hpi := Real.sqrt_pos.mpr Real.pi_pos
          set s := Real.sqrt Real.pi with hsdef
          have hs : Real.pi = s * s := (Real.mul_self_sqrt Real.pi_pos.le).symm
          rw [hs]; field_simp
  ------------------------------------------------------------------
  -- B. the high-pass part
  ------------------------------------------------------------------
  set E := Real.exp (-(b ^ 2 * Δ ^ 2)) with hEdef
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hfac : ∀ q (x : ℝ), 0 ≤ x → ((∀ i, a i q = 0) → x = 0) →
      0 ≤ (1 - F q) * x ∧ (1 - F q) * x ≤ E * x := by
    intro q x hx hzero
    by_cases h : ∃ i, a i q ≠ 0
    · have hω := hS1 q h
      have hω0 : 0 ≤ ω q := le_trans hΔ.le hω
      have h1 : 0 ≤ 1 - F q := by
        have := gfilt_le_one hb hω0; simp only [hFdef]; linarith
      have h2 : 1 - F q ≤ E := by
        calc 1 - F q ≤ Real.exp (-(b ^ 2 * ω q ^ 2)) := one_sub_gfilt_le hb hω0
          _ ≤ E := by
            rw [hEdef]; apply Real.exp_le_exp.mpr
            have : Δ ^ 2 ≤ ω q ^ 2 := pow_le_pow_left₀ hΔ.le hω 2
            have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
            nlinarith
      exact ⟨mul_nonneg h1 hx, mul_le_mul_of_nonneg_right h2 hx⟩
    · push Not at h
      rw [hzero h]; simp
  have hzero_S : ∀ (c : Fin (2 * M) → ℝ) q, (∀ i, a i q = 0) →
      Complex.normSq (∑ k, (c k : ℂ) * a k q) = 0 := by
    intro c q h; simp [h]
  have hqq : ∀ (c : Fin (2 * M) → ℝ) q, Complex.normSq (∑ k, (c k : ℂ) * a k q) =
      ∑ k, ∑ l, c k * c l * (star (a k q) * a l q).re :=
    fun c q => (quad_re c (fun k => a k q)).symm
  have hquadR : ∀ c : Fin (2 * M) → ℝ, ∑ k, ∑ l, c k * c l * R k l =
      2 * ∑ q, (1 - F q) * Complex.normSq (∑ k, (c k : ℂ) * a k q) := by
    intro c
    simp only [hqq c, hRdef, hwdef, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  have hquadG : ∀ c : Fin (2 * M) → ℝ, ∑ k, ∑ l, c k * c l * G ψ k l =
      2 * ∑ q, Complex.normSq (∑ k, (c k : ℂ) * a k q) := by
    intro c
    simp only [hqq c, hS2, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  have hpsd : ∀ c : Fin (2 * M) → ℝ, 0 ≤ ∑ k, ∑ l, c k * c l * R k l := by
    intro c; rw [hquadR]
    apply mul_nonneg (by norm_num)
    exact Finset.sum_nonneg fun q _ =>
      (hfac q _ (Complex.normSq_nonneg _) (hzero_S c q)).1
  set Λ := E * (2 * J / Δ) with hΛdef
  have hΛ : ∀ c : Fin (2 * M) → ℝ, ∑ k, ∑ l, c k * c l * R k l ≤ Λ * ∑ k, c k ^ 2 := by
    intro c
    have h1 : ∑ k, ∑ l, c k * c l * R k l ≤ E * ∑ k, ∑ l, c k * c l * G ψ k l := by
      rw [hquadR, hquadG, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun q _ => ?_
      have := (hfac q _ (Complex.normSq_nonneg _) (hzero_S c q)).2
      linarith
    have h2 := hg.quad_le hα hC hJ c
    calc ∑ k, ∑ l, c k * c l * R k l ≤ E * ∑ k, ∑ l, c k * c l * G ψ k l := h1
      _ ≤ E * ((2 * J / Δ) * ∑ k, c k ^ 2) := mul_le_mul_of_nonneg_left h2 hE0
      _ = Λ * ∑ k, c k ^ 2 := by rw [hΛdef]; ring
  have hsymm : ∀ i j, R i j = R j i := by
    intro i j; simp only [hRdef, hwdef, re_star_mul_comm (a i _)]
  have hdiag : R i i ≤ E / 2 := by
    have : R i i ≤ E * G ψ i i := by
      rw [hS2, hRdef]
      simp only [hwdef]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun q _ => ?_
      have hx : (star (a i q) * a i q).re = Complex.normSq (a i q) := by
        rw [Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
          Complex.conj_im]; ring
      rw [hx]
      have := (hfac q (Complex.normSq (a i q)) (Complex.normSq_nonneg _)
        (fun h => by rw [h i, map_zero])).2
      nlinarith
    rw [hg.G_self] at this; linarith
  have hrow := row_sq_le R hsymm hpsd Λ hΛ i
  have hrow' : ∑ l, R i l ^ 2 ≤ E ^ 2 * (J / Δ) := by
    have hΛ0 : 0 ≤ Λ := by positivity
    calc ∑ l, R i l ^ 2 ≤ Λ * R i i := hrow
      _ ≤ Λ * (E / 2) := mul_le_mul_of_nonneg_left hdiag hΛ0
      _ = E ^ 2 * (J / Δ) := by rw [hΛdef]; field_simp
  have hB : ∑ j, |R i j| ≤ Real.sqrt (((2 * M : ℕ) : ℝ) * J / Δ) * E := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => |R i j|)
    simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at hcs
    have hrhs0 : 0 ≤ Real.sqrt (((2 * M : ℕ) : ℝ) * J / Δ) * E := by positivity
    rw [← pow_le_pow_iff_left₀ (Finset.sum_nonneg fun j _ => abs_nonneg _) hrhs0 two_ne_zero]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc (∑ j, |R i j|) ^ 2 ≤ ((2 * M : ℕ) : ℝ) * ∑ j, R i j ^ 2 := by exact_mod_cast hcs
      _ ≤ ((2 * M : ℕ) : ℝ) * (E ^ 2 * (J / Δ)) := by gcongr
      _ = ((2 * M : ℕ) : ℝ) * J / Δ * E ^ 2 := by ring
  ------------------------------------------------------------------
  calc ∑ j, |G ψ i j| ≤ ∑ j, (|Gb i j| + |R i j|) :=
        Finset.sum_le_sum fun j _ => by rw [hsplit]; exact abs_add_le _ _
    _ = ∑ j, |Gb i j| + ∑ j, |R i j| := Finset.sum_add_distrib
    _ ≤ _ := add_le_add hA hB

end LSM
