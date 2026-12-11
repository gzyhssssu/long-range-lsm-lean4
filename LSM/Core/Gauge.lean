import LSM.Core.Symmetry

/-!
# Sign gauges (Perron–Frobenius without irreducibility)

If `η_i ∈ {±1}` with `η_i η_j J^⊥(d(i,j)) ≤ 0` on every bond, replacing the ground amplitudes by
`g(σ) |ψ(σ)|` (with the gauge sign `g`) cannot raise the energy, so by uniqueness `ψ` is a phase
times that vector, and `η_i η_j ⟨K_ij⟩ ≥ 0` for all `i ≠ j`.
-/

open Matrix Complex Finset
open LSM.Spec

namespace LSM

namespace GaugeAux

variable {L : ℕ}

/-- Single-site gauge factor: `η_k` on a down spin, `1` on an up spin. -/
def gs (η : Fin L → ℝ) (k : Fin L) (a : Fin 2) : ℝ := if a = 1 then η k else 1

/-- The gauge sign of a configuration. -/
def gfac (η : Fin L → ℝ) (σ : Config L) : ℝ := ∏ k, gs η k (σ k)

theorem gs_flip {η : Fin L → ℝ} (hη : ∀ i, η i = 1 ∨ η i = -1) (k : Fin L) (a : Fin 2) :
    gs η k (a + 1) = η k * gs η k a := by
  have hk : η k * η k = 1 := by rcases hη k with h | h <;> rw [h] <;> norm_num
  fin_cases a <;> simp [gs, hk]

theorem gs_sq {η : Fin L → ℝ} (hη : ∀ i, η i = 1 ∨ η i = -1) (k : Fin L) (a : Fin 2) :
    gs η k a * gs η k a = 1 := by
  unfold gs; split_ifs
  · rcases hη k with h | h <;> rw [h] <;> norm_num
  · norm_num

theorem gfac_sq {η : Fin L → ℝ} (hη : ∀ i, η i = 1 ∨ η i = -1) (σ : Config L) :
    gfac η σ * gfac η σ = 1 := by
  unfold gfac
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun k _ => gs_sq hη k (σ k)

theorem gfac_flip {η : Fin L → ℝ} (hη : ∀ i, η i = 1 ∨ η i = -1) (k : Fin L) (σ : Config L) :
    gfac η (flipAt k σ) = η k * gfac η σ := by
  unfold gfac
  rw [← Finset.mul_prod_erase univ _ (mem_univ k), ← Finset.mul_prod_erase univ _ (mem_univ k),
    flipAt_apply_self, gs_flip hη, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun m hm => ?_
  rw [flipAt_apply_of_ne (Finset.ne_of_mem_erase hm)]

theorem gfac_flip2 {η : Fin L → ℝ} (hη : ∀ i, η i = 1 ∨ η i = -1) (i j : Fin L) (σ : Config L) :
    gfac η (flipAt i (flipAt j σ)) * gfac η σ = η i * η j := by
  rw [gfac_flip hη, gfac_flip hη]
  calc η i * (η j * gfac η σ) * gfac η σ = η i * η j * (gfac η σ * gfac η σ) := by ring
    _ = η i * η j := by rw [gfac_sq hη, mul_one]

theorem hop_re_nonneg (a b : Fin 2) : 0 ≤ (hop a b).re := by
  unfold hop; split_ifs <;> norm_num

theorem hop_im (a b : Fin 2) : (hop a b).im = 0 := by
  unfold hop; split_ifs <;> simp

theorem star_mul_self' (z : ℂ) : star z * z = ((‖z‖ * ‖z‖ : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_mul']; push_cast; ring

/-- The gauged modulus vector. -/
noncomputable def gvec (η : Fin L → ℝ) (ψ : Config L → ℂ) (σ : Config L) : ℂ :=
  (gfac η σ : ℂ) * (‖ψ σ‖ : ℂ)

theorem star_gvec_mul (hη : ∀ i, η i = 1 ∨ η i = -1) (ψ : Config L → ℂ) (σ τ : Config L) :
    star (gvec η ψ σ) * gvec η ψ τ = ((gfac η σ * gfac η τ * (‖ψ σ‖ * ‖ψ τ‖) : ℝ) : ℂ) := by
  unfold gvec
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
  push_cast; ring

theorem zz_gvec (hη : ∀ i, η i = 1 ∨ η i = -1) (ψ : Config L → ℂ) (i j : Fin L) :
    zz (gvec η ψ) i j = zz ψ i j := by
  unfold zz
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [star_gvec_mul hη, gfac_sq hη, one_mul, star_mul_self']

/-- `N_ij = ∑_σ hop · |ψ σ| |ψ (ff σ)|`. -/
noncomputable def nn (ψ : Config L → ℂ) (i j : Fin L) : ℝ :=
  ∑ σ, (hop (σ i) (σ j)).re * (‖ψ σ‖ * ‖ψ (flipAt i (flipAt j σ))‖)

theorem kk_gvec (hη : ∀ i, η i = 1 ∨ η i = -1) (ψ : Config L → ℂ) (i j : Fin L) :
    kk (gvec η ψ) i j = ((η i * η j * nn ψ i j : ℝ) : ℂ) := by
  unfold kk nn
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [star_gvec_mul hη, mul_comm (gfac η σ), gfac_flip2 hη]
  have : hop (σ i) (σ j) = ((hop (σ i) (σ j)).re : ℂ) := by
    apply Complex.ext <;> simp [hop_im]
  conv_lhs => rw [this]
  push_cast; ring

theorem re_kk_ge (ψ : Config L → ℂ) (i j : Fin L) : -nn ψ i j ≤ (kk ψ i j).re := by
  unfold kk nn
  rw [Complex.re_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun σ _ => ?_
  have h1 : hop (σ i) (σ j) = ((hop (σ i) (σ j)).re : ℂ) := by
    apply Complex.ext <;> simp [hop_im]
  rw [Complex.mul_re, hop_im, zero_mul, sub_zero]
  have h2 : -(‖ψ σ‖ * ‖ψ (flipAt i (flipAt j σ))‖) ≤
      (star (ψ σ) * ψ (flipAt i (flipAt j σ))).re := by
    have := Complex.abs_re_le_norm (star (ψ σ) * ψ (flipAt i (flipAt j σ)))
    rw [norm_mul, norm_star] at this
    linarith [neg_abs_le (star (ψ σ) * ψ (flipAt i (flipAt j σ))).re]
  have h3 := hop_re_nonneg (σ i) (σ j)
  nlinarith

theorem ip_gvec_self (hη : ∀ i, η i = 1 ∨ η i = -1) (ψ : Config L → ℂ) :
    ip (gvec η ψ) (gvec η ψ) = ip ψ ψ := by
  unfold ip
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [star_gvec_mul hη, gfac_sq hη, one_mul, star_mul_self']

end GaugeAux

open GaugeAux in
theorem GroundData.gauge_nonneg {M : ℕ} {Jz Jp : ℕ → ℝ} {E₀ Δ : ℝ} {ψ : Config (2 * M) → ℂ}
    (hg : GroundData (2 * M) Jz Jp E₀ Δ ψ) (η : Fin (2 * M) → ℝ)
    (hη : ∀ i, η i = 1 ∨ η i = -1)
    (hJ : ∀ i j, i ≠ j → η i * η j * Jp (ringDist i j) ≤ 0)
    {i j : Fin (2 * M)} (hij : i ≠ j) :
    0 ≤ η i * η j * G ψ i j := by
  set φ := gvec η ψ with hφ
  have hΔ := hg.pos
  -- energies
  have hEψ : (ip ψ (exchangeH (2 * M) Jz Jp *ᵥ ψ)).re = E₀ := by
    rw [hg.eig]
    simp only [ip, Pi.smul_apply, smul_eq_mul]
    have : ∑ σ, star (ψ σ) * ((E₀ : ℂ) * ψ σ) = (E₀ : ℂ) * ip ψ ψ := by
      rw [ip, Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ => by ring
    rw [this, hg.norm]; simp
  have hEφ : (ip φ (exchangeH (2 * M) Jz Jp *ᵥ φ)).re ≤ (ip ψ (exchangeH (2 * M) Jz Jp *ᵥ ψ)).re := by
    rw [ip_exchangeH, ip_exchangeH, Complex.re_sum, Complex.re_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Complex.re_sum, Complex.re_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    split_ifs with hab
    · rw [Complex.add_re, Complex.add_re, zz_gvec hη, kk_gvec hη, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      simp only [Complex.ofReal_re]
      have hne : a ≠ b := ne_of_lt hab
      have h1 := hJ a b hne
      have h2 := re_kk_ge ψ a b
      have hn : 0 ≤ nn ψ a b := Finset.sum_nonneg fun σ _ =>
        mul_nonneg (hop_re_nonneg _ _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      have h3 : (kk ψ a b).re ≤ nn ψ a b := by
        have := re_kk_ge (fun σ => -ψ σ) a b
        have e1 : kk (fun σ => -ψ σ) a b = kk ψ a b := by unfold kk; simp
        have e2 : nn (fun σ => -ψ σ) a b = nn ψ a b := by unfold nn; simp
        rw [e1, e2] at this
        -- `-nn ≤ Re kk` for `-ψ` is the same statement; use the bound for `I • ψ`-free argument
        have := Complex.abs_re_le_norm (kk ψ a b)
        unfold kk nn at *
        calc (∑ σ, hop (σ a) (σ b) * (star (ψ σ) * ψ (flipAt a (flipAt b σ)))).re
            ≤ ‖∑ σ, hop (σ a) (σ b) * (star (ψ σ) * ψ (flipAt a (flipAt b σ)))‖ :=
              Complex.re_le_norm _
          _ ≤ ∑ σ, ‖hop (σ a) (σ b) * (star (ψ σ) * ψ (flipAt a (flipAt b σ)))‖ := norm_sum_le _ _
          _ = ∑ σ, (hop (σ a) (σ b)).re * (‖ψ σ‖ * ‖ψ (flipAt a (flipAt b σ))‖) := by
              refine Finset.sum_congr rfl fun σ _ => ?_
              rw [norm_mul, norm_mul, norm_star]
              congr 1
              unfold hop; split_ifs <;> norm_num
      have hηab : η a * η b = 1 ∨ η a * η b = -1 := by
        rcases hη a with h | h <;> rcases hη b with h' | h' <;> rw [h, h'] <;> norm_num
      rcases hηab with h | h
      · rw [h] at h1 ⊢
        nlinarith
      · rw [h] at h1 ⊢
        nlinarith
    · exact le_rfl
  -- the gauged vector is a ground vector
  have hnφ : ip φ φ = 1 := by rw [hφ, ip_gvec_self hη, hg.norm]
  have hgap := hg.gap φ
  rw [hnφ] at hgap
  simp only [Complex.one_re, mul_one] at hgap
  have hc : 1 ≤ Complex.normSq (ip ψ φ) := by
    have : Δ * (1 - Complex.normSq (ip ψ φ)) ≤ 0 := by linarith
    by_contra hcon; push Not at hcon
    have : 0 < Δ * (1 - Complex.normSq (ip ψ φ)) := mul_pos hΔ (by linarith)
    linarith
  set c := ip ψ φ with hcdef
  -- `‖φ - c ψ‖² = 1 - |c|² ≤ 0`
  have hdist : ∑ σ, Complex.normSq (φ σ - c * ψ σ) = 1 - Complex.normSq c := by
    have e : ∀ σ, (Complex.normSq (φ σ - c * ψ σ) : ℂ) =
        star (φ σ) * φ σ - star c * (star (ψ σ) * φ σ) - c * (star (φ σ) * ψ σ) +
          (Complex.normSq c : ℂ) * (star (ψ σ) * ψ σ) := by
      intro σ
      rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
      simp only [map_sub, map_mul, ← Complex.star_def]
      ring
    apply Complex.ofReal_injective
    push_cast
    rw [Finset.sum_congr rfl fun σ _ => e σ]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 : ∑ σ, star (φ σ) * φ σ = 1 := hnφ
    have h2 : ∑ σ, star (ψ σ) * φ σ = c := rfl
    have h3 : ∑ σ, star (φ σ) * ψ σ = star c := by
      rw [hcdef, ip, star_sum]; exact Finset.sum_congr rfl fun σ _ => by simp [mul_comm]
    have h4 : ∑ σ, star (ψ σ) * ψ σ = 1 := hg.norm
    rw [h1, h2, h3, h4, Complex.normSq_eq_conj_mul_self, ← Complex.star_def]
    ring
  have hzero : ∀ σ, φ σ = c * ψ σ := by
    have hsum : ∑ σ, Complex.normSq (φ σ - c * ψ σ) ≤ 0 := by rw [hdist]; linarith
    intro σ
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun σ _ => Complex.normSq_nonneg _)).mp
      (le_antisymm hsum (Finset.sum_nonneg fun σ _ => Complex.normSq_nonneg _)) σ (mem_univ σ)
    rw [Complex.normSq_eq_zero, sub_eq_zero] at this
    exact this
  have hc1 : Complex.normSq c = 1 := by
    have : 0 ≤ ∑ σ, Complex.normSq (φ σ - c * ψ σ) := Finset.sum_nonneg fun σ _ =>
      Complex.normSq_nonneg _
    rw [hdist] at this; linarith
  -- correlations of `ψ` are those of `φ`
  have hcorr : ∀ σ τ, star (ψ σ) * ψ τ = star (φ σ) * φ τ := by
    intro σ τ
    rw [hzero σ, hzero τ, star_mul']
    have hcc : star c * c = 1 := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, hc1]; simp
    calc star (ψ σ) * ψ τ = (star c * c) * (star (ψ σ) * ψ τ) := by rw [hcc, one_mul]
      _ = star c * star (ψ σ) * (c * ψ τ) := by ring
  have hG : G ψ i j = η i * η j * (∑ σ, ‖ψ σ‖ * ‖ψ (flipAt i (flipAt j σ))‖) / 2 := by
    unfold G
    rw [Finset.sum_congr rfl fun σ _ => hcorr σ _]
    rw [Finset.sum_congr rfl fun σ _ => star_gvec_mul hη ψ σ _]
    rw [← Complex.ofReal_sum, Complex.ofReal_re, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [mul_comm (gfac η σ), gfac_flip2 hη]
  rw [hG]
  have hηsq : (η i * η j) * (η i * η j) = 1 := by
    rcases hη i with h | h <;> rcases hη j with h' | h' <;> rw [h, h'] <;> norm_num
  set S := ∑ σ, ‖ψ σ‖ * ‖ψ (flipAt i (flipAt j σ))‖ with hS
  have hs : 0 ≤ S := Finset.sum_nonneg fun σ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  calc 0 ≤ S / 2 := by positivity
    _ = ((η i * η j) * (η i * η j)) * (S / 2) := by rw [hηsq, one_mul]
    _ = η i * η j * (η i * η j * S / 2) := by ring

end LSM
