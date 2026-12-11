import LSM.Core.Symmetry
import LSM.Core.Analysis

/-!
# The LSM twist bound

For `U = exp(i q₁ ∑_j j S^z_j)`, `q₁ = 2π/L`, both `U ψ` and `U⁻¹ ψ` are orthogonal to the unique
ground vector (translation + zero magnetization), and averaging their energies gives
`Δ ≤ -∑_{i<j} a_{j-i} ⟨K_ij⟩ = -(1/2) ∑_{i,j} a_{(j-i) mod L} G_ij` with
`a_r = twistCoeff L Jp r`.
-/

open Matrix Complex Finset
open LSM.Spec

namespace LSM

namespace TwistAux

variable {L : ℕ}

private noncomputable def q (L : ℕ) : ℝ := 2 * Real.pi / L
private noncomputable def zr (a : Fin 2) : ℝ := if a = 0 then 1 / 2 else -(1 / 2)
private noncomputable def theta (σ : Config L) : ℝ := q L * ∑ k, (k.val : ℝ) * zr (σ k)
private noncomputable def cis (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * I)
private noncomputable def u (σ : Config L) : ℂ := cis (theta σ)

private noncomputable def twistBy (v ψ : Config L → ℂ) : Config L → ℂ := fun σ => v σ * ψ σ
private noncomputable def plus (ψ : Config L → ℂ) := twistBy u ψ
private noncomputable def minus (ψ : Config L → ℂ) := twistBy (fun σ => star (u σ)) ψ

private lemma cis_add (x y : ℝ) : cis (x + y) = cis x * cis y := by
  simp only [cis, Complex.ofReal_add, add_mul, Complex.exp_add]

private lemma star_cis (x : ℝ) : star (cis x) = cis (-x) := by
  simp [cis, ← Complex.exp_conj]

private lemma norm_u (σ : Config L) : ‖u σ‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private lemma total_z {M : ℕ} (σ : Config (2 * M)) (h : ndown σ = M) : ∑ k, zr (σ k) = 0 := by
  have ha (a : Fin 2) : zr a = 1 / 2 - (if a = 1 then 1 else 0) := by
    fin_cases a <;> norm_num [zr]
  simp_rw [ha, Finset.sum_sub_distrib, Finset.sum_boole]
  change (∑ _ : Fin (2 * M), (1 / 2 : ℝ)) - ↑(ndown σ) = 0
  rw [h]
  simp
  ring

/-- Reindexing by the rotation decrements the coordinate except at the wraparound site. -/
private lemma weight_rotate [NeZero L] (σ : Config L) :
    ∑ k : Fin L, (k.val : ℝ) * zr ((σ ∘ finRotate L) k) =
      (∑ k, (k.val : ℝ) * zr (σ k)) - (∑ k, zr (σ k)) + (L : ℝ) * zr (σ 0) := by
  have hzero : ((finRotate L).symm 0).val = L - 1 := by
    cases L with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n =>
      have h : (finRotate (n + 1)).symm 0 = Fin.last n :=
        (finRotate (n + 1)).symm_apply_eq.mpr finRotate_last.symm
      simp [h]
  let f (k : Fin L) : ℝ := (((finRotate L).symm k).val : ℝ) * zr (σ k)
  calc
    _ = ∑ k, f (finRotate L k) := by simp only [f, Function.comp_apply, Equiv.symm_apply_apply]
    _ = ∑ k, f k := Equiv.sum_comp (finRotate L) f
    _ = ∑ k, ((k.val : ℝ) * zr (σ k) - zr (σ k) + if k = 0 then (L : ℝ) * zr (σ 0) else 0) := by
      apply sum_congr rfl
      intro k _
      dsimp only [f]
      by_cases hk : k = 0
      · subst k
        rw [hzero, Nat.cast_sub (by have := NeZero.pos L; omega)]
        simp
        ring
      · rw [coe_finRotate_symm_of_ne_zero hk,
            Nat.cast_sub (by have := Fin.val_ne_zero_iff.mpr hk; omega)]
        simp [hk]
        ring
    _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]

private lemma u_rotate [NeZero L] (σ : Config L) (hz : ∑ k, zr (σ k) = 0) :
    u (σ ∘ finRotate L) = -u σ := by
  have hq : q L * (L : ℝ) = 2 * Real.pi := div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne L))
  have hr : theta (σ ∘ finRotate L) = theta σ + 2 * Real.pi * zr (σ 0) := by
    simp only [theta, weight_rotate, hz, sub_zero, mul_add, ← mul_assoc, hq]
  have hw : cis (2 * Real.pi * zr (σ 0)) = -1 := by
    by_cases ha : σ 0 = 0
    · rw [show 2 * Real.pi * zr (σ 0) = Real.pi by rw [zr, ite_eq_left ha]; ring]
      exact Complex.exp_pi_mul_I
    · rw [show 2 * Real.pi * zr (σ 0) = -Real.pi by rw [zr, ite_eq_right ha]; ring]
      simpa only [cis, Complex.ofReal_neg, neg_mul] using Complex.exp_neg_pi_mul_I
  simp only [u, hr, cis_add, hw, mul_neg, mul_one]

private lemma overlap_twist (v ψ : Config L → ℂ) :
    ip ψ (twistBy v ψ) = ∑ σ, (‖ψ σ‖ : ℂ) ^ 2 * v σ := by
  apply sum_congr rfl
  intro σ _
  rw [← Complex.conj_mul']
  change star (ψ σ) * (v σ * ψ σ) = (star (ψ σ) * ψ σ) * v σ
  ring

private lemma orthogonal_of_antiperiodic {Jz Jp : ℕ → ℝ} {E₀ Δ : ℝ} {ψ : Config L → ℂ}
    (hg : GroundData L Jz Jp E₀ Δ ψ) (v : Config L → ℂ)
    (hv : ∀ σ, ψ σ ≠ 0 → v (σ ∘ finRotate L) = -v σ) : ip ψ (twistBy v ψ) = 0 := by
  let e : Equiv.Perm (Config L) := (finRotate L).symm.arrowCongr (Equiv.refl (Fin 2))
  let w (σ : Config L) := (‖ψ σ‖ : ℂ) ^ 2 * v σ
  have hw (σ : Config L) : w (e σ) = -w σ := by
    change (‖ψ (σ ∘ finRotate L)‖ : ℂ) ^ 2 * v (σ ∘ finRotate L) = -((‖ψ σ‖ : ℂ) ^ 2 * v σ)
    rw [hg.norm_comp_rotate]
    by_cases hσ : ψ σ = 0
    · simp [hσ]
    · simp [hv σ hσ]
  have he := Equiv.sum_comp e w
  simp_rw [hw, sum_neg_distrib] at he
  rw [overlap_twist]
  change ∑ σ, w σ = 0
  linear_combination (-1 / 2 : ℂ) * he

private lemma orthogonal {M : ℕ} [NeZero (2 * M)] {Jz Jp : ℕ → ℝ} {E₀ Δ : ℝ}
    {ψ : Config (2 * M) → ℂ} (hg : GroundData (2 * M) Jz Jp E₀ Δ ψ) :
    ip ψ (plus ψ) = 0 ∧ ip ψ (minus ψ) = 0 := by
  have hr (σ : Config (2 * M)) (hσ : ψ σ ≠ 0) := u_rotate σ (total_z σ (hg.ndown_eq hσ))
  exact ⟨orthogonal_of_antiperiodic hg u hr, orthogonal_of_antiperiodic hg _ fun σ hσ => by
    simp only [hr σ hσ, star_neg]⟩

private lemma twisted_square (v ψ : Config L → ℂ) (hv : ∀ σ, ‖v σ‖ = 1) (σ : Config L) :
    star (twistBy v ψ σ) * twistBy v ψ σ = star (ψ σ) * ψ σ := by
  simp only [Complex.star_def, Complex.conj_mul', twistBy, norm_mul, hv, one_mul]

private lemma ip_twisted (v ψ : Config L → ℂ) (hv : ∀ σ, ‖v σ‖ = 1) :
    ip (twistBy v ψ) (twistBy v ψ) = ip ψ ψ := by simp only [ip, twisted_square v ψ hv]

private lemma zz_twisted (v ψ : Config L → ℂ) (hv : ∀ σ, ‖v σ‖ = 1) (i j : Fin L) :
    zz (twistBy v ψ) i j = zz ψ i j := by simp only [zz, twisted_square v ψ hv]

private lemma zr_flip (a : Fin 2) : zr (a + 1) = -zr a := by
  fin_cases a <;> norm_num [zr]

private lemma zr_opposite {a b : Fin 2} (h : a ≠ b) : zr b = -zr a := by
  fin_cases a <;> fin_cases b <;> norm_num [zr] at *

private lemma theta_flip (i : Fin L) (σ : Config L) :
    theta (flipAt i σ) - theta σ = q L * (i.val : ℝ) * (-2 * zr (σ i)) := by
  rw [theta, theta, ← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [flipAt_apply_self, zr_flip]
    ring
  · intro k _ hk
    simp [flipAt_apply_of_ne hk]
  · simp

/-- On the support of a hopping term the two spins are opposite, so the twist angle
changes by `±q (j-i)`. The cosine is independent of this sign. -/
private lemma cos_theta_flip {i j : Fin L} (hij : i ≠ j) (σ : Config L) (hs : σ i ≠ σ j) :
    Real.cos (theta (flipAt i (flipAt j σ)) - theta σ) =
      Real.cos (q L * ((j.val : ℝ) - i.val)) := by
  have hi := theta_flip i (flipAt j σ)
  have hj := theta_flip j σ
  rw [flipAt_apply_of_ne hij] at hi
  rw [zr_opposite hs] at hj
  have h : theta (flipAt i (flipAt j σ)) - theta σ =
      2 * zr (σ i) * (q L * ((j.val : ℝ) - i.val)) := by linear_combination hi + hj
  rw [h]
  by_cases ha : σ i = 0 <;> norm_num [zr, ha]

private lemma cis_pair (x y : ℝ) :
    star (cis x) * cis y + cis x * star (cis y) = ((2 * Real.cos (y - x) : ℝ) : ℂ) := by
  have h : star (cis x) * cis y = cis (y - x) := by
    rw [star_cis, ← cis_add]
    congr 1
    ring
  calc
    _ = star (cis x) * cis y + star (star (cis x) * cis y) := by simp [mul_comm]
    _ = cis (y - x) + star (cis (y - x)) := by rw [h]
    _ = _ := by rw [Complex.star_def, Complex.add_conj, cis, Complex.exp_ofReal_mul_I_re]

private lemma kk_twisted (ψ : Config L → ℂ) {i j : Fin L} (hij : i ≠ j) :
    kk (plus ψ) i j + kk (minus ψ) i j =
      ((2 * Real.cos (q L * ((j.val : ℝ) - i.val)) : ℝ) : ℂ) * kk ψ i j := by
  simp only [kk, ← sum_add_distrib, Finset.mul_sum]
  apply sum_congr rfl
  intro σ _
  by_cases hs : σ i = σ j
  · simp [hop, hs]
  · let τ := flipAt i (flipAt j σ)
    have hc : star (u σ) * u τ + u σ * star (u τ) =
        ((2 * Real.cos (q L * ((j.val : ℝ) - i.val)) : ℝ) : ℂ) := by
      rw [← cos_theta_flip hij σ hs]
      exact cis_pair (theta σ) (theta τ)
    calc
      _ = hop (σ i) (σ j) * (star (ψ σ) * ψ τ) * (star (u σ) * u τ + u σ * star (u τ)) := by
        simp only [plus, minus, twistBy, star_mul, star_star, τ]
        ring
      _ = _ := by rw [hc]; ring

private lemma coeff_of_lt (Jp : ℕ → ℝ) {i j : Fin L} (hij : i < j) :
    twistCoeff L Jp (j - i).val = Jp (ringDist i j) *
      (1 - Real.cos (q L * ((j.val : ℝ) - i.val))) := by
  have h : i.val < j.val := hij
  have hr : ¬ (j.val - i.val = 0 ∨ L ≤ j.val - i.val) := by have := j.isLt; omega
  have hq : 2 * Real.pi * ((j.val : ℝ) - i.val) / (L : ℝ) = q L * ((j.val : ℝ) - i.val) := by
    unfold q
    ring
  rw [Fin.sub_val_of_le hij.le, twistCoeff, ite_eq_right hr, ringDist_eq_of_lt hij,
    Nat.cast_sub h.le, hq]

private lemma coeff_reflect (Jp : ℕ → ℝ) {r : ℕ} (h₀ : 0 < r) (hr : r < L) :
    twistCoeff L Jp (L - r) = twistCoeff L Jp r := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq : 2 * Real.pi * ((L - r : ℕ) : ℝ) / L = 2 * Real.pi - 2 * Real.pi * r / L := by
    rw [Nat.cast_sub hr.le]
    field_simp
  rw [twistCoeff, ite_eq_right (by omega), twistCoeff, ite_eq_right (by omega),
    hq, Real.cos_two_pi_sub, show L - (L - r) = r by omega, min_comm]

private lemma coeff_reverse_of_lt (Jp : ℕ → ℝ) {i j : Fin L} (hij : i < j) :
    twistCoeff L Jp (i - j).val = twistCoeff L Jp (j - i).val := by
  have h : i.val < j.val := hij
  have hj := j.isLt
  have hr : (i - j).val = L - (j.val - i.val) := by
    rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hr, Fin.sub_val_of_le hij.le]
  exact coeff_reflect Jp (by omega) (by omega)

private lemma coeff_symmetric (Jp : ℕ → ℝ) (i j : Fin L) :
    twistCoeff L Jp (i - j).val = twistCoeff L Jp (j - i).val := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact coeff_reverse_of_lt Jp h
  · rfl
  · exact (coeff_reverse_of_lt Jp h).symm

/-- A symmetric array with zero diagonal is counted twice by the sum over all bonds. -/
private lemma triangle_double (a : Fin L → Fin L → ℝ) (hs : ∀ i j, a i j = a j i)
    (hd : ∀ i, a i i = 0) :
    ∑ i, ∑ j, a i j = 2 * ∑ i, ∑ j, if i < j then a i j else 0 := by
  let g (i j : Fin L) := if i < j then a i j else 0
  have ha (i j : Fin L) : a i j = g i j + g j i := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [g, h, not_lt_of_gt h]
    · simp [g, hd]
    · simp [g, h, not_lt_of_gt h, hs i j]
  calc
    _ = ∑ i, ∑ j, (g i j + g j i) := by
      apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; exact ha i j
    _ = (∑ i, ∑ j, g i j) + (∑ i, ∑ j, g j i) := by simp [sum_add_distrib]
    _ = _ := by rw [sum_comm (f := fun i j => g j i), two_mul]

private lemma symmetrize (Jp : ℕ → ℝ) (ψ : Config L → ℂ) :
    ∑ i, ∑ j, twistCoeff L Jp (j - i : Fin L).val * G ψ i j =
      2 * ∑ i, ∑ j, if i < j then twistCoeff L Jp (j - i : Fin L).val * G ψ i j else 0 := by
  apply triangle_double
  · intro i j
    rw [coeff_symmetric Jp j i]
    simp only [G, flipAt_comm i j]
  · intro i
    have := i.neZero
    simp [twistCoeff_zero]

private noncomputable def energy (Jz Jp : ℕ → ℝ) (φ : Config L → ℂ) : ℝ :=
  (ip φ (exchangeH L Jz Jp *ᵥ φ)).re

private lemma energy_eq (Jz Jp : ℕ → ℝ) (φ : Config L → ℂ) :
    energy Jz Jp φ = ∑ i, ∑ j, if i < j then
      Jz (ringDist i j) * (zz φ i j).re + Jp (ringDist i j) * (kk φ i j).re else 0 := by
  simp only [energy, ip_exchangeH, Complex.re_sum]
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
  by_cases h : i < j <;> simp [h, Complex.mul_re]

private lemma ground_energy {Jz Jp : ℕ → ℝ} {E₀ Δ : ℝ} {ψ : Config L → ℂ}
    (hg : GroundData L Jz Jp E₀ Δ ψ) : energy Jz Jp ψ = E₀ := by
  have hi : ip ψ ((E₀ : ℂ) • ψ) = (E₀ : ℂ) * ip ψ ψ := by
    simp only [ip, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply sum_congr rfl; intro σ _; ring
  simp only [energy, hg.eig, hi, hg.norm, mul_one, Complex.ofReal_re]

private lemma gap_twisted {Jz Jp : ℕ → ℝ} {E₀ Δ : ℝ} {ψ : Config L → ℂ}
    (hg : GroundData L Jz Jp E₀ Δ ψ) (v : Config L → ℂ) (hv : ∀ σ, ‖v σ‖ = 1)
    (ho : ip ψ (twistBy v ψ) = 0) : Δ ≤ energy Jz Jp (twistBy v ψ) - E₀ := by
  have hn := (ip_twisted v ψ hv).trans hg.norm
  simpa only [energy, hn, ho, Complex.one_re, Complex.normSq_zero, sub_zero, mul_one]
    using hg.gap (twistBy v ψ)

private lemma energy_change {M : ℕ} {Jz Jp : ℕ → ℝ} {E₀ Δ : ℝ}
    {ψ : Config (2 * M) → ℂ} (hg : GroundData (2 * M) Jz Jp E₀ Δ ψ) :
    energy Jz Jp (plus ψ) + energy Jz Jp (minus ψ) - 2 * energy Jz Jp ψ =
      -2 * ∑ i, ∑ j, if i < j then twistCoeff (2 * M) Jp (j - i).val * G ψ i j else 0 := by
  simp only [energy_eq, Finset.mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
  by_cases h : i < j
  · have hk := congrArg Complex.re (kk_twisted ψ h.ne)
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero] at hk
    simp only [ite_eq_left h, coeff_of_lt Jp h, ← hg.kk_re_eq_G h.ne]
    rw [show zz (plus ψ) i j = zz ψ i j from zz_twisted u ψ norm_u i j,
      show zz (minus ψ) i j = zz ψ i j from zz_twisted _ ψ (fun σ => (norm_star _).trans (norm_u σ)) i j]
    linear_combination Jp (ringDist i j) * hk
  · simp [h]

end TwistAux

open TwistAux in
theorem GroundData.twist_le {M : ℕ} (hM : 2 ≤ M) {Jz Jp : ℕ → ℝ} {E₀ Δ : ℝ}
    {ψ : Config (2 * M) → ℂ} (hg : GroundData (2 * M) Jz Jp E₀ Δ ψ) :
    Δ ≤ -(1 / 2) * ∑ i : Fin (2 * M), ∑ j : Fin (2 * M),
      twistCoeff (2 * M) Jp (j - i).val * G ψ i j := by
  have : NeZero (2 * M) := NeZero.of_pos (by omega)
  obtain ⟨hp, hm⟩ := orthogonal hg
  have gp : Δ ≤ energy Jz Jp (plus ψ) - E₀ := gap_twisted hg u norm_u hp
  have gm : Δ ≤ energy Jz Jp (minus ψ) - E₀ :=
    gap_twisted hg _ (fun σ => (norm_star _).trans (norm_u σ)) hm
  have he := energy_change hg
  rw [ground_energy hg] at he
  rw [symmetrize Jp ψ]
  linarith only [gp, gm, he]

end LSM
