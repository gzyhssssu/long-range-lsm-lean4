import LSM.Open.Prelim

/-!
# Open problem, the twist current

`Q_q = ∑_j q_j S^z_j` (`zwave q`). Its rotation of `H` is the current `curr (kap Jp q)`,
`turn Q H = i[Q,H] = ∑_{i≠j} J^⊥(d_ij) (q_i - q_j) S^x_i S^y_j`, and the second rotation has
expectation `-∑_{i<j} J^⊥(d_ij) (q_i-q_j)² G_ij`. With the cosine and sine profiles
`cosq`, `sinq` of the linear twist, `(c_i-c_j)² + (s_i-s_j)² = 2(1 - cos(2π(j-i)/L))`, so the twist
energy of `GroundData.twist_le` splits into the two first energy moments (`twist_split`).
-/

open Matrix Complex Finset
open LSM.Spec
open scoped Matrix.Norms.L2Operator

namespace LSM

namespace OpenAux

open FSumAux

variable {L : ℕ}

/-- `Q_q = ∑_j q_j S^z_j`. -/
noncomputable def zwave (q : Fin L → ℝ) : Op L := ∑ j, (q j : ℂ) • Sz j

/-- A transverse current `∑_{i,j} κ_ij S^x_i S^y_j`. -/
noncomputable def curr (κ : Fin L → Fin L → ℝ) : Op L := ∑ i, ∑ j, (κ i j : ℂ) • (Sx i * Sy j)

/-- Current coefficients of `i[Q_q, H]`: `κ_ij = J^⊥(d_ij) (q_i - q_j)` off the diagonal. -/
noncomputable def kap (Jp : ℕ → ℝ) (q : Fin L → ℝ) (i j : Fin L) : ℝ :=
  if i = j then 0 else Jp (ringDist i j) * (q i - q j)

theorem kap_self (Jp : ℕ → ℝ) (q : Fin L → ℝ) (i : Fin L) : kap Jp q i i = 0 := by
  simp [kap]

theorem zwave_hermitian (q : Fin L → ℝ) : (zwave q).IsHermitian := by
  have hz (i : Fin L) : (Sz i)ᴴ = Sz i := (LRAux.spin_hermitian .z i).eq
  change (zwave q)ᴴ = _
  simp [zwave, conjTranspose_sum, conjTranspose_smul, hz]

theorem curr_hermitian (κ : Fin L → Fin L → ℝ) (hκ : ∀ i, κ i i = 0) : (curr κ).IsHermitian := by
  unfold curr
  refine isSelfAdjoint_sum _ fun i _ => isSelfAdjoint_sum _ fun j _ => ?_
  by_cases h : i = j
  · subst j; simp [hκ]
  · have hxy : (Sx i * Sy j).IsHermitian :=
      ((LRAux.spin_hermitian .x i).commute_iff (LRAux.spin_hermitian .y j)).mp
        (LRAux.spin_commute .x .y h)
    change (_ • _)ᴴ = _
    simp [conjTranspose_smul, hxy.eq]

private lemma cur_zx (i j : Fin L) : turn (Sz i) (Sx j) = if i = j then -Sy j else 0 := by
  have e : turn (Sz i) (Sx j) = -turn (Sx j) (Sz i) := by
    simp [turn_apply, ← smul_neg]
  rw [e, turn_xz]
  by_cases h : i = j <;> simp [h, Ne.symm]

private lemma cur_zy (i j : Fin L) : turn (Sz i) (Sy j) = if i = j then Sx j else 0 := by
  by_cases h : i = j
  · subst i
    simp only [ite_true]
    have e (a : Fin 2) : I * (zv a * yv a - yv a * zv (a+1)) = 1/2 := by
      fin_cases a <;> norm_num [yv, zv, Complex.ext_iff, Complex.mul_re, Complex.mul_im]
    apply ext_iff_mulVec.mpr; intro v; funext σ
    simp only [turn_apply, smul_mulVec, sub_mulVec, ← mulVec_mulVec, Sz_mulVec, Sy_mulVec,
      Sx_mulVec, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, flipAt_apply_self]
    linear_combination v (flipAt j σ) * e (σ j)
  · have e : Sz i * Sy j = Sy j * Sz i := (LRAux.spin_commute .z .y h).eq
    simp [turn_apply, h, e]

private lemma cur_zz (i j : Fin L) : turn (Sz i) (Sz j) = 0 := by
  have e : Sz i * Sz j = Sz j * Sz i := (Matrix.commute_diagonal _ _).eq
  rw [turn_apply, e, sub_self, smul_zero]

private lemma cur_wave_x (q : Fin L → ℝ) (j : Fin L) :
    turn (zwave q) (Sx j) = (-(q j : ℂ)) • Sy j := by
  simp [zwave, map_sum, LinearMap.sum_apply, cur_zx, smul_ite]

private lemma cur_wave_y (q : Fin L → ℝ) (j : Fin L) :
    turn (zwave q) (Sy j) = (q j : ℂ) • Sx j := by
  simp [zwave, map_sum, LinearMap.sum_apply, cur_zy, smul_ite]

private lemma cur_wave_z (q : Fin L → ℝ) (j : Fin L) : turn (zwave q) (Sz j) = 0 := by
  simp [zwave, map_sum, LinearMap.sum_apply, cur_zz]

private lemma cur_fold {A : Type*} [AddCommMonoid A] (a : Fin L → Fin L → A)
    (hd : ∀ i, a i i = 0) :
    ∑ i, ∑ j, a i j = ∑ i, ∑ j, if i < j then a i j + a j i else 0 := by
  let g (i j : Fin L) := if i < j then a i j else 0
  let r (i j : Fin L) := if i < j then a j i else 0
  have e (i j) : a i j = g i j + r j i := by
    rcases lt_trichotomy i j with h | rfl | h <;> simp [g, r, *, not_lt_of_gt]
  calc
    _ = ∑ i, ∑ j, (g i j + r j i) := by
      apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; exact e i j
    _ = (∑ i, ∑ j, g i j) + ∑ i, ∑ j, r i j := by
      simp only [sum_add_distrib]; rw [sum_comm (f := fun i j => r j i)]
    _ = _ := by
      simp only [← sum_add_distrib]; apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro j _; by_cases h : i < j <;> simp [g,r,h]

/-- `i[Q_q, H] = ∑_{i≠j} J^⊥(d_ij)(q_i - q_j) S^x_i S^y_j`. -/
theorem turn_zwave_exchangeH (Jz Jp : ℕ → ℝ) (q : Fin L → ℝ) :
    turn (zwave q) (exchangeH L Jz Jp) = curr (kap Jp q) := by
  unfold curr
  rw [cur_fold _ (fun i => by simp [kap_self])]
  simp only [exchangeH, map_sum]
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
  by_cases h : i < j
  · have e : Sy i * Sx j = Sx j * Sy i := (LRAux.spin_commute .y .x h.ne).eq
    simp only [ite_eq_left h, map_add, map_smul, turn_mul, cur_wave_x, cur_wave_y, cur_wave_z,
      zero_mul, mul_zero, add_zero, smul_zero, zero_add, smul_mul_assoc, mul_smul_comm, e,
      kap, ite_eq_right h.ne, ite_eq_right h.ne.symm, ringDist_comm j i,
      Complex.ofReal_mul, Complex.ofReal_sub]
    module
  · simp [h]

/-- Cosine profile of the linear twist. -/
noncomputable def cosq (L : ℕ) (j : Fin L) : ℝ := Real.cos (2 * Real.pi * ((j : ℕ) : ℝ) / L)

/-- Sine profile of the linear twist. -/
noncomputable def sinq (L : ℕ) (j : Fin L) : ℝ := Real.sin (2 * Real.pi * ((j : ℕ) : ℝ) / L)

private lemma cur_coeff_reflect (Jp : ℕ → ℝ) {r : ℕ} (h₀ : 0 < r) (hr : r < L) :
    twistCoeff L Jp (L - r) = twistCoeff L Jp r := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq : 2 * Real.pi * ((L - r : ℕ) : ℝ) / L = 2 * Real.pi - 2 * Real.pi * r / L := by
    rw [Nat.cast_sub hr.le]
    field_simp
  rw [twistCoeff, ite_eq_right (by omega), twistCoeff, ite_eq_right (by omega),
    hq, Real.cos_two_pi_sub, show L - (L - r) = r by omega, min_comm]

private lemma cur_coeff_reverse (Jp : ℕ → ℝ) {i j : Fin L} (hij : i < j) :
    twistCoeff L Jp (i - j).val = twistCoeff L Jp (j - i).val := by
  have h : i.val < j.val := hij
  have hj := j.isLt
  have hr : (i - j).val = L - (j.val - i.val) := by
    rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hr, Fin.sub_val_of_le hij.le]
  exact cur_coeff_reflect Jp (by omega) (by omega)

private lemma cur_trig (x y : ℝ) :
    (Real.cos x - Real.cos y)^2 + (Real.sin x - Real.sin y)^2 = 2 * (1 - Real.cos (y-x)) := by
  rw [Real.cos_sub]
  linarith only [Real.sin_sq_add_cos_sq x, Real.sin_sq_add_cos_sq y]

/-- The twist energy splits into the cosine and sine channels. -/
theorem twist_split (Jp : ℕ → ℝ) (G' : Fin L → Fin L → ℝ) (hG : ∀ i j, G' i j = G' j i) :
    -(1 / 2) * ∑ i : Fin L, ∑ j : Fin L, twistCoeff L Jp (j - i).val * G' i j =
      -(1 / 2) * ∑ i : Fin L, ∑ j : Fin L, if i < j then
        Jp (ringDist i j) * ((cosq L i - cosq L j) ^ 2 + (sinq L i - sinq L j) ^ 2) * G' i j
        else 0 := by
  congr 1
  rw [cur_fold (fun i j => twistCoeff L Jp (j - i).val * G' i j) (fun i => by
    have := i.neZero; simp [twistCoeff_zero])]
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
  by_cases h : i < j
  · rw [ite_eq_left h, ite_eq_left h, cur_coeff_reverse Jp h, hG j i]
    have h' : i.val < j.val := h
    have hr : ¬ (j.val - i.val = 0 ∨ L ≤ j.val - i.val) := by have := j.isLt; omega
    simp only [cosq, sinq, cur_trig, Fin.sub_val_of_le h.le, twistCoeff, ite_eq_right hr,
      ringDist_eq_of_lt h, Nat.cast_sub h'.le]
    rw [show 2 * Real.pi * ((j.val : ℝ) - i.val) / L =
      2 * Real.pi * j.val / L - 2 * Real.pi * i.val / L by ring]
    ring
  · simp [h]

private lemma cur_ev_transverse {i j : Fin L} (h : i ≠ j) (ψ : Config L → ℂ) :
    ev ψ (Sx i * Sx j + Sy i * Sy j) = kk ψ i j := by
  have e (a b : Fin 2) : hop a b = (1 / 2 : ℂ) * (1 / 2) + yv a * yv b := by
    fin_cases a <;> fin_cases b <;> norm_num [hop, yv, div_mul_div_comm, Complex.I_mul_I]
  change (∑ σ, star (ψ σ) * ((Sx i * Sx j + Sy i * Sy j) *ᵥ ψ) σ) = _
  unfold kk
  apply sum_congr rfl; intro σ _
  simp only [Matrix.add_mulVec, Pi.add_apply, ← Matrix.mulVec_mulVec, Sx_mulVec, Sy_mulVec,
    flipAt_apply_of_ne h.symm, flipAt_comm j i, e]
  ring

private lemma cur_turn2 (q : Fin L → ℝ) (i j : Fin L) :
    turn (zwave q) (turn (zwave q) (Sx i * Sx j + Sy i * Sy j)) =
      (-((q i - q j)^2 : ℝ) : ℂ) • (Sx i * Sx j + Sy i * Sy j) := by
  simp only [turn_mul, cur_wave_x, cur_wave_y, smul_mul_assoc, mul_smul_comm, map_add, map_smul,
    Complex.ofReal_sub, Complex.ofReal_pow]
  module

end OpenAux

open OpenAux FSumAux

variable {M : ℕ} {Jz Jp : ℕ → ℝ} {E₀ Δ : ℝ} {ψ : Config (2 * M) → ℂ}

/-- `Re ⟨[Q,[H,Q]]⟩ = -∑_{i<j} J^⊥(d_ij) (q_i - q_j)² G_ij`. -/
theorem GroundData.re_ev_turn2_zwave (hg : GroundData (2 * M) Jz Jp E₀ Δ ψ)
    (q : Fin (2 * M) → ℝ) :
    (ev ψ (turn (zwave q) (turn (zwave q) (exchangeH (2 * M) Jz Jp)))).re =
      -∑ i : Fin (2 * M), ∑ j : Fin (2 * M),
        if i < j then Jp (ringDist i j) * (q i - q j) ^ 2 * G ψ i j else 0 := by
  simp only [exchangeH, map_sum, Complex.re_sum, ← sum_neg_distrib]
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
  by_cases h : i < j
  · let Z := Sz i * Sz j
    let B := Sx i * Sx j + Sy i * Sy j
    have hz : turn (zwave q) Z = 0 := by simp [Z, turn_mul, cur_wave_z]
    have hb : turn (zwave q) (turn (zwave q) B) = (-((q i - q j)^2 : ℝ) : ℂ) • B :=
      cur_turn2 q i j
    have hev : ev ψ B = kk ψ i j := cur_ev_transverse h.ne ψ
    rw [ite_eq_left h, ite_eq_left h]
    change (ev ψ (turn (zwave q) (turn (zwave q) ((_ : ℂ) • Z + (_ : ℂ) • B)))).re = _
    simp only [map_add, map_smul, hz, smul_zero, zero_add, hb, hev, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im, neg_zero,
      zero_mul, sub_zero, hg.kk_re_eq_G h.ne]
    ring
  · simp [h]

end LSM
