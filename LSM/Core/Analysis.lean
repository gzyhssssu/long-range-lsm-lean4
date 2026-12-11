import LSM.Spec.Statements
import Mathlib

/-!
# Ring distance, `ζ(α)` and the twist coefficients
-/

open Finset
open LSM.Spec

namespace LSM

theorem ringDist_comm {L : ℕ} (i j : Fin L) : ringDist i j = ringDist j i := by
  unfold ringDist; exact min_comm _ _

private theorem neZero_of_fin {L : ℕ} (i : Fin L) : NeZero L := ⟨by rintro rfl; exact i.elim0⟩

theorem one_le_ringDist {L : ℕ} {i j : Fin L} (h : i ≠ j) : 1 ≤ ringDist i j := by
  unfold ringDist
  rcases lt_or_gt_of_ne h with hij | hij
  · have h1 : ((j - i : Fin L) : ℕ) = j - i := Fin.coe_sub_iff_le.mpr hij.le
    have h2 : ((i - j : Fin L) : ℕ) = L + i - j := Fin.coe_sub_iff_lt.mpr hij
    have : (i : ℕ) < j := hij
    have : (j : ℕ) < L := j.isLt
    rw [h1, h2]; omega
  · have h1 : ((i - j : Fin L) : ℕ) = i - j := Fin.coe_sub_iff_le.mpr hij.le
    have h2 : ((j - i : Fin L) : ℕ) = L + j - i := Fin.coe_sub_iff_lt.mpr hij
    have : (j : ℕ) < i := hij
    have : (i : ℕ) < L := i.isLt
    rw [h1, h2]; omega

theorem two_mul_ringDist_le {L : ℕ} (i j : Fin L) : 2 * ringDist i j ≤ L := by
  unfold ringDist
  rcases lt_trichotomy i j with hij | rfl | hij
  · have h1 : ((j - i : Fin L) : ℕ) = j - i := Fin.coe_sub_iff_le.mpr hij.le
    have h2 : ((i - j : Fin L) : ℕ) = L + i - j := Fin.coe_sub_iff_lt.mpr hij
    have : (i : ℕ) < j := hij
    have : (j : ℕ) < L := j.isLt
    rw [h1, h2]; omega
  · have := neZero_of_fin i
    simp
  · have h1 : ((i - j : Fin L) : ℕ) = i - j := Fin.coe_sub_iff_le.mpr hij.le
    have h2 : ((j - i : Fin L) : ℕ) = L + j - i := Fin.coe_sub_iff_lt.mpr hij
    have : (j : ℕ) < i := hij
    have : (i : ℕ) < L := i.isLt
    rw [h1, h2]; omega

theorem ringDist_finRotate {L : ℕ} (i j : Fin L) :
    ringDist (finRotate L i) (finRotate L j) = ringDist i j := by
  have := neZero_of_fin i
  simp only [finRotate_apply, ringDist, add_sub_add_right_eq_sub]

theorem ringDist_eq_of_lt {L : ℕ} {i j : Fin L} (h : i < j) :
    ringDist i j = min (j.val - i.val) (L - (j.val - i.val)) := by
  unfold ringDist
  have h1 : ((j - i : Fin L) : ℕ) = j - i := Fin.coe_sub_iff_le.mpr h.le
  have h2 : ((i - j : Fin L) : ℕ) = L + i - j := Fin.coe_sub_iff_lt.mpr h
  have : (i : ℕ) < j := h
  have : (j : ℕ) < L := j.isLt
  rw [h1, h2]; congr 1; omega

theorem summable_zeta {α : ℝ} (hα : 1 < α) :
    Summable fun r : ℕ => ((r : ℝ) + 1) ^ (-α) := by
  have h := (Real.summable_one_div_nat_rpow (p := α)).mpr hα
  have h2 := (summable_nat_add_iff 1).mpr h
  refine h2.congr fun n => ?_
  push_cast
  rw [Real.rpow_neg (by positivity), one_div]

theorem zeta_pos {α : ℝ} (hα : 1 < α) : 0 < zeta α := by
  unfold zeta
  exact (summable_zeta hα).tsum_pos (fun n => by positivity) 0 (by simp)

private theorem sum_fin_val_rpow_le {L : ℕ} {α : ℝ} (hα : 1 < α) :
    ∑ k : Fin L, ((k : ℕ) : ℝ) ^ (-α) ≤ zeta α := by
  rw [Fin.sum_univ_eq_sum_range (fun k => ((k : ℕ) : ℝ) ^ (-α)) L]
  have hz : ((0 : ℕ) : ℝ) ^ (-α) = 0 := by
    simp only [Nat.cast_zero]; exact Real.zero_rpow (by linarith)
  rcases L with _ | n
  · simp only [range_zero, sum_empty]; exact (zeta_pos hα).le
  rw [Finset.sum_range_succ', hz, add_zero]
  calc ∑ k ∈ range n, (((k + 1 : ℕ) : ℕ) : ℝ) ^ (-α)
      = ∑ k ∈ range n, (((k : ℕ) : ℝ) + 1) ^ (-α) := by
        apply Finset.sum_congr rfl; intro k _; push_cast; rfl
    _ ≤ zeta α := (summable_zeta hα).sum_le_tsum _ (fun _ _ => by positivity)

/-- At most two partners per distance: `∑_{j ≠ i} d(i,j)^{-α} ≤ 2 ζ(α)`. -/
theorem sum_ringDist_rpow_le {L : ℕ} {α : ℝ} (hα : 1 < α) (i : Fin L) :
    ∑ j ∈ univ.erase i, ((ringDist i j : ℕ) : ℝ) ^ (-α) ≤ 2 * zeta α := by
  have hpt : ∀ j : Fin L, ((ringDist i j : ℕ) : ℝ) ^ (-α) ≤
      (((j - i : Fin L) : ℕ) : ℝ) ^ (-α) + (((i - j : Fin L) : ℕ) : ℝ) ^ (-α) := by
    intro j
    unfold ringDist
    rcases min_choice ((j - i : Fin L) : ℕ) ((i - j : Fin L) : ℕ) with h | h <;> rw [h]
    · have : (0 : ℝ) ≤ (((i - j : Fin L) : ℕ) : ℝ) ^ (-α) := by positivity
      linarith
    · have : (0 : ℝ) ≤ (((j - i : Fin L) : ℕ) : ℝ) ^ (-α) := by positivity
      linarith
  calc ∑ j ∈ univ.erase i, ((ringDist i j : ℕ) : ℝ) ^ (-α)
      ≤ ∑ j : Fin L, ((ringDist i j : ℕ) : ℝ) ^ (-α) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun _ _ _ => by positivity)
    _ ≤ ∑ j : Fin L, ((((j - i : Fin L) : ℕ) : ℝ) ^ (-α) + (((i - j : Fin L) : ℕ) : ℝ) ^ (-α)) :=
        Finset.sum_le_sum fun j _ => hpt j
    _ = ∑ k : Fin L, ((k : ℕ) : ℝ) ^ (-α) + ∑ k : Fin L, ((k : ℕ) : ℝ) ^ (-α) := by
        rw [Finset.sum_add_distrib]
        have := neZero_of_fin i
        congr 1
        · exact Fintype.sum_equiv (Equiv.subRight i) _ _ (fun _ => rfl)
        · exact Fintype.sum_equiv (Equiv.subLeft i) _ _ (fun _ => rfl)
    _ ≤ zeta α + zeta α := add_le_add (sum_fin_val_rpow_le hα) (sum_fin_val_rpow_le hα)
    _ = 2 * zeta α := by ring

theorem twistCoeff_zero {L : ℕ} (Jp : ℕ → ℝ) : twistCoeff L Jp 0 = 0 := by
  simp [twistCoeff]

/-- `|a_r| ≤ C d(r)^{-α} (1 - cos q₁ r) ≤ C b_α L^{-α}`. -/
theorem abs_twistCoeff_le {L : ℕ} {α C : ℝ} {Jz Jp : ℕ → ℝ} (hα : 1 < α) (hα2 : α ≤ 2)
    (hC : 0 < C) (hJ : InClass α C Jz Jp) (r : ℕ) :
    |twistCoeff L Jp r| ≤ C * bconst α * (L : ℝ) ^ (-α) := by
  have hb : 0 < bconst α := by unfold bconst; positivity
  unfold twistCoeff
  split_ifs with h
  · simp only [abs_zero]; positivity
  push Not at h
  obtain ⟨hr0, hrL⟩ := h
  set d := min r (L - r) with hd
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 * d ≤ L := by omega
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  -- the transverse coupling
  have hJp : |Jp d| ≤ C * (d : ℝ) ^ (-α) := by
    have := hJ d hd1
    have := abs_nonneg (Jz d)
    linarith
  -- the twist factor
  have hcos : Real.cos (2 * Real.pi * r / L) = Real.cos (2 * Real.pi * d / L) := by
    rcases min_choice r (L - r) with h' | h'
    · rw [hd, h']
    · rw [hd, h']
      have : ((L - r : ℕ) : ℝ) = L - r := by push_cast [hrL.le]; ring
      rw [this]
      have : 2 * Real.pi * (L - r) / L = 2 * Real.pi - 2 * Real.pi * r / L := by
        field_simp
      rw [this, Real.cos_two_pi_sub]
  have hchi0 : 0 ≤ 1 - Real.cos (2 * Real.pi * r / L) := by
    linarith [Real.cos_le_one (2 * Real.pi * r / L)]
  have hchi : 1 - Real.cos (2 * Real.pi * r / L) ≤ 2 * Real.pi ^ 2 * (d : ℝ) ^ 2 / (L : ℝ) ^ 2 := by
    rw [hcos]
    have := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * d / L)
    have e : (2 * Real.pi * d / L) ^ 2 / 2 = 2 * Real.pi ^ 2 * (d : ℝ) ^ 2 / (L : ℝ) ^ 2 := by
      field_simp
    linarith
  -- combine
  have hpow : (d : ℝ) ^ (-α) * (d : ℝ) ^ 2 ≤ ((L : ℝ) / 2) ^ (2 - α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hdpos]
    have : -α + ((2 : ℕ) : ℝ) = 2 - α := by push_cast; ring
    rw [this]
    apply Real.rpow_le_rpow (by positivity) _ (by linarith)
    have : (2 * d : ℝ) ≤ L := by exact_mod_cast hd2
    linarith
  have hLb : ((L : ℝ) / 2) ^ (2 - α) / (L : ℝ) ^ 2 * (2 * Real.pi ^ 2) = bconst α * (L : ℝ) ^ (-α) := by
    unfold bconst
    rw [Real.div_rpow hLpos.le (by norm_num), Real.rpow_sub hLpos, Real.rpow_sub (by norm_num : (0:ℝ) < 2),
      Real.rpow_sub (by norm_num : (0:ℝ) < 2), Real.rpow_neg hLpos.le]
    have h2 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    have hL2 : (L : ℝ) ^ (2 : ℝ) = (L : ℝ) ^ 2 := by exact_mod_cast Real.rpow_natCast (L : ℝ) 2
    rw [h2, hL2, Real.rpow_one]
    have : (0 : ℝ) < (L : ℝ) ^ α := Real.rpow_pos_of_pos hLpos α
    have : (0 : ℝ) < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
    field_simp
    ring
  rw [abs_mul, abs_of_nonneg hchi0]
  calc |Jp d| * (1 - Real.cos (2 * Real.pi * r / L))
      ≤ C * (d : ℝ) ^ (-α) * (2 * Real.pi ^ 2 * (d : ℝ) ^ 2 / (L : ℝ) ^ 2) :=
        mul_le_mul hJp hchi hchi0 (by positivity)
    _ = C * ((d : ℝ) ^ (-α) * (d : ℝ) ^ 2) / (L : ℝ) ^ 2 * (2 * Real.pi ^ 2) := by ring
    _ ≤ C * (((L : ℝ) / 2) ^ (2 - α)) / (L : ℝ) ^ 2 * (2 * Real.pi ^ 2) := by gcongr
    _ = C * (((L : ℝ) / 2) ^ (2 - α) / (L : ℝ) ^ 2 * (2 * Real.pi ^ 2)) := by ring
    _ = C * bconst α * (L : ℝ) ^ (-α) := by rw [hLb]; ring

end LSM
