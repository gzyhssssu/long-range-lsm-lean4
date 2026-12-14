import LSM.Open.Current

/-!
# Open problem, the squared current coefficients

`∑_{i,j} (κ^c_ij² + κ^s_ij²) = ∑_{i≠j} J^⊥(d)² · 2(1 - cos(2π(j-i)/L)) ≤ ∑_{i≠j} C² d^{-2α} (2πd/L)²`
and `d^{2-2α} ≤ d^{-α} L^{2-α}` (`d ≤ L`, `α ≤ 2`), so with `∑_{j≠i} d^{-α} ≤ 2ζ(α)` the total is at most
`8π² C² ζ(α) L^{1-α}`.
-/

open Matrix Complex Finset
open LSM.Spec

namespace LSM

open OpenAux

variable {M : ℕ} {α C : ℝ} {Jz Jp : ℕ → ℝ}

private theorem chord_sq_le_of_lt {L : ℕ} {i j : Fin L} (hij : i < j) :
    (cosq L i - cosq L j) ^ 2 + (sinq L i - sinq L j) ^ 2 ≤
      (2 * Real.pi * ringDist i j / L) ^ 2 := by
  let θ (k : Fin L) := 2 * Real.pi * k.val / L
  have hchord : (cosq L i - cosq L j) ^ 2 + (sinq L i - sinq L j) ^ 2 =
      2 - 2 * Real.cos (θ j - θ i) := by
    change (Real.cos (θ i) - Real.cos (θ j)) ^ 2 + (Real.sin (θ i) - Real.sin (θ j)) ^ 2 = _
    rw [Real.cos_sub]
    nlinarith [Real.sin_sq_add_cos_sq (θ i), Real.sin_sq_add_cos_sq (θ j)]
  let r := j.val - i.val
  have hr : r ≤ L := by dsimp [r]; omega
  have hθ : θ j - θ i = 2 * Real.pi * r / L := by
    dsimp [θ, r]; rw [Nat.cast_sub (show i.val ≤ j.val from hij.le)]; ring
  have hL : (L : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt))
  have hcos : Real.cos (2 * Real.pi * r / L) = Real.cos (2 * Real.pi * ringDist i j / L) := by
    rw [ringDist_eq_of_lt hij]
    change _ = Real.cos (2 * Real.pi * (min r (L-r) : ℕ) / L)
    rcases min_choice r (L-r) with h | h
    · rw [h]
    · rw [h, Nat.cast_sub hr]
      have he : 2 * Real.pi * ((L : ℝ) - r) / L = 2 * Real.pi - 2 * Real.pi * r / L := by
        field_simp
      rw [he, Real.cos_two_pi_sub]
  rw [hchord, hθ, hcos]
  linarith [Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * ringDist i j / L)]

private theorem kap_pair_le {L : ℕ} (hα2 : α ≤ 2) (hC : 0 < C) (hJ : InClass α C Jz Jp)
    {i j : Fin L} (hij : i ≠ j) :
    kap Jp (cosq L) i j ^ 2 + kap Jp (sinq L) i j ^ 2 ≤
      4 * Real.pi ^ 2 * C ^ 2 * (L : ℝ) ^ (-α) * (ringDist i j : ℝ) ^ (-α) := by
  let d := ringDist i j
  have hd1 : 1 ≤ d := one_le_ringDist hij
  have hd : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hdL : (d : ℝ) ≤ L := by
    have : 2 * d ≤ L := two_mul_ringDist_le i j
    exact_mod_cast (show d ≤ L by omega)
  have hL : (0 : ℝ) < L := hd.trans_le hdL
  have hJp : |Jp d| ≤ C * (d : ℝ) ^ (-α) := by
    have := hJ d hd1
    linarith [abs_nonneg (Jz d)]
  have hJ2 : Jp d ^ 2 ≤ (C * (d : ℝ) ^ (-α)) ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hJp 2
  have hc : (cosq L i - cosq L j) ^ 2 + (sinq L i - sinq L j) ^ 2 ≤
      (2 * Real.pi * d / L) ^ 2 := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact chord_sq_le_of_lt h
    · have := chord_sq_le_of_lt h
      rw [ringDist_comm] at this
      dsimp [d]; nlinarith
  have hp : (d : ℝ) ^ (-α) * (d : ℝ) ^ 2 ≤ (L : ℝ) ^ (-α) * (L : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast (L : ℝ), ← Real.rpow_add hd, ← Real.rpow_add hL]
    apply Real.rpow_le_rpow hd.le hdL
    norm_num; linarith
  simp [kap, hij]
  change (Jp d * _) ^ 2 + (Jp d * _) ^ 2 ≤ _
  calc _ = Jp d ^ 2 * ((cosq L i - cosq L j) ^ 2 + (sinq L i - sinq L j) ^ 2) := by ring
       _ ≤ (C * (d : ℝ) ^ (-α)) ^ 2 * (2 * Real.pi * d / L) ^ 2 :=
           mul_le_mul hJ2 hc (by positivity) (by positivity)
       _ = (4 * Real.pi ^ 2 * C ^ 2 * (d : ℝ) ^ (-α) / (L : ℝ) ^ 2) *
           ((d : ℝ) ^ (-α) * (d : ℝ) ^ 2) := by ring
       _ ≤ _ := (mul_le_mul_of_nonneg_left hp (by positivity :
             0 ≤ 4 * Real.pi ^ 2 * C ^ 2 * (d : ℝ) ^ (-α) / (L : ℝ) ^ 2)).trans_eq (by
               change _ = 4 * Real.pi ^ 2 * C ^ 2 * (L : ℝ) ^ (-α) * (d : ℝ) ^ (-α)
               field_simp)

theorem kap_sq_sum_le (hα : 1 < α) (hα2 : α ≤ 2) (hC : 0 < C) (hJ : InClass α C Jz Jp)
    (hM : 1 ≤ M) :
    ∑ i : Fin (2 * M), ∑ j : Fin (2 * M),
        (kap Jp (cosq (2 * M)) i j ^ 2 + kap Jp (sinq (2 * M)) i j ^ 2) ≤
      8 * Real.pi ^ 2 * C ^ 2 * zeta α * ((2 * M : ℕ) : ℝ) ^ (1 - α) := by
  classical
  let L := 2 * M
  have hL : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by dsimp [L]; omega)
  let K := 4 * Real.pi ^ 2 * C ^ 2 * (L : ℝ) ^ (-α)
  let f (i j : Fin L) := kap Jp (cosq L) i j ^ 2 + kap Jp (sinq L) i j ^ 2
  change ∑ i, ∑ j, f i j ≤ _
  have hrow (i : Fin L) : ∑ j, f i j ≤ K * (2 * zeta α) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have hz : f i i = 0 := by simp [f, kap_self]
    rw [hz, add_zero]
    calc _ ≤ ∑ j ∈ univ.erase i, K * (ringDist i j : ℝ) ^ (-α) :=
             Finset.sum_le_sum fun j hj => kap_pair_le hα2 hC hJ (Finset.ne_of_mem_erase hj).symm
         _ = _ := (Finset.mul_sum ..).symm
         _ ≤ _ := mul_le_mul_of_nonneg_left (sum_ringDist_rpow_le hα i) (by dsimp [K]; positivity)
  calc _ ≤ ∑ _i : Fin L, K * (2 * zeta α) := Finset.sum_le_sum fun i _ => hrow i
       _ = (L : ℝ) * (K * (2 * zeta α)) := by simp
       _ = _ := by
         change _ = 8 * Real.pi ^ 2 * C ^ 2 * zeta α * (L : ℝ) ^ (1 - α)
         rw [sub_eq_add_neg, Real.rpow_add hL, Real.rpow_one]; dsimp [K]; ring

end LSM
