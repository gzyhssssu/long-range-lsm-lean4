import LSM.Gen.Fields

/-!
# Linear transverse fields

Only the two endpoints of a bond contribute to either commutator with a linear
field. The strength bound then controls the full double commutator by the sum
of the squared coefficients, with no dependence on the number of sites.
-/

open LSM.Spec.Gen Matrix Complex Finset
open scoped Matrix.Norms.L2Operator

namespace LSM.Gen

variable {n L : ℕ} {Jz Jp : Fin L → Fin L → ℝ} {E Δ J : ℝ} {ψ : Conf n L → ℂ}

private theorem turn_pfield_local (ε : Fin L → Bool) (f : Fin L → ℝ) {u v : Fin L}
    (huv : u ≠ v) {A : Op n L} (hc : ∀ k, k ≠ u → k ≠ v → Commute (pop n ε k) A) :
    turn (pfield n ε f) A = turn ((f u : ℂ) • pop n ε u + (f v : ℂ) • pop n ε v) A := by
  let g (k : Fin L) := (f k : ℂ) • pop n ε k
  change turn.flip A (∑ k, g k) = turn.flip A (g u + g v)
  rw [← Finset.sum_pair (f := g) huv, map_sum, map_sum]
  symm
  refine sum_subset (subset_univ _) fun k _ hk => ?_
  simp only [mem_insert, mem_singleton, not_or] at hk
  have hm : Commute (g k) A := (hc k hk.1 hk.2).smul_left _
  change turn (g k) A = 0
  rw [turn_apply, hm.eq, sub_self, smul_zero]

private theorem norm_turn_pfield_bond (n : ℕ) (Jz Jp : Fin L → Fin L → ℝ)
    (ε : Fin L → Bool) (f : Fin L → ℝ) {u v : Fin L} (huv : u ≠ v) :
    ‖turn (pfield n ε f) (turn (pfield n ε f) (bond n Jz Jp u v))‖ ≤
      8 * ((n : ℝ) / 2) ^ 2 * (‖bond n Jz Jp u v‖ * (f u ^ 2 + f v ^ 2)) := by
  let B := bond n Jz Jp u v
  let F := (f u : ℂ) • pop n ε u + (f v : ℂ) • pop n ε v
  have hb (k) (hu : k ≠ u) (hv : k ≠ v) : Commute (pop n ε k) B :=
    (bond_commute_pop n Jz Jp ε hu hv).symm
  have ht (k) (hu : k ≠ u) (hv : k ≠ v) : Commute (pop n ε k) (turn F B) :=
    commute_turn (((pop_commute n ε k u).smul_right _).add_right
      ((pop_commute n ε k v).smul_right _)) (hb k hu hv)
  rw [turn_pfield_local ε f huv hb, turn_pfield_local ε f huv ht]
  have hF : ‖F‖ ≤ (|f u| + |f v|) * ((n : ℝ) / 2) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (norm_pop_le n ε u) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (norm_pop_le n ε v) (abs_nonneg _))
  have hF₂ : ‖F‖ ^ 2 ≤ 2 * (f u ^ 2 + f v ^ 2) * ((n : ℝ) / 2) ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hF 2).trans ?_
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    simpa only [sq_abs] using (add_sq_le (a := |f u|) (b := |f v|))
  calc
    _ ≤ 2 * ‖F‖ * (2 * ‖F‖ * ‖B‖) := (norm_turn F _).trans
      (mul_le_mul_of_nonneg_left (norm_turn F B) (by positivity))
    _ = 4 * ‖F‖ ^ 2 * ‖B‖ := by ring
    _ ≤ 4 * (2 * (f u ^ 2 + f v ^ 2) * ((n : ℝ) / 2) ^ 2) * ‖B‖ := by gcongr
    _ = _ := by unfold B; ring

private theorem norm_turn_pfield_pairH (hz : Symm Jz) (hp : Symm Jp) (hs : Strength n Jz Jp J)
    (ε : Fin L → Bool) (f : Fin L → ℝ) :
    ‖turn (pfield n ε f) (turn (pfield n ε f) (pairH n Jz Jp))‖ ≤
      8 * ((n : ℝ) / 2) ^ 2 * (J * ∑ i, f i ^ 2) := by
  simp only [pairH, map_sum]
  calc
    _ ≤ 8 * ((n : ℝ) / 2) ^ 2 *
        ∑ i, ∑ j, if i < j then ‖bond n Jz Jp i j‖ * (f i ^ 2 + f j ^ 2) else 0 := by
      simp only [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
      split_ifs with hij
      · exact norm_turn_pfield_bond n Jz Jp ε f hij.ne
      · simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (strength_sum hz hp hs (fun i => f i ^ 2) (fun _ => sq_nonneg _)) (by positivity)

/-- The squared norm of a linear transverse field on the ground vector is bounded
by `4 S² J / Δ` times the sum of the squared coefficients. -/
theorem State.vn_pfield_sq_le (hg : State (pairH n Jz Jp) E Δ ψ) (hz : Symm Jz) (hp : Symm Jp)
    (hs : Strength n Jz Jp J) (ε : Fin L → Bool) (f : Fin L → ℝ) :
    vn (pfield n ε f *ᵥ ψ) ^ 2 ≤ (4 * ((n : ℝ) / 2) ^ 2 * J / Δ) * ∑ i, f i ^ 2 := by
  have he : ev ψ (pfield n ε f) = 0 := by
    rw [pfield, map_sum]
    refine sum_eq_zero fun i _ => ?_
    obtain ⟨hx, hy⟩ := hg.ev_transverse hp i
    rw [map_smul, pop]
    split <;> simp [hx, hy]
  have h := hg.dev_sq_le_turn (pfield_hermitian n ε f)
  rw [dev_of_ev_eq_zero he] at h
  rw [div_mul_eq_mul_div, le_div_iff₀' hg.pos]
  refine h.trans ?_
  calc
    _ ≤ 1 / 2 * (8 * ((n : ℝ) / 2) ^ 2 * (J * ∑ i, f i ^ 2)) :=
      mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans
        ((hg.ev_le _).trans (norm_turn_pfield_pairH hz hp hs ε f))) (by norm_num)
    _ = _ := by ring

/-- A nonempty system of positive spin has `Δ ≤ 8 S J`, by testing the field
bound in the two transverse directions at a single site. -/
theorem State.gap_le (hg : State (pairH n Jz Jp) E Δ ψ) (hz : Symm Jz) (hp : Symm Jp)
    (hs : Strength n Jz Jp J) (hn : 0 < n) (hL : 1 ≤ L) : Δ ≤ 8 * ((n : ℝ) / 2) * J := by
  let i : Fin L := ⟨0, hL⟩
  let f (j : Fin L) : ℝ := if j = i then 1 else 0
  have hf : ∑ j, f j ^ 2 = 1 := by simp [f, ite_pow]
  have hsite (b : Bool) : vn (pop n (fun _ => b) i *ᵥ ψ) ^ 2 ≤
      4 * ((n : ℝ) / 2) ^ 2 * J / Δ := by
    have hfield : pfield n (fun _ => b) f = pop n (fun _ => b) i := by
      rw [pfield, Finset.sum_eq_single i]
      · simp [f]
      · intro j _ hj
        simp [f, hj]
      · simp
    simpa only [hfield, hf, mul_one] using hg.vn_pfield_sq_le hz hp hs (fun _ => b) f
  have hl : (n : ℝ) / 2 ≤ vn (SX i *ᵥ ψ) ^ 2 + vn (SY i *ᵥ ψ) ^ 2 :=
    transverse_lower i ψ hg.sum_sq
  have h := hl.trans (add_le_add (hsite true) (hsite false))
  rw [← add_div, le_div_iff₀ hg.pos] at h
  exact le_of_mul_le_mul_left (a := (n : ℝ) / 2) (by linarith only [h]) (by positivity)

end LSM.Gen
