import LSM.Open.Cut
import LSM.Open.Linear

/-!
# Open problem, algebra for the bond estimate

The operators `P_k = pop ε k` commute pairwise and have norm `≤ 1/2`; a cut current is a quadratic form in
them (`curr_cut_eq_pop`). `bondOp` is one bond of `H`; it commutes with `P_k` off the bond.
`turn2_expand`: for `T = A + ∑_a L_a F_a` with `A`, `F_a` commuting with `h`, the `L_b`, and each other,
`[T,[h,T]] = ∑_{a,b} [L_a,[h,L_b]] F_a F_b` (in `turn` notation).
-/

open Matrix Complex Finset
open LSM.Spec
open scoped Matrix.Norms.L2Operator

namespace LSM

namespace OpenAux

open FSumAux

variable {L : ℕ}

private lemma balg_pop (ε : Fin L → Bool) (k : Fin L) :
    pop ε k = LRAux.spin (if ε k then .x else .y) k := by
  cases h : ε k <;> simp [pop, h, LRAux.spin]

theorem pop_commute (ε : Fin L → Bool) (k l : Fin L) : Commute (pop ε k) (pop ε l) := by
  by_cases h : k = l
  · subst l; exact Commute.refl _
  · simpa only [balg_pop] using LRAux.spin_commute
      (if ε k then .x else .y) (if ε l then .x else .y) h

theorem norm_pop_le (ε : Fin L → Bool) (k : Fin L) : ‖pop ε k‖ ≤ 1 / 2 := by
  rw [balg_pop]; exact LRAux.norm_spin_le _ _

theorem curr_cut_eq_pop (κ : Fin L → Fin L → ℝ) (ε : Fin L → Bool) :
    curr (cut κ ε) = ∑ i, ∑ j, (cut κ ε i j : ℂ) • (pop ε i * pop ε j) := by
  unfold curr
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  cases hi : ε i <;> cases hj : ε j <;> simp [cut, pop, hi, hj]

/-- One bond of the exchange Hamiltonian. -/
noncomputable def bondOp (Jz Jp : ℕ → ℝ) (u v : Fin L) : Op L :=
  (Jz (ringDist u v) : ℂ) • (Sz u * Sz v) + (Jp (ringDist u v) : ℂ) • (Sx u * Sx v + Sy u * Sy v)

theorem exchangeH_eq_sum_bondOp (Jz Jp : ℕ → ℝ) :
    exchangeH L Jz Jp = ∑ u, ∑ v, if u < v then bondOp Jz Jp u v else 0 := by
  rfl

theorem norm_bondOp_le (Jz Jp : ℕ → ℝ) (u v : Fin L) :
    ‖bondOp Jz Jp u v‖ ≤ (|Jz (ringDist u v)| + |Jp (ringDist u v)|) / 2 := by
  let d := ringDist u v
  have h (a : LRAux.Axis) : ‖LRAux.spin a u * LRAux.spin a v‖ ≤ 1 / 4 :=
    (norm_mul_le _ _).trans ((mul_le_mul (LRAux.norm_spin_le a u) (LRAux.norm_spin_le a v)
      (norm_nonneg _) (by norm_num)).trans_eq (by norm_num))
  have hxy : ‖Sx u * Sx v + Sy u * Sy v‖ ≤ 1 / 2 := by
    have hx : ‖Sx u * Sx v‖ ≤ 1 / 4 := h .x
    have hy : ‖Sy u * Sy v‖ ≤ 1 / 4 := h .y
    linarith [norm_add_le (Sx u * Sx v) (Sy u * Sy v)]
  have hz : ‖Sz u * Sz v‖ ≤ 1 / 4 := h .z
  unfold bondOp
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  change |Jz d| * _ + |Jp d| * _ ≤ (|Jz d| + |Jp d|) / 2
  linarith [mul_le_mul_of_nonneg_left hz (abs_nonneg (Jz d)),
    mul_le_mul_of_nonneg_left hxy (abs_nonneg (Jp d)), abs_nonneg (Jz d)]

theorem bondOp_commute_pop (Jz Jp : ℕ → ℝ) (ε : Fin L → Bool) {u v k : Fin L} (hu : k ≠ u)
    (hv : k ≠ v) : Commute (bondOp Jz Jp u v) (pop ε k) := by
  have hc (a : LRAux.Axis) : Commute (LRAux.spin a u * LRAux.spin a v) (pop ε k) := by
    rw [balg_pop]
    exact (LRAux.spin_commute a _ hu.symm).mul_left (LRAux.spin_commute a _ hv.symm)
  exact ((hc .z).smul_left _).add_left (((hc .x).add_left (hc .y)).smul_left _)

/-- Double rotation by `T = A + ∑_a L_a F_a` when `A` and the `F_a` commute with everything local. -/
theorem turn2_expand (h A : Op L) (Lf F : Fin 3 → Op L) (hAh : Commute A h)
    (hAL : ∀ a, Commute A (Lf a)) (hAF : ∀ a, Commute A (F a)) (hFh : ∀ a, Commute (F a) h)
    (hFL : ∀ a b, Commute (F a) (Lf b)) (hFF : ∀ a b, Commute (F a) (F b)) :
    turn (A + ∑ a, Lf a * F a) (turn (A + ∑ a, Lf a * F a) h) =
      ∑ a, ∑ b, turn (Lf a) (turn (Lf b) h) * F a * F b := by
  let T := A + ∑ a, Lf a * F a
  change turn T (turn T h) = _
  have hzero {X Y : Op L} (hc : Commute X Y) : turn X Y = 0 := by
    simp [turn_apply, hc.eq]
  have firstTurn (Y : Op L) (hAY : Commute A Y) (hFY : ∀ a, Commute (F a) Y) :
      turn T Y = ∑ a, turn (Lf a) Y * F a := by
    simp only [T, map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply, hzero hAY, zero_add]
    refine sum_congr rfl fun a _ => ?_
    simp only [turn_apply, smul_mul_assoc, sub_mul, mul_assoc, (hFY a).eq]
  have hCT {C M : Op L} (hCM : Commute C M) (hCh : Commute C h) : Commute C (turn M h) := by
    rw [turn_apply]
    exact ((hCM.mul_right hCh).sub_right (hCh.mul_right hCM)).smul_right _
  have hFb (b : Fin 3) : turn T (F b) = 0 := by
    rw [firstTurn (F b) (hAF b) (fun a => hFF a b)]
    have hz (a : Fin 3) := hzero ((hFL b a).symm)
    simp [hz]
  rw [firstTurn h hAh hFh, map_sum, Finset.sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [turn_mul, hFb, mul_zero, add_zero,
    firstTurn _ (hCT (hAL b) hAh) (fun a => hCT (hFL a b) (hFh a)), Finset.sum_mul]

end OpenAux

end LSM
