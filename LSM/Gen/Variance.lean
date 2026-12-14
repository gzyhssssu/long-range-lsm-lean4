import LSM.Gen.Bond
import LSM.Gen.Linear

/-!
# Current fluctuations add in quadrature

Combine the one-bond estimates using the incident strength budget. Each row `r u`
contains the squared coefficients for **both** orientations incident on `u`. A cut
selects at most one orientation, so the coefficient of the bond itself satisfies
`k² ≤ (r u + r v) / 2`; this gives the same constant as summing `k²` separately.
-/

open Matrix Complex Finset LSM.Spec.Gen
open scoped Matrix.Norms.L2Operator

namespace LSM.Gen

variable {n L : ℕ} {Jz Jp : Fin L → Fin L → ℝ} {E Δ J : ℝ} {ψ : Conf n L → ℂ}

private theorem cut_pair (κ : Fin L → Fin L → ℝ) (ε : Fin L → Bool) (u v : Fin L) :
    (cut κ ε u v + cut κ ε v u)^2 = cut κ ε u v ^ 2 + cut κ ε v u ^ 2 := by
  cases hu : ε u <;> cases hv : ε v <;> simp [cut, hu, hv]

private noncomputable def row (κ : Fin L → Fin L → ℝ) (ε : Fin L → Bool) (u : Fin L) : ℝ :=
  ∑ j, (cut κ ε u j ^ 2 + cut κ ε j u ^ 2)

private theorem row_nonneg (κ : Fin L → Fin L → ℝ) (ε : Fin L → Bool) (u : Fin L) :
    0 ≤ row κ ε u := sum_nonneg fun _ _ => by positivity

private theorem row_sum (κ : Fin L → Fin L → ℝ) (ε : Fin L → Bool) :
    ∑ u, row κ ε u = 2 * ∑ i, ∑ j, cut κ ε i j ^ 2 := by
  simp only [row, sum_add_distrib]
  rw [sum_comm (f := fun i j => cut κ ε j i ^ 2), two_mul]

private theorem fld_sq_le (κ : Fin L → Fin L → ℝ) (ε : Fin L → Bool) (u v : Fin L) :
    ∑ j, fld κ ε u v j ^ 2 ≤ row κ ε u := by
  unfold row
  refine sum_le_sum fun j _ => ?_
  unfold fld
  split
  · rw [zero_pow (by decide : 2 ≠ 0)]
    positivity
  · exact (cut_pair κ ε u j).le

private theorem pair_sq_le (κ : Fin L → Fin L → ℝ) (ε : Fin L → Bool) (u v : Fin L) :
    (cut κ ε u v + cut κ ε v u)^2 ≤ (row κ ε u + row κ ε v) / 2 := by
  have h (i j : Fin L) : cut κ ε i j ^ 2 + cut κ ε j i ^ 2 ≤ row κ ε i :=
    single_le_sum (f := fun k => cut κ ε i k ^ 2 + cut κ ε k i ^ 2)
      (fun _ _ => by positivity) (mem_univ j)
  rw [cut_pair]
  linarith only [h u v, h v u]

/-- Double commutator estimate for the current restricted to a cut. -/
private theorem State.turn_curr_cut_le (hg : State (pairH n Jz Jp) E Δ ψ)
    (hz : Symm Jz) (hp : Symm Jp) (hs : Strength n Jz Jp J) (hJ : 0 ≤ J)
    (κ : Fin L → Fin L → ℝ) (ε : Fin L → Bool) :
    (ev ψ (turn (curr n (cut κ ε)) (turn (curr n (cut κ ε)) (pairH n Jz Jp)))).re ≤
      12 * ((n : ℝ)/2)^4 * J * (8*J/Δ + 1) * ∑ i, ∑ j, cut κ ε i j ^ 2 := by
  let S := (n : ℝ)/2
  let d := 4 * S^2 * J / Δ
  have hΔ := hg.pos
  have hd : 0 ≤ d := by unfold d; positivity
  have hf (u v : Fin L) : vn (pfield n ε (fld κ ε u v) *ᵥ ψ)^2 ≤ d * row κ ε u :=
    (hg.vn_pfield_sq_le hz hp hs ε _).trans (mul_le_mul_of_nonneg_left (fld_sq_le κ ε u v) hd)
  let B := S^2*d + S^4/2
  have hB : 0 ≤ B := by unfold B; positivity
  have hb (u v : Fin L) :
      S^2 * vn (pfield n ε (fld κ ε u v) *ᵥ ψ)^2 + S^2 * vn (pfield n ε (fld κ ε v u) *ᵥ ψ)^2 +
        S^4 * (cut κ ε u v + cut κ ε v u)^2 ≤ B * (row κ ε u + row κ ε v) := by
    refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hf u v) (sq_nonneg S))
      (mul_le_mul_of_nonneg_left (hf v u) (sq_nonneg S)))
      (mul_le_mul_of_nonneg_left (pair_sq_le κ ε u v) (by positivity))).trans_eq ?_
    unfold B; ring
  simp only [pairH, map_sum, Complex.re_sum]
  calc
    _ ≤ 12 * B * ∑ u, ∑ v, if u < v then
        ‖bond n Jz Jp u v‖ * (row κ ε u + row κ ε v) else 0 := by
      simp only [Finset.mul_sum]
      refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
      split_ifs with huv
      · refine (Complex.re_le_norm _).trans ((bond_le hg.norm κ ε huv.ne _
          (fun k hu hv => bond_commute_pop n Jz Jp ε hu hv)).trans ?_)
        exact (mul_le_mul_of_nonneg_left (hb u v) (by positivity)).trans_eq (by ring)
      · simp
    _ ≤ 12 * B * (J * ∑ u, row κ ε u) :=
      mul_le_mul_of_nonneg_left (strength_sum hz hp hs _ (row_nonneg κ ε)) (by positivity)
    _ = _ := by rw [row_sum]; unfold B d S; ring

/-- Absorb the linear-in-`J` part of the fluctuation bound. For zero spin the
coefficient vanishes identically, even though the auxiliary gap bound need not hold. -/
private theorem State.coeff_le (hg : State (pairH n Jz Jp) E Δ ψ)
    (hz : Symm Jz) (hp : Symm Jp) (hs : Strength n Jz Jp J) (hJ : 0 ≤ J) (hL : 1 ≤ L) :
    Δ * (1/2 * (12 * ((n : ℝ)/2)^4 * J * (8*J/Δ + 1))) ≤ Kspin n * J^2 / 4 := by
  rcases n.eq_zero_or_pos with hn | hn
  · simp [hn, Kspin]
  have hΔ := hg.pos
  let S := (n : ℝ)/2
  calc
    _ = 48 * S^4 * J^2 + 6 * S^4 * J * Δ := by unfold S; field_simp; ring
    _ ≤ 48 * S^4 * J^2 + 6 * S^4 * J * (8 * S * J) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hg.gap_le hz hp hs hn hL) (by positivity))
    _ = _ := by unfold S Kspin; ring

/-- Current fluctuation bound, with the full constant `Kspin n`. -/
theorem State.var_curr_le (hg : State (pairH n Jz Jp) E Δ ψ)
    (hz : Symm Jz) (hp : Symm Jp) (hs : Strength n Jz Jp J)
    (κ : Fin L → Fin L → ℝ) (hκ : ∀ i, κ i i = 0) :
    Δ ^ 2 * vn (dev ψ (curr n κ)) ^ 2 ≤ Kspin n * J ^ 2 * ∑ i, ∑ j, κ i j ^ 2 := by
  by_cases hL : 1 ≤ L
  case neg =>
    have : IsEmpty (Fin L) := by rw [show L = 0 by omega]; infer_instance
    simp [curr, dev, vn]
  have hJ : 0 ≤ J := (sum_nonneg fun _ _ => norm_nonneg _).trans (hs ⟨0,hL⟩)
  apply average_current ψ κ hκ Δ (Kspin n * J^2)
  intro ε
  have h := hg.dev_sq_le_turn (curr_hermitian n _ (cut_self κ ε))
  have h' := hg.turn_curr_cut_le hz hp hs hJ κ ε
  have h'' := mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_left h' (by norm_num))) hg.pos.le
  rw [← mul_assoc, ← sq, ← mul_assoc (1/2 : ℝ), ← mul_assoc Δ] at h''
  exact h''.trans (mul_le_mul_of_nonneg_right (hg.coeff_le hz hp hs hJ hL)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))

end LSM.Gen
