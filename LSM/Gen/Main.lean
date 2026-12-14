import LSM.Gen.Variance
import LSM.Gen.Twist
import LSM.Gen.Symmetry

/-! # General spin, arbitrary symmetric couplings and arbitrary twist angles -/

open Matrix Complex Finset LSM.Spec.Gen

namespace LSM.Gen

variable {n L : ℕ} {Jz Jp : Fin L → Fin L → ℝ} {E Δ J : ℝ} {ψ : Conf n L → ℂ}

/-- One spin-density channel: the gap bounds its first moment by the second, which is
the variance of the current since a commutator with `H` has zero expectation. -/
theorem State.channel_le (hg : State (pairH n Jz Jp) E Δ ψ)
    (hz : Symm Jz) (hp : Symm Jp) (hs : Strength n Jz Jp J) (q : Fin L → ℝ) :
    Δ ^ 3 * (1/2 * (ev ψ (turn (Zmode n q) (turn (Zmode n q) (pairH n Jz Jp)))).re) ≤
      Kspin n * J ^ 2 * ∑ i, ∑ j, kap Jp q i j ^ 2 := by
  have ht := turn_pairH n Jz hp q
  have he := hg.ev_turn_H (Zmode n q)
  rw [ht] at he
  have hv := hg.var_curr_le hz hp hs (kap Jp q) (kap_self Jp q)
  rw [dev_of_ev_eq_zero he, ← ht] at hv
  rw [pow_succ, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hg.turn_le_sq (Zmode_herm n q)) (sq_nonneg Δ)).trans hv

theorem State.energy_upper (hg : State (pairH n Jz Jp) E Δ ψ)
    (hz : Symm Jz) (hp : Symm Jp) (hs : Strength n Jz Jp J) (θ : Fin L → ℝ) :
    twistEnergy (pairH n Jz Jp) (twist n θ) E ψ ≤ Kspin n * J ^ 2 / Δ ^ 3 * Wsum Jp θ := by
  rw [div_mul_eq_mul_div, le_div_iff₀' (pow_pos hg.pos 3), hg.energy_split, mul_add,
    ← kap_sum, mul_add]
  exact add_le_add (hg.channel_le hz hp hs (cosq θ)) (hg.channel_le hz hp hs (sinq θ))

end LSM.Gen

/-- Theorem 1: reality and the two-sided bound on the mean twist energy. -/
theorem LSM.gen_main : LSM.Spec.Gen.Main := by
  intro n L Jz Jp J θ E Δ ψ hz hp hs hu hv
  have hg := LSM.Gen.mkState (LSM.Gen.pairH_herm n Jz Jp) hu hv
  exact ⟨hg.twist_real θ, hg.twist_lower θ, hg.energy_upper hz hp hs θ⟩
