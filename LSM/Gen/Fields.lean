import LSM.Gen.Current

/-! # Mixed transverse fields and locality -/

open Matrix Complex Finset LSM.Spec.Gen
open scoped Matrix.Norms.L2Operator

namespace LSM.Gen

variable {n L : ℕ}

/-- Choose one transverse direction at each site. -/
noncomputable def pop (n : ℕ) (ε : Fin L → Bool) (k : Fin L) : Op n L :=
  if ε k then SX k else SY k

noncomputable def pfield (n : ℕ) (ε : Fin L → Bool) (f : Fin L → ℝ) : Op n L :=
  ∑ k, (f k : ℂ) • pop n ε k

theorem pop_hermitian (n : ℕ) (ε : Fin L → Bool) (k : Fin L) : (pop n ε k).IsHermitian := by
  unfold pop
  split
  · exact sx_herm n k
  · exact sy_herm n k

theorem pfield_hermitian (n : ℕ) (ε : Fin L → Bool) (f : Fin L → ℝ) :
    (pfield n ε f).IsHermitian := by
  change (pfield n ε f)ᴴ = pfield n ε f
  simp [pfield, conjTranspose_sum, conjTranspose_smul, (pop_hermitian n ε _).eq]

theorem pop_commute (n : ℕ) (ε : Fin L → Bool) (k l : Fin L) :
    Commute (pop n ε k) (pop n ε l) := by
  by_cases h : k = l
  · subst l; exact Commute.refl _
  · unfold pop SX SY
    split_ifs <;> exact site_comm h _ _

theorem norm_pop_le (n : ℕ) (ε : Fin L → Bool) (k : Fin L) : ‖pop n ε k‖ ≤ (n : ℝ)/2 := by
  unfold pop
  split
  · exact norm_SX_le n k
  · exact norm_SY_le n k

theorem bond_commute_pop (n : ℕ) (Jz Jp : Fin L → Fin L → ℝ) (ε : Fin L → Bool)
    {u v k : Fin L} (hu : k ≠ u) (hv : k ≠ v) : Commute (bond n Jz Jp u v) (pop n ε k) := by
  have hc (A : Mat (Fin (n+1))) : Commute (onSite u A * onSite v A) (pop n ε k) := by
    unfold pop SX SY
    split <;> exact (site_comm hu.symm _ _).mul_left (site_comm hv.symm _ _)
  exact ((hc (locZ n)).smul_left _).add_left
    (((hc (locX n)).add_left (hc (locY n))).smul_left _)

theorem norm_turn (A B : Op n L) : ‖turn A B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  rw [turn_apply, norm_smul, Complex.norm_I, one_mul]
  exact (norm_sub_le _ _).trans (by linarith [norm_mul_le A B, norm_mul_le B A])

theorem commute_turn {X A B : Op n L} (hA : Commute X A) (hB : Commute X B) :
    Commute X (turn A B) := by
  rw [turn_apply]
  exact ((hA.mul_right hB).sub_right (hB.mul_right hA)).smul_right I

end LSM.Gen
