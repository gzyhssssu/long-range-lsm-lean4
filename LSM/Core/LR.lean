import LSM.Core.Spin
import LSM.Core.Analysis
import LSM.Core.LRAuxSpin
import LSM.Core.LRAuxRecursion

/-!
# Lieb–Robinson row bound for the long-range exchange ring

With `τ_t(A) = e^{itH} A e^{-itH}` (`ManyBody.heisenbergEvolution`) and the operator (L2) norm,
`∑_j ‖[τ_t(S^x_i), S^x_j]‖ ≤ (e^{v|t|} - 1)/2` with `v = 4 C ζ(α)` (paper, Proof of (ii), eq. `s3-row`).
-/

open Matrix Complex Finset
open LSM.Spec
open scoped Matrix.Norms.L2Operator

namespace LSM

/-- `|⟨ψ, A ψ⟩| ≤ ‖A‖` for a unit amplitude (L2 operator norm). -/
theorem norm_ip_mulVec_le {L : ℕ} (A : Matrix (Config L) (Config L) ℂ) {ψ : Config L → ℂ}
    (hψ : ip ψ ψ = 1) : ‖ip ψ (A *ᵥ ψ)‖ ≤ ‖A‖ := by
  let x : EuclideanSpace ℂ (Config L) := WithLp.toLp 2 ψ
  have hip (u v : EuclideanSpace ℂ (Config L)) :
      ip u.ofLp v.ofLp = inner ℂ u v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
  have hself : inner ℂ x x = 1 := (hip x x).symm.trans hψ
  have hx : ‖x‖ = 1 := by
    have h := norm_sq_eq_re_inner (𝕜 := ℂ) x
    rw [hself] at h
    norm_num at h
    rcases h with h | h <;> linarith [norm_nonneg x]
  have h := norm_inner_le_norm (𝕜 := ℂ) x (Matrix.toEuclideanCLM (n := Config L) (𝕜 := ℂ) A x)
  rw [← hip, Matrix.ofLp_toEuclideanCLM, hx, one_mul] at h
  have hb := (Matrix.toEuclideanCLM (n := Config L) (𝕜 := ℂ) A).le_opNorm x
  rw [hx, mul_one, Matrix.l2_opNorm_toEuclideanCLM] at hb
  exact h.trans hb

/-- **Lieb–Robinson row bound.** -/
theorem lr_row_bound {L : ℕ} {α C : ℝ} {Jz Jp : ℕ → ℝ} (hα : 1 < α) (hC : 0 < C)
    (hJ : InClass α C Jz Jp) (i : Fin L) (t : ℝ) :
    ∑ j, ‖ManyBody.heisenbergEvolution (exchangeH L Jz Jp) t (Sx i) * Sx j -
        Sx j * ManyBody.heisenbergEvolution (exchangeH L Jz Jp) t (Sx i)‖ ≤
      (Real.exp (4 * (C * zeta α) * |t|) - 1) / 2 := by
  have hcomm (j : Fin L) : Commute (LRAux.spin .x i) (LRAux.spin .x j) := by
    by_cases h : i = j
    · subst j; exact Commute.refl _
    · exact LRAux.spin_commute .x .x h
  have bound := LRAux.interaction_probe_row_bound (LRAux.interaction L Jz Jp)
    (LRAux.interaction_hermitian Jz Jp) (fun _ => Finset.card_le_two)
    (C * zeta α) (mul_pos hC (zeta_pos hα)) (LRAux.interaction_budget hα hC hJ)
    (LRAux.spin .x) (LRAux.spin_supported .x) (LRAux.norm_spin_le .x) i (LRAux.spin .x i)
    (LRAux.spin_supported .x i) (LRAux.norm_spin_le .x i) hcomm t
  simpa only [LRAux.interaction_hamiltonian, LRAux.spin] using bound

end LSM
