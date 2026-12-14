import LSM.Gen.Current

/-!
# The two twist channels

The identity splitting the energy into first moments is proved before taking the expectation:
for each magnetization shift the difference of squared gradients reduces to a scalar trig
identity. The lower bound uses only unitarity and the ground-space gap.
-/

open Matrix Complex Finset LSM.Spec.Gen

namespace LSM.Gen

variable {n L : ℕ}

private noncomputable def cis (x : ℝ) : ℂ := Complex.exp (I * x)

private theorem star_cis (x : ℝ) : star (cis x) = cis (-x) := by
  simp [cis, ← Complex.exp_conj]

private theorem cis_add (x y : ℝ) : cis (x+y) = cis x * cis y := by
  simp only [cis, ofReal_add, mul_add, Complex.exp_add]

private theorem cis_cos (x : ℝ) : cis (-x) + cis x = 2 * Real.cos x := by
  simp only [cis, mul_comm I, Complex.exp_mul_I, ofReal_neg, Complex.cos_neg,
    Complex.sin_neg, ofReal_cos]
  ring

private theorem twist_diag (n : ℕ) (θ : Fin L → ℝ) :
    twist n θ = diagonal fun σ : Conf n L => cis (angle θ σ) := rfl

private theorem twist_unitary (n : ℕ) (θ : Fin L → ℝ) :
    (twist n θ)ᴴ * twist n θ = 1 ∧ twist n θ * (twist n θ)ᴴ = 1 := by
  rw [twist_diag, diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
  simp [star_cis, ← cis_add, show cis 0 = 1 by simp [cis]]

private theorem sand_phase (a b : ℝ) (z : ℂ) :
    star (cis a) * z * cis b + cis a * z * star (cis b) = 2 * Real.cos (a - b) * z := by
  rw [star_cis, star_cis, ← cis_cos, neg_sub, sub_eq_neg_add, sub_eq_add_neg, cis_add, cis_add]
  ring

private theorem Shift.sand {A : Op n L} {x : (Fin L → ℝ) → ℝ} (ha : Shift A x)
    (θ : Fin L → ℝ) :
    (twist n θ)ᴴ * A * twist n θ + twist n θ * A * (twist n θ)ᴴ =
      (2 * (Real.cos (x θ) : ℂ)) • A := by
  rw [twist_diag, diagonal_conjTranspose]
  ext1 σ τ
  simp only [Matrix.add_apply, mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul,
    Pi.star_apply]
  by_cases h : A σ τ = 0
  · simp [h]
  rw [← ha θ σ τ h]
  exact sand_phase _ _ _

theorem trig_diff (x y : ℝ) :
    (Real.cos x - Real.cos y)^2 + (Real.sin x - Real.sin y)^2 = 2 * (1 - Real.cos (x-y)) := by
  rw [Real.cos_sub]
  linarith only [Real.sin_sq_add_cos_sq x, Real.sin_sq_add_cos_sq y]

noncomputable def cosq (θ : Fin L → ℝ) : Fin L → ℝ := fun i => Real.cos (θ i)
noncomputable def sinq (θ : Fin L → ℝ) : Fin L → ℝ := fun i => Real.sin (θ i)

/-- The defect of the two-channel identity, linear in the Hamiltonian. -/
private noncomputable def defect (n : ℕ) (θ : Fin L → ℝ) : Op n L →ₗ[ℂ] Op n L :=
  let U := twist n θ
  let c := turn (Zmode n (cosq θ))
  let s := turn (Zmode n (sinq θ))
  LinearMap.mulLeftRight ℂ (Uᴴ,U) + LinearMap.mulLeftRight ℂ (U,Uᴴ) -
    (LinearMap.id + LinearMap.id) - (c.comp c + s.comp s)

private theorem defect_apply (θ : Fin L → ℝ) (A : Op n L) :
    defect n θ A =
      (twist n θ)ᴴ * A * twist n θ + twist n θ * A * (twist n θ)ᴴ - (A + A) -
      (turn (Zmode n (cosq θ)) (turn (Zmode n (cosq θ)) A) +
       turn (Zmode n (sinq θ)) (turn (Zmode n (sinq θ)) A)) := rfl

private theorem Shift.defect_eq {A : Op n L} {x : (Fin L → ℝ) → ℝ} (ha : Shift A x)
    (θ : Fin L → ℝ) (hx : x (cosq θ) ^ 2 + x (sinq θ) ^ 2 = 2 * (1 - Real.cos (x θ))) :
    defect n θ A = 0 := by
  have e : (x (cosq θ) : ℂ)^2 + (x (sinq θ) : ℂ)^2 = 2 * (1 - (Real.cos (x θ) : ℂ)) := by
    exact_mod_cast hx
  rw [defect_apply, ha.sand, ha.rotate2, ha.rotate2, ← add_smul, ← neg_add, e]
  module

private theorem defect_bond (n : ℕ) (θ : Fin L → ℝ) (Jz Jp : Fin L → Fin L → ℝ) (i j : Fin L) :
    defect n θ (bond n Jz Jp i j) = 0 := by
  have hz := ((shift_z n i).mul (shift_z n j)).defect_eq θ (by simp)
  have h1 := ((shift_up n i).mul (shift_up n j).adj).defect_eq θ (by
    simpa only [cosq, sinq, sub_eq_add_neg] using trig_diff (θ i) (θ j))
  have h2 := ((shift_up n i).adj.mul (shift_up n j)).defect_eq θ (by
    simpa only [cosq, sinq, sub_eq_neg_add] using trig_diff (θ j) (θ i))
  simp [bond, xy_up, map_add, map_smul, hz, h1, h2]

/-- The symmetrized twist energy is the sum of the first energy moments. -/
theorem State.energy_split {E Δ : ℝ} {ψ : Conf n L → ℂ} {Jz Jp : Fin L → Fin L → ℝ}
    (hg : State (pairH n Jz Jp) E Δ ψ) (θ : Fin L → ℝ) :
    twistEnergy (pairH n Jz Jp) (twist n θ) E ψ =
      1/2 * (ev ψ (turn (Zmode n (cosq θ)) (turn (Zmode n (cosq θ)) (pairH n Jz Jp)))).re +
      1/2 * (ev ψ (turn (Zmode n (sinq θ)) (turn (Zmode n (sinq θ)) (pairH n Jz Jp)))).re := by
  have hd : defect n θ (pairH n Jz Jp) = 0 := by
    simp only [pairH, map_sum]
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    split
    · exact defect_bond _ _ _ _ _ _
    · exact map_zero _
  have hE : ev ψ (pairH n Jz Jp) = (E : ℂ) := by
    change star ψ ⬝ᵥ (pairH n Jz Jp *ᵥ ψ) = _
    rw [hg.eig, dotProduct_smul]
    change (E : ℂ) * ip ψ ψ = _
    rw [hg.norm, mul_one]
  rw [defect_apply, sub_eq_zero, sub_eq_iff_eq_add] at hd
  unfold twistEnergy
  rw [← ev_eq_expect, hd]
  simp only [map_add, Complex.add_re, hE, ofReal_re]
  ring

theorem kap_sum (Jp : Fin L → Fin L → ℝ) (θ : Fin L → ℝ) :
    (∑ i, ∑ j, kap Jp (cosq θ) i j ^ 2) + (∑ i, ∑ j, kap Jp (sinq θ) i j ^ 2) = Wsum Jp θ := by
  unfold Wsum
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [kap, mul_pow, ← mul_add, cosq, sinq, trig_diff]

section Gap

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ψ : ι → ℂ} {H : Mat ι} {E Δ : ℝ}

omit [DecidableEq ι] in
private theorem adj_ip (A : Mat ι) (φ χ : ι → ℂ) :
    ip φ (Aᴴ *ᵥ χ) = ip (A *ᵥ φ) χ := by
  change star φ ⬝ᵥ (Aᴴ *ᵥ χ) = star (A *ᵥ φ) ⬝ᵥ χ
  rw [star_mulVec, dotProduct_mulVec]

private theorem State.twist_one (hg : State H E Δ ψ) (U : Mat ι) (hu : Uᴴ * U = 1) :
    Δ * (1 - ‖ev ψ U‖ ^ 2) ≤ (ev ψ (Uᴴ * H * U)).re - E := by
  have hnorm : ip (U *ᵥ ψ) (U *ᵥ ψ) = 1 := by
    rw [← adj_ip, mulVec_mulVec, hu, one_mulVec, hg.norm]
  have e : ev ψ (Uᴴ * H * U) = ip (U *ᵥ ψ) (H *ᵥ (U *ᵥ ψ)) := by
    change ip ψ ((Uᴴ * H * U) *ᵥ ψ) = _
    rw [mul_assoc, ← mulVec_mulVec, adj_ip, ← mulVec_mulVec]
  have h := hg.gap (U *ᵥ ψ)
  rw [hnorm, one_re, mul_one, normSq_eq_norm_sq, ← e] at h
  exact h

theorem State.energy_lower (hg : State H E Δ ψ) (U : Mat ι)
    (hu : Uᴴ * U = 1 ∧ U * Uᴴ = 1) :
    Δ * (1 - ‖expect ψ U‖ ^ 2) ≤ twistEnergy H U E ψ := by
  have a := hg.twist_one U hu.1
  have b := hg.twist_one Uᴴ (by rw [conjTranspose_conjTranspose]; exact hu.2)
  have e : ev ψ Uᴴ = star (ev ψ U) := by
    change ip ψ (Uᴴ *ᵥ ψ) = star (ip ψ (U *ᵥ ψ))
    rw [adj_ip]; exact star_dotProduct _ _
  rw [e, norm_star, conjTranspose_conjTranspose] at b
  unfold twistEnergy
  rw [← ev_eq_expect, ← ev_eq_expect, map_add, add_re]
  linarith

end Gap

theorem State.twist_lower {E Δ : ℝ} {ψ : Conf n L → ℂ} {H : Op n L}
    (hg : State H E Δ ψ) (θ : Fin L → ℝ) :
    Δ * (1 - ‖expect ψ (twist n θ)‖ ^ 2) ≤ twistEnergy H (twist n θ) E ψ :=
  hg.energy_lower _ (twist_unitary n θ)

end LSM.Gen
