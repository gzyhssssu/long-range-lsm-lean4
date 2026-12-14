import LSM.Open.Prelim

/-!
# Open problem, linear transverse fields

`‖(∑ c_k S^x_k)ψ‖² ≤ (Cζ/Δ) ∑ c_k²` (from `GroundData.quad_le`), the same for `S^y` (fixed
magnetization makes `(∑ c S^y)ψ = ∓ i (∑ c S^x)ψ` pointwise), and hence for mixed fields
`pfield ε f = ∑_k f_k P_k`, `P_k = S^x_k` if `ε k`, `S^y_k` otherwise.
-/

open Matrix Complex Finset
open LSM.Spec
open scoped Matrix.Norms.L2Operator

namespace LSM

namespace OpenAux

open FSumAux

variable {L : ℕ}

/-- `∑_k c_k S^y_k`. -/
noncomputable def ywave (c : Fin L → ℝ) : Op L := ∑ k, (c k : ℂ) • Sy k

/-- `P_k = S^x_k` on sites with `ε k = true`, `S^y_k` otherwise. -/
noncomputable def pop (ε : Fin L → Bool) (k : Fin L) : Op L := if ε k then Sx k else Sy k

/-- Mixed transverse field `∑_k f_k P_k`. -/
noncomputable def pfield (ε : Fin L → Bool) (f : Fin L → ℝ) : Op L := ∑ k, (f k : ℂ) • pop ε k

theorem pop_hermitian (ε : Fin L → Bool) (k : Fin L) : (pop ε k).IsHermitian := by
  unfold pop
  split
  · exact LRAux.spin_hermitian .x k
  · exact LRAux.spin_hermitian .y k

theorem pfield_hermitian (ε : Fin L → Bool) (f : Fin L → ℝ) : (pfield ε f).IsHermitian := by
  change (pfield ε f)ᴴ = pfield ε f
  simp [pfield, conjTranspose_sum, conjTranspose_smul, (pop_hermitian ε _).eq]

end OpenAux

open OpenAux FSumAux

variable {M : ℕ} {α C : ℝ} {Jz Jp : ℕ → ℝ} {E₀ Δ : ℝ} {ψ : Config (2 * M) → ℂ}

theorem GroundData.vn_wave_sq_le (hα : 1 < α) (hC : 0 < C) (hJ : InClass α C Jz Jp)
    (hg : GroundData (2 * M) Jz Jp E₀ Δ ψ) (c : Fin (2 * M) → ℝ) :
    vn (wave c *ᵥ ψ) ^ 2 ≤ C * zeta α / Δ * ∑ k, c k ^ 2 := by
  rw [vn_sq]
  have h := hg.quad_le hα hC hJ c
  rw [quad_eq, mul_div_assoc, mul_assoc] at h
  exact (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)).mp h

/-- Counting a flip records whether it raised or lowered the magnetization. -/
private lemma lin_count_flip {L : ℕ} (i : Fin L) (σ : Config L) :
    ndown (flipAt i σ) + 2 * (σ i).val = ndown σ + 1 := by
  have hs (τ : Config L) : ndown τ = ∑ k, (τ k).val := by
    rw [ndown, card_filter]
    exact sum_congr rfl fun k _ => (show ∀ a : Fin 2, (if a = 1 then 1 else 0) = a.val by decide) _
  rw [hs, hs, ← sum_erase_add univ (fun k => (flipAt i σ k).val) (mem_univ i),
    ← sum_erase_add univ (fun k => (σ k).val) (mem_univ i), flipAt_apply_self]
  have h : (∑ k ∈ univ.erase i, (flipAt i σ k).val) = ∑ k ∈ univ.erase i, (σ k).val :=
    sum_congr rfl fun k hk => by rw [flipAt_apply_of_ne (mem_erase.mp hk).1]
  rw [h]
  have := (show ∀ a : Fin 2, (a + 1).val + a.val = 1 by decide) (σ i)
  omega

theorem GroundData.vn_ywave_eq (hg : GroundData (2 * M) Jz Jp E₀ Δ ψ) (c : Fin (2 * M) → ℝ) :
    vn (ywave c *ᵥ ψ) = vn (wave c *ᵥ ψ) := by
  have he (σ : Config (2 * M)) : ‖(ywave c *ᵥ ψ) σ‖ = ‖(wave c *ᵥ ψ) σ‖ := by
    let t : ℂ := if ndown σ + 1 = M then -I else I
    have ht : ‖t‖ = 1 := by dsimp [t]; split <;> simp
    have hy : (ywave c *ᵥ ψ) σ = t * (wave c *ᵥ ψ) σ := by
      simp only [ywave, wave, Matrix.sum_mulVec, Finset.sum_apply, Matrix.smul_mulVec,
        Pi.smul_apply, smul_eq_mul, Sx_mulVec, Sy_mulVec, Finset.mul_sum]
      refine sum_congr rfl fun i _ => ?_
      by_cases hz : ψ (flipAt i σ) = 0
      · simp [hz]
      have hf := lin_count_flip i σ
      rw [hg.ndown_eq hz] at hf
      by_cases hi : σ i = 0
      · have hc : ndown σ + 1 = M := by simpa [hi] using hf.symm
        simp only [yv, hi, ite_true, t, hc]
        ring
      · have hi' : (σ i).val = 1 := (show ∀ a : Fin 2, a ≠ 0 → a.val = 1 by decide) _ hi
        have hc : ¬ ndown σ + 1 = M := by omega
        simp only [yv, hi, ite_false, t, hc]
        ring
    rw [hy, norm_mul, ht, one_mul]
  have hs : vn (ywave c *ᵥ ψ) ^ 2 = vn (wave c *ᵥ ψ) ^ 2 := by
    simp only [vn_sq, ip_self_re, he]
  exact (sq_eq_sq₀ (vn_nonneg _) (vn_nonneg _)).mp hs

theorem GroundData.vn_pfield_sq_le (hα : 1 < α) (hC : 0 < C) (hJ : InClass α C Jz Jp)
    (hg : GroundData (2 * M) Jz Jp E₀ Δ ψ) (ε : Fin (2 * M) → Bool) (f : Fin (2 * M) → ℝ) :
    vn (pfield ε f *ᵥ ψ) ^ 2 ≤ 2 * (C * zeta α / Δ) * ∑ k, f k ^ 2 := by
  let x := fun k => if ε k then f k else 0
  let y := fun k => if ε k then 0 else f k
  have hp : pfield ε f = wave x + ywave y := by
    unfold pfield wave ywave
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    cases h : ε k <;> simp [pop, x, y, h]
  have hf : (∑ k, x k ^ 2) + ∑ k, y k ^ 2 = ∑ k, f k ^ 2 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    cases h : ε k <;> simp [x, y, h]
  rw [hp, Matrix.add_mulVec]
  calc
    _ ≤ (vn (wave x *ᵥ ψ) + vn (ywave y *ᵥ ψ)) ^ 2 :=
      pow_le_pow_left₀ (vn_nonneg _) (vn_add_le _ _) _
    _ ≤ 2 * (vn (wave x *ᵥ ψ) ^ 2 + vn (ywave y *ᵥ ψ) ^ 2) := by
      nlinarith [sq_nonneg (vn (wave x *ᵥ ψ) - vn (ywave y *ᵥ ψ))]
    _ ≤ 2 * ((C * zeta α / Δ) * (∑ k, x k ^ 2) + (C * zeta α / Δ) * (∑ k, y k ^ 2)) := by
      rw [hg.vn_ywave_eq]
      exact mul_le_mul_of_nonneg_left (add_le_add (hg.vn_wave_sq_le hα hC hJ x)
        (hg.vn_wave_sq_le hα hC hJ y)) (by norm_num)
    _ = _ := by rw [← mul_add, hf, ← mul_assoc]

end LSM
