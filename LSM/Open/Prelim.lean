import LSM.T31.Common
import LSM.Core.LR

/-!
# Open problem, preliminaries

Vector norm `vn`, deviation from the ground line `dev`, and two consequences of the gap:

* `GroundData.dev_sq_le_turn`: `Δ ‖(1-P)Aψ‖² ≤ ½ ⟨[A,[H,A]]⟩` for Hermitian `A`;
* `GroundData.turn_le_sq`: `Δ · ½⟨[A,[H,A]]⟩ ≤ ‖[H,A]ψ‖²` for Hermitian `A`
  (the first energy moment of `Aψ` is at most its second moment divided by `Δ`).
-/

open Matrix Complex Finset
open LSM.Spec
open scoped Matrix.Norms.L2Operator

namespace LSM

namespace OpenAux

open FSumAux

variable {L : ℕ}

/-- Euclidean norm of an amplitude. -/
noncomputable def vn (φ : Config L → ℂ) : ℝ := ‖(WithLp.toLp 2 φ : EuclideanSpace ℂ (Config L))‖

theorem vn_nonneg (φ : Config L → ℂ) : 0 ≤ vn φ := norm_nonneg _

private theorem ip_eq_inner (φ χ : Config L → ℂ) :
    ip φ χ = inner ℂ (WithLp.toLp 2 φ) (WithLp.toLp 2 χ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

private theorem ip_sub_l (u v w : Config L → ℂ) : ip (u - v) w = ip u w - ip v w := by
  change star (u - v) ⬝ᵥ w = _
  rw [star_sub, sub_dotProduct]; rfl

private theorem ip_sub_r (u v w : Config L → ℂ) : ip u (v - w) = ip u v - ip u w := by
  exact dotProduct_sub _ _ _

private theorem ip_smul_l (z : ℂ) (v w : Config L → ℂ) : ip (z • v) w = star z * ip v w := by
  change star (z • v) ⬝ᵥ w = _
  rw [star_smul, smul_dotProduct]; rfl

private theorem ip_smul_r (z : ℂ) (v w : Config L → ℂ) : ip v (z • w) = z * ip v w := by
  exact dotProduct_smul _ _ _

theorem vn_sq (φ : Config L → ℂ) : vn φ ^ 2 = (ip φ φ).re := by
  rw [ip_eq_inner]; exact norm_sq_eq_re_inner (𝕜 := ℂ) _

theorem vn_add_le (φ χ : Config L → ℂ) : vn (φ + χ) ≤ vn φ + vn χ := by
  exact norm_add_le (WithLp.toLp 2 φ) (WithLp.toLp 2 χ)

theorem vn_smul (z : ℂ) (φ : Config L → ℂ) : vn (z • φ) = ‖z‖ * vn φ := by
  exact norm_smul z (WithLp.toLp 2 φ)

theorem vn_sum_le {ι : Type*} (s : Finset ι) (φ : ι → Config L → ℂ) :
    vn (∑ i ∈ s, φ i) ≤ ∑ i ∈ s, vn (φ i) := by
  unfold vn
  rw [WithLp.toLp_sum]; exact norm_sum_le _ _

theorem norm_ip_le (φ χ : Config L → ℂ) : ‖ip φ χ‖ ≤ vn φ * vn χ := by
  rw [ip_eq_inner]; exact norm_inner_le_norm _ _

theorem vn_mulVec_le (A : Op L) (φ : Config L → ℂ) : vn (A *ᵥ φ) ≤ ‖A‖ * vn φ := by
  exact A.l2_opNorm_mulVec (WithLp.toLp 2 φ)

theorem norm_ip_mulVec_le' (A : Op L) (φ χ : Config L → ℂ) :
    ‖ip φ (A *ᵥ χ)‖ ≤ ‖A‖ * vn φ * vn χ := by
  calc
    _ ≤ vn φ * vn (A *ᵥ χ) := norm_ip_le _ _
    _ ≤ vn φ * (‖A‖ * vn χ) := mul_le_mul_of_nonneg_left (vn_mulVec_le A χ) (vn_nonneg _)
    _ = _ := by ring

/-- Component of `A ψ` orthogonal to `ψ` (for a unit `ψ`). -/
noncomputable def dev (ψ : Config L → ℂ) (A : Op L) : Config L → ℂ := A *ᵥ ψ - ev ψ A • ψ

theorem dev_add (ψ : Config L → ℂ) (A B : Op L) : dev ψ (A + B) = dev ψ A + dev ψ B := by
  simp only [dev, add_mulVec, map_add, add_smul]; abel

theorem dev_smul (ψ : Config L → ℂ) (z : ℂ) (A : Op L) : dev ψ (z • A) = z • dev ψ A := by
  simp [dev, smul_mulVec, smul_sub, smul_smul]

theorem dev_sum {ι : Type*} (s : Finset ι) (ψ : Config L → ℂ) (A : ι → Op L) :
    dev ψ (∑ i ∈ s, A i) = ∑ i ∈ s, dev ψ (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dev]
  | insert i s hi ih => simp [hi, dev_add, ih]

theorem vn_dev_sq {ψ : Config L → ℂ} (hψ : ip ψ ψ = 1) (A : Op L) :
    vn (dev ψ A) ^ 2 = (ip (A *ᵥ ψ) (A *ᵥ ψ)).re - Complex.normSq (ip ψ (A *ᵥ ψ)) := by
  let φ := A *ᵥ ψ
  let z := ip ψ φ
  have h : ip φ ψ = star z := star_dotProduct _ _
  rw [vn_sq]
  change (ip (φ - z • ψ) (φ - z • ψ)).re = (ip φ φ).re - Complex.normSq z
  rw [ip_sub_l, ip_sub_r, ip_smul_r, ip_smul_l, ip_sub_r, ip_smul_r, hψ, mul_one, h]
  change (ip φ φ - z * star z - star z * (z - z)).re = _
  simp [mul_comm z, ← Complex.normSq_eq_conj_mul_self]

theorem dev_of_ev_eq_zero {ψ : Config L → ℂ} {A : Op L} (h : ev ψ A = 0) : dev ψ A = A *ᵥ ψ := by
  simp [dev, h]

end OpenAux

open OpenAux FSumAux

variable {L : ℕ} {Jz Jp : ℕ → ℝ} {E₀ Δ : ℝ} {ψ : Config L → ℂ}

private theorem turn_moment (hg : GroundData L Jz Jp E₀ Δ ψ) {A : Op L} (hA : A.IsHermitian) :
    (1 / 2) * (ev ψ (turn A (turn A (exchangeH L Jz Jp)))).re =
    (ip (A *ᵥ ψ) (exchangeH L Jz Jp *ᵥ (A *ᵥ ψ))).re - E₀ * (ip (A *ᵥ ψ) (A *ᵥ ψ)).re := by
  let H := exchangeH L Jz Jp
  have hH : H.IsHermitian := exchangeH_isHermitian Jz Jp
  have h₁ : ev ψ (A * H * A) = ip (A *ᵥ ψ) (H *ᵥ (A *ᵥ ψ)) := by
    change ip ψ ((A * H * A) *ᵥ ψ) = _
    rw [mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, ip_mulVec_of_hermitian hA]
  have h₂ : ev ψ (A * A) = ip (A *ᵥ ψ) (A *ᵥ ψ) := by
    change ip ψ ((A * A) *ᵥ ψ) = _
    rw [← mulVec_mulVec, ip_mulVec_of_hermitian hA]
  change (1/2) * (ev ψ (turn A (turn A H))).re = _
  rw [turn_twice, map_sub, map_add, map_add, h₁, ev_eig_right hg.eig, ev_eig_left hH hg.eig, h₂]
  simp only [H, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- Variance form of the gap: `Δ ‖(1-P)Aψ‖² ≤ ½ Re ⟨ψ, [A,[H,A]] ψ⟩` for Hermitian `A`
(`turn A (turn A H) = [A,[H,A]]`). -/
theorem GroundData.dev_sq_le_turn (hg : GroundData L Jz Jp E₀ Δ ψ) {A : Op L}
    (hA : A.IsHermitian) :
    Δ * vn (dev ψ A) ^ 2 ≤ (1 / 2) * (ev ψ (turn A (turn A (exchangeH L Jz Jp)))).re := by
  rw [vn_dev_sq hg.norm, turn_moment hg hA]; exact hg.gap _

/-- A commutator with `H` has zero ground-state mean. -/
theorem GroundData.ev_turn_H (hg : GroundData L Jz Jp E₀ Δ ψ) (A : Op L) :
    ev ψ (turn A (exchangeH L Jz Jp)) = 0 := by
  simp [turn_apply, ev_eig_right hg.eig, ev_eig_left (exchangeH_isHermitian Jz Jp) hg.eig]

/-- First energy moment `≤` second moment `/ Δ`: with `X = ⟨Aψ,(H-E₀)Aψ⟩ = ½⟨[A,[H,A]]⟩`,
`Δ X ≤ ‖(H-E₀)Aψ‖² = ‖[H,A]ψ‖²`. -/
theorem GroundData.turn_le_sq (hg : GroundData L Jz Jp E₀ Δ ψ) {A : Op L} (hA : A.IsHermitian) :
    Δ * ((1 / 2) * (ev ψ (turn A (turn A (exchangeH L Jz Jp)))).re) ≤
      vn (turn A (exchangeH L Jz Jp) *ᵥ ψ) ^ 2 := by
  let H := exchangeH L Jz Jp
  let φ := A *ᵥ ψ
  let w := H *ᵥ φ - (E₀ : ℂ) • φ
  let X := (ip φ w).re
  have hm : (1/2) * (ev ψ (turn A (turn A H))).re = X := by
    rw [turn_moment hg hA]
    simp only [X, w, ip_sub_r, ip_smul_r, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, φ, H]
  have hw : ip ψ w = 0 := by
    simp only [w, ip_sub_r, ip_smul_r, H, ip_mulVec_of_hermitian (exchangeH_isHermitian Jz Jp),
      hg.eig, ip_smul_l, Complex.star_def, Complex.conj_ofReal, sub_self]
  have hcross : ip (dev ψ A) w = ip φ w := by simp [dev, ip_sub_l, ip_smul_l, hw, φ]
  have hCS : X ≤ vn (dev ψ A) * vn w := by
    change (ip φ w).re ≤ _
    rw [← hcross]; exact (Complex.re_le_norm _).trans (norm_ip_le _ _)
  have hgap := hg.dev_sq_le_turn hA
  rw [hm] at hgap
  have ht : turn A H *ᵥ ψ = (-I) • w := by
    simp only [turn_apply, smul_mulVec, sub_mulVec, ← mulVec_mulVec, H, hg.eig, mulVec_smul,
      w, φ, neg_smul, ← smul_neg, neg_sub]
  change Δ * ((1/2) * (ev ψ (turn A (turn A H))).re) ≤ vn (turn A H *ᵥ ψ) ^ 2
  rw [hm, ht, vn_smul, norm_neg, Complex.norm_I, one_mul]
  by_cases hx : 0 < X
  · have hsq := pow_le_pow_left₀ hx.le hCS 2
    rw [mul_pow] at hsq
    have hfull : Δ * X ^ 2 ≤ X * vn w ^ 2 := (mul_le_mul_of_nonneg_left hsq hg.pos.le).trans
      (by simpa only [← mul_assoc] using mul_le_mul_of_nonneg_right hgap (sq_nonneg (vn w)))
    exact le_of_mul_le_mul_right (a := X) (by nlinarith only [hfull]) hx
  · exact (mul_nonpos_of_nonneg_of_nonpos hg.pos.le (le_of_not_gt hx)).trans (sq_nonneg _)

end LSM
