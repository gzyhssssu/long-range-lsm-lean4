import LSM.Spec.General
import Mathlib

/-!
# Ground-line estimates for finite matrices

Use coordinate amplitudes together with the Euclidean norm. The two moment bounds are the
index-independent versions of `LSM.Open.Prelim`; only the projection inequality is needed
from the spectral theory. Here `turn A T = i[A,T]`, so `turn A (turn A H) = [A,[H,A]]`.
-/

open Matrix Complex Finset LSM.Spec.Gen
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace LSM.Gen

abbrev Mat (ι : Type) := Matrix ι ι ℂ
variable {ι : Type} [Fintype ι]

noncomputable def ip (φ χ : ι → ℂ) : ℂ := ∑ σ, star (φ σ) * χ σ

/-- Expectation, linear in the operator. -/
noncomputable def ev (ψ : ι → ℂ) : Mat ι →ₗ[ℂ] ℂ where
  toFun A := ip ψ (A *ᵥ ψ)
  map_add' A B := by
    change star ψ ⬝ᵥ ((A + B) *ᵥ ψ) = _
    rw [add_mulVec, dotProduct_add]
    rfl
  map_smul' z A := by
    change star ψ ⬝ᵥ ((z • A) *ᵥ ψ) = _
    rw [smul_mulVec, dotProduct_smul]
    rfl

theorem ip_mulVec_of_hermitian {A : Mat ι} (h : A.IsHermitian) (v w : ι → ℂ) :
    ip v (A *ᵥ w) = ip (A *ᵥ v) w := by
  change star v ⬝ᵥ (A *ᵥ w) = star (A *ᵥ v) ⬝ᵥ w
  rw [star_mulVec, h.eq, dotProduct_mulVec]

/-- Infinitesimal rotation of an observable `T`: `i [A,T]`.  Its second action on
`H` is precisely the double commutator `[A,[H,A]]`. -/
noncomputable def turn : Mat ι →ₗ[ℂ] Mat ι →ₗ[ℂ] Mat ι :=
  I • (LinearMap.mul ℂ (Mat ι) - (LinearMap.mul ℂ (Mat ι)).flip)

theorem turn_apply (A T : Mat ι) : turn A T = I • (A * T - T * A) := rfl

theorem turn_mul (A S T : Mat ι) : turn A (S * T) = turn A S * T + S * turn A T := by
  simp only [turn_apply, smul_mul_assoc, mul_smul_comm, ← smul_add]
  congr 1
  noncomm_ring

theorem turn_twice (A H : Mat ι) : turn A (turn A H) =
    A * H * A + A * H * A - (A * A * H + H * (A * A)) := by
  simp only [turn_apply, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul,
    Complex.I_mul_I, neg_one_smul]
  noncomm_ring

theorem ev_eig_right {H : Mat ι} {E : ℝ} {ψ : ι → ℂ}
    (h : H *ᵥ ψ = (E : ℂ) • ψ) (T : Mat ι) : ev ψ (T * H) = (E : ℂ) * ev ψ T := by
  change star ψ ⬝ᵥ ((T * H) *ᵥ ψ) = _
  rw [← mulVec_mulVec, h, mulVec_smul, dotProduct_smul]
  rfl

theorem ev_eig_left {H : Mat ι} {E : ℝ} {ψ : ι → ℂ} (hh : H.IsHermitian)
    (h : H *ᵥ ψ = (E : ℂ) • ψ) (T : Mat ι) : ev ψ (H * T) = (E : ℂ) * ev ψ T := by
  change ip ψ ((H * T) *ᵥ ψ) = _
  rw [← mulVec_mulVec, ip_mulVec_of_hermitian hh, h]
  change star ((E : ℂ) • ψ) ⬝ᵥ (T *ᵥ ψ) = _
  rw [star_smul, smul_dotProduct]
  simp only [Complex.star_def, Complex.conj_ofReal]
  rfl

/-- Euclidean norm of an amplitude. -/
noncomputable def vn (φ : ι → ℂ) : ℝ := ‖(WithLp.toLp 2 φ : EuclideanSpace ℂ ι)‖

theorem vn_nonneg (φ : ι → ℂ) : 0 ≤ vn φ := norm_nonneg _

private theorem ip_eq_inner (φ χ : ι → ℂ) :
    ip φ χ = inner ℂ (WithLp.toLp 2 φ) (WithLp.toLp 2 χ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

private theorem ip_sub_l (u v w : ι → ℂ) : ip (u - v) w = ip u w - ip v w := by
  change star (u - v) ⬝ᵥ w = _
  rw [star_sub, sub_dotProduct]; rfl

private theorem ip_sub_r (u v w : ι → ℂ) : ip u (v - w) = ip u v - ip u w := by
  exact dotProduct_sub _ _ _

private theorem ip_smul_l (z : ℂ) (v w : ι → ℂ) : ip (z • v) w = star z * ip v w := by
  change star (z • v) ⬝ᵥ w = _
  rw [star_smul, smul_dotProduct]; rfl

private theorem ip_smul_r (z : ℂ) (v w : ι → ℂ) : ip v (z • w) = z * ip v w := by
  exact dotProduct_smul _ _ _

theorem vn_sq (φ : ι → ℂ) : vn φ ^ 2 = (ip φ φ).re := by
  rw [ip_eq_inner]; exact norm_sq_eq_re_inner (𝕜 := ℂ) _

theorem vn_add_le (φ χ : ι → ℂ) : vn (φ + χ) ≤ vn φ + vn χ := by
  exact norm_add_le (WithLp.toLp 2 φ) (WithLp.toLp 2 χ)

theorem vn_smul (z : ℂ) (φ : ι → ℂ) : vn (z • φ) = ‖z‖ * vn φ := by
  exact norm_smul z (WithLp.toLp 2 φ)

theorem vn_sum_le {κ : Type*} (s : Finset κ) (φ : κ → ι → ℂ) :
    vn (∑ i ∈ s, φ i) ≤ ∑ i ∈ s, vn (φ i) := by
  unfold vn
  rw [WithLp.toLp_sum]; exact norm_sum_le _ _

theorem norm_ip_le (φ χ : ι → ℂ) : ‖ip φ χ‖ ≤ vn φ * vn χ := by
  rw [ip_eq_inner]; exact norm_inner_le_norm _ _

variable [DecidableEq ι]

theorem vn_mulVec_le (A : Mat ι) (φ : ι → ℂ) : vn (A *ᵥ φ) ≤ ‖A‖ * vn φ := by
  exact A.l2_opNorm_mulVec (WithLp.toLp 2 φ)

theorem norm_ip_mulVec_le' (A : Mat ι) (φ χ : ι → ℂ) :
    ‖ip φ (A *ᵥ χ)‖ ≤ ‖A‖ * vn φ * vn χ := by
  calc
    _ ≤ vn φ * vn (A *ᵥ χ) := norm_ip_le _ _
    _ ≤ vn φ * (‖A‖ * vn χ) := mul_le_mul_of_nonneg_left (vn_mulVec_le A χ) (vn_nonneg _)
    _ = _ := by ring

section Deviation
omit [DecidableEq ι]

/-- Component of `A ψ` orthogonal to `ψ` (for a unit `ψ`). -/
noncomputable def dev (ψ : ι → ℂ) (A : Mat ι) : ι → ℂ := A *ᵥ ψ - ev ψ A • ψ

theorem dev_add (ψ : ι → ℂ) (A B : Mat ι) : dev ψ (A + B) = dev ψ A + dev ψ B := by
  simp only [dev, add_mulVec, map_add, add_smul]; abel

theorem dev_smul (ψ : ι → ℂ) (z : ℂ) (A : Mat ι) : dev ψ (z • A) = z • dev ψ A := by
  simp [dev, smul_mulVec, smul_sub, smul_smul]

theorem dev_sum {κ : Type*} (s : Finset κ) (ψ : ι → ℂ) (A : κ → Mat ι) :
    dev ψ (∑ i ∈ s, A i) = ∑ i ∈ s, dev ψ (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dev]
  | insert i s hi ih => simp [hi, dev_add, ih]

theorem vn_dev_sq {ψ : ι → ℂ} (hψ : ip ψ ψ = 1) (A : Mat ι) :
    vn (dev ψ A) ^ 2 = (ip (A *ᵥ ψ) (A *ᵥ ψ)).re - Complex.normSq (ip ψ (A *ᵥ ψ)) := by
  let φ := A *ᵥ ψ
  let z := ip ψ φ
  have h : ip φ ψ = star z := star_dotProduct _ _
  rw [vn_sq]
  change (ip (φ - z • ψ) (φ - z • ψ)).re = (ip φ φ).re - Complex.normSq z
  rw [ip_sub_l, ip_sub_r, ip_smul_r, ip_smul_l, ip_sub_r, ip_smul_r, hψ, mul_one, h]
  change (ip φ φ - z * star z - star z * (z - z)).re = _
  simp [mul_comm z, ← Complex.normSq_eq_conj_mul_self]

theorem dev_of_ev_eq_zero {ψ : ι → ℂ} {A : Mat ι} (h : ev ψ A = 0) : dev ψ A = A *ᵥ ψ := by
  simp [dev, h]

theorem ev_eq_expect (ψ : ι → ℂ) (A : Mat ι) : ev ψ A = expect ψ A := rfl

end Deviation

structure State (H : Mat ι) (E₀ Δ : ℝ) (ψ : ι → ℂ) : Prop where
  herm : H.IsHermitian
  pos : 0 < Δ
  norm : ip ψ ψ = 1
  eig : H *ᵥ ψ = (E₀ : ℂ) • ψ
  uniq : ∀ φ : ι → ℂ, H *ᵥ φ = (E₀ : ℂ) • φ → ∃ c : ℂ, φ = c • ψ
  gap : ∀ φ : ι → ℂ,
    Δ * ((ip φ φ).re - Complex.normSq (ip ψ φ)) ≤
      (ip φ (H *ᵥ φ)).re - E₀ * (ip φ φ).re

variable {H : Mat ι} {E₀ Δ : ℝ} {ψ : ι → ℂ}

theorem coord_iff : IsGroundVec H E₀ ψ ↔ ‖WithLp.toLp 2 ψ‖ = 1 ∧
    WithLp.toLp 2 ψ ∈ ManyBody.groundSpace H E₀ := by
  rw [IsGroundVec, ManyBody.mem_groundSpace_iff_mulVec, WithLp.ofLp_toLp]
  have h := sq_eq_sq₀ (norm_nonneg (WithLp.toLp 2 ψ)) (zero_le_one' ℝ)
  rw [EuclideanSpace.norm_sq_eq, WithLp.ofLp_toLp, one_pow] at h
  rw [h]

theorem exists_vec (h : UniqueGap H E₀ Δ) : ∃ ψ, IsGroundVec H E₀ ψ := by
  obtain ⟨v, hv, hv₀⟩ := (Submodule.ne_bot_iff _).mp h.2.1.1
  let Ω := (‖v‖ : ℂ)⁻¹ • v
  have hΩ : ‖Ω‖ = 1 := norm_smul_inv_norm (𝕜 := ℂ) hv₀
  exact ⟨Ω.ofLp, coord_iff.mpr ⟨hΩ, Submodule.smul_mem _ _ hv⟩⟩

omit [DecidableEq ι] in
private lemma ip_ofLp_eq_inner (x y : EuclideanSpace ℂ ι) : ip x.ofLp y.ofLp = ⟪x, y⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

theorem mkState (hH : H.IsHermitian) (h : UniqueGap H E₀ Δ) (hp : IsGroundVec H E₀ ψ) :
    State H E₀ Δ ψ := by
  obtain ⟨hΔ, hgap, hrank⟩ := h
  let Ω := WithLp.toLp 2 ψ
  obtain ⟨hΩ, hmem⟩ := coord_iff.mp hp
  have hspan := eq_span_singleton_of_mem_of_finrank_eq_one hrank hmem (by
    intro hz
    simp [hz] at hΩ)
  refine ⟨hH, hΔ, ?_, hp.2, ?_, ?_⟩
  · change ip Ω.ofLp Ω.ofLp = _
    rw [ip_ofLp_eq_inner, inner_self_eq_norm_sq_to_K]
    simp [Ω, hΩ]
  · intro φ hφ
    have hφmem := (ManyBody.mem_groundSpace_iff_mulVec (ψ := WithLp.toLp 2 φ)).mpr hφ
    rw [hspan] at hφmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hφmem
    exact ⟨c, congrArg WithLp.ofLp hc.symm⟩
  · intro φ
    have hnorm (u : EuclideanSpace ℂ ι) : ‖u‖ ^ 2 = (ip u.ofLp u.ofLp).re :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) u).trans (congrArg Complex.re (ip_ofLp_eq_inner u u).symm)
    have hbound := Matrix.PosSemidef.gap_le (Ω := Ω)
      (hgap.posSemidef_sub_smul_one hH hΩ hspan) (WithLp.toLp 2 φ)
    simpa only [hnorm, ← ip_ofLp_eq_inner, Matrix.ofLp_toLpLin, WithLp.ofLp_toLp,
      Complex.normSq_eq_norm_sq] using hbound

omit [DecidableEq ι] in
private theorem turn_moment (hg : State H E₀ Δ ψ) {A : Mat ι} (hA : A.IsHermitian) :
    (1 / 2) * (ev ψ (turn A (turn A H))).re =
    (ip (A *ᵥ ψ) (H *ᵥ (A *ᵥ ψ))).re - E₀ * (ip (A *ᵥ ψ) (A *ᵥ ψ)).re := by
  have hH : H.IsHermitian := hg.herm
  have h₁ : ev ψ (A * H * A) = ip (A *ᵥ ψ) (H *ᵥ (A *ᵥ ψ)) := by
    change ip ψ ((A * H * A) *ᵥ ψ) = _
    rw [mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, ip_mulVec_of_hermitian hA]
  have h₂ : ev ψ (A * A) = ip (A *ᵥ ψ) (A *ᵥ ψ) := by
    change ip ψ ((A * A) *ᵥ ψ) = _
    rw [← mulVec_mulVec, ip_mulVec_of_hermitian hA]
  change (1/2) * (ev ψ (turn A (turn A H))).re = _
  rw [turn_twice, map_sub, map_add, map_add, h₁, ev_eig_right hg.eig, ev_eig_left hH hg.eig, h₂]
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  ring

omit [DecidableEq ι] in
/-- Variance form of the gap: `Δ ‖(1-P)Aψ‖² ≤ ½ Re ⟨ψ, [A,[H,A]] ψ⟩` for Hermitian `A`
(`turn A (turn A H) = [A,[H,A]]`). -/
theorem State.dev_sq_le_turn (hg : State H E₀ Δ ψ) {A : Mat ι}
    (hA : A.IsHermitian) :
    Δ * vn (dev ψ A) ^ 2 ≤ (1 / 2) * (ev ψ (turn A (turn A H))).re := by
  rw [vn_dev_sq hg.norm, turn_moment hg hA]; exact hg.gap _

omit [DecidableEq ι] in
/-- A commutator with `H` has zero ground-state mean. -/
theorem State.ev_turn_H (hg : State H E₀ Δ ψ) (A : Mat ι) :
    ev ψ (turn A H) = 0 := by
  simp [turn_apply, ev_eig_right hg.eig, ev_eig_left (hg.herm) hg.eig]

omit [DecidableEq ι] in
/-- First energy moment `≤` second moment `/ Δ`: with `X = ⟨Aψ,(H-E₀)Aψ⟩ = ½⟨[A,[H,A]]⟩`,
`Δ X ≤ ‖(H-E₀)Aψ‖² = ‖[H,A]ψ‖²`. -/
theorem State.turn_le_sq (hg : State H E₀ Δ ψ) {A : Mat ι} (hA : A.IsHermitian) :
    Δ * ((1 / 2) * (ev ψ (turn A (turn A H))).re) ≤
      vn (turn A H *ᵥ ψ) ^ 2 := by
  let φ := A *ᵥ ψ
  let w := H *ᵥ φ - (E₀ : ℂ) • φ
  let X := (ip φ w).re
  have hm : (1/2) * (ev ψ (turn A (turn A H))).re = X := by
    rw [turn_moment hg hA]
    simp only [X, w, ip_sub_r, ip_smul_r, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, φ]
  have hw : ip ψ w = 0 := by
    simp only [w, ip_sub_r, ip_smul_r, ip_mulVec_of_hermitian (hg.herm),
      hg.eig, ip_smul_l, Complex.star_def, Complex.conj_ofReal, sub_self]
  have hcross : ip (dev ψ A) w = ip φ w := by simp [dev, ip_sub_l, ip_smul_l, hw, φ]
  have hCS : X ≤ vn (dev ψ A) * vn w := by
    change (ip φ w).re ≤ _
    rw [← hcross]; exact (Complex.re_le_norm _).trans (norm_ip_le _ _)
  have hgap := hg.dev_sq_le_turn hA
  rw [hm] at hgap
  have ht : turn A H *ᵥ ψ = (-I) • w := by
    simp only [turn_apply, smul_mulVec, sub_mulVec, ← mulVec_mulVec, hg.eig, mulVec_smul,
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

omit [DecidableEq ι] in
theorem State.vn_one (hg : State H E₀ Δ ψ) : vn ψ = 1 := by
  apply (sq_eq_sq₀ (vn_nonneg _) zero_le_one).mp
  rw [vn_sq, hg.norm, Complex.one_re, one_pow]

omit [DecidableEq ι] in
theorem State.sum_sq (hg : State H E₀ Δ ψ) : ∑ σ, ‖ψ σ‖ ^ 2 = 1 := by
  have h : vn ψ ^ 2 = 1 := by rw [hg.vn_one, one_pow]
  simpa only [vn, EuclideanSpace.norm_sq_eq, WithLp.ofLp_toLp] using h

theorem State.ev_le (hg : State H E₀ Δ ψ) (A : Mat ι) : ‖ev ψ A‖ ≤ ‖A‖ := by
  change ‖ip ψ (A *ᵥ ψ)‖ ≤ _
  simpa only [hg.vn_one, mul_one] using norm_ip_mulVec_le' A ψ ψ

omit [DecidableEq ι] in
/-- A symmetry of the Hamiltonian preserves the unique ground line. -/
theorem State.ev_turn_symmetry (hg : State H E₀ Δ ψ) {Q : Mat ι}
    (hq : Q.IsHermitian) (hc : Commute Q H) (A : Mat ι) : ev ψ (turn Q A) = 0 := by
  obtain ⟨c, he⟩ := hg.uniq (Q *ᵥ ψ) (by
    rw [mulVec_mulVec, ← hc.eq, ← mulVec_mulVec, hg.eig, mulVec_smul])
  have hr := ip_mulVec_of_hermitian hq ψ ψ
  rw [he, ip_smul_r, ip_smul_l, hg.norm, mul_one, mul_one] at hr
  have heq : ev ψ (Q * A) = ev ψ (A * Q) := by
    change ip ψ ((Q * A) *ᵥ ψ) = ip ψ ((A * Q) *ᵥ ψ)
    rw [← mulVec_mulVec, ← mulVec_mulVec, ip_mulVec_of_hermitian hq, he,
      mulVec_smul, ip_smul_l, ip_smul_r, ← hr]
  simp [turn_apply, heq]

end LSM.Gen
