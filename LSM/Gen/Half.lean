import LSM.Spec.General

/-! Bridge to the spin-one-half convention in `LSM.Spec.Defs`. -/

open Matrix Complex LSM.Spec LSM.Spec.Gen

namespace LSM
namespace Gen
variable {L : ℕ} (j : Fin L) (σ τ : Config L)

private lemma flip_iff : τ = flipAt j σ ↔ (∀ k, k ≠ j → σ k = τ k) ∧ τ j = σ j + 1 := by
  constructor
  · rintro rfl
    constructor
    · intro k h; simp [flipAt, h]
    · simp [flipAt]
  · rintro ⟨h, hj⟩
    funext k
    by_cases hk : k = j
    · simpa [hk, flipAt] using hj
    · simpa [flipAt, hk] using (h k hk).symm

private lemma xyz_half : SX (n := 1) j = Sx j ∧ SY (n := 1) j = Sy j ∧ SZ (n := 1) j = Sz j := by
  have hz (s t : Config L) : s = t ↔ (∀ k, k ≠ j → s k = t k) ∧ s j = t j := by
    constructor
    · rintro rfl; simp
    · rintro ⟨h, hj⟩; funext i; by_cases hi : i = j
      · simpa [hi] using hj
      · exact h i hi
  have hx (a b : Fin 2) : locX 1 a b = if b = a+1 then (1/2 : ℂ) else 0 := by
    fin_cases a <;> fin_cases b <;> norm_num [locX,locP,Matrix.smul_apply,Matrix.add_apply,Matrix.conjTranspose_apply]
  have hy (a b : Fin 2) : locY 1 a b = if b = a+1 then (if a = 0 then -I/2 else I/2) else 0 := by
    fin_cases a <;> fin_cases b <;> norm_num [locY,locP,Matrix.smul_apply,Matrix.sub_apply,Matrix.conjTranspose_apply]
    ring
  have hw (a b : Fin 2) : locZ 1 a b = if a = b then (if a = 0 then (1/2 : ℂ) else -(1/2 : ℂ)) else 0 := by
    fin_cases a <;> fin_cases b <;> norm_num [locZ,mag,diagonal_apply]
  refine ⟨?_,?_,?_⟩
  · ext1 s t
    unfold SX onSite Sx
    simp only [hx, flip_iff, ite_and]
  · ext1 s t
    unfold SY onSite Sy
    simp only [hy, flip_iff, ite_and]
  · ext1 s t
    unfold SZ onSite Sz
    simp only [hw, diagonal_apply, hz s t, ite_and]
end Gen

open Gen
theorem gen_spinHalf : SpinHalf := by
  intro M z p
  unfold pairH exchangeH bond ringC
  simp_rw [fun i : Fin M => (xyz_half i).1, fun i : Fin M => (xyz_half i).2.1, fun i : Fin M => (xyz_half i).2.2]

theorem Gen.spinHalf_of_ring (he : RingExclusion) : SpinHalfExclusion := by
  intro a c z p ha hc hcl hu
  apply he 1 a c (fun _ => z) (fun _ => p) (by decide) ha hc (fun _ => hcl)
  have hs := gen_spinHalf
  unfold SpinHalf at hs
  unfold LSM.Spec.Gen.HasUGUGS
  simp_rw [hs]
  exact hu

end LSM
