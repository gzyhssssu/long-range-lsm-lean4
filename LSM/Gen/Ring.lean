import LSM.Gen.Geometry
import LSM.Gen.Symmetry

/-!
# Gap bounds on rings

Translation forces the twist expectation to vanish. Thus `Main` bounds the fourth
power of the gap in terms of the twist weight, independently of the decay profile.
-/

namespace LSM.Gen

open LSM.Spec.Gen LSM.Spec Matrix Complex

/-- Apply the current-fluctuation bound on a ring with a given upper bound on `Wsum`. -/
private theorem ringGap (hm : Main) {n L : ℕ} {Jz Jp : ℕ → ℝ} {J E₀ Δ B : ℝ}
    (hn : Odd n) (hL : 1 ≤ L) (hJ : Strength n (L := L) (ringC Jz) (ringC Jp) J)
    (hu : UniqueGap (pairH n (L := L) (ringC Jz) (ringC Jp)) E₀ Δ)
    (hW : Wsum (ringC Jp) (lsmAngle L) ≤ B) :
    (∀ ψ, IsGroundVec (pairH n (L := L) (ringC Jz) (ringC Jp)) E₀ ψ →
      expect ψ (twist n (lsmAngle L)) = 0) ∧
    Δ ^ 4 ≤ Kspin n * J ^ 2 * B := by
  have hs (f : ℕ → ℝ) : Symm (L := L) (ringC f) := fun i j => congrArg f (ringDist_comm i j)
  have hz (ψ : Conf n L → ℂ) (hg : IsGroundVec (pairH n (ringC Jz) (ringC Jp)) E₀ ψ) :=
    (mkState (pairH_herm _ _ _) hu hg).ring_zero hn hL
  refine ⟨hz, ?_⟩
  obtain ⟨ψ, hg⟩ := exists_vec hu
  obtain ⟨-, hlo, hhi⟩ := hm n L _ _ J (lsmAngle L) E₀ Δ ψ (hs Jz) (hs Jp) hJ hu hg
  have h := hlo.trans hhi
  rw [hz ψ hg, norm_zero, zero_pow (by norm_num), sub_zero, mul_one,
    div_mul_eq_mul_div, le_div_iff₀ (pow_pos hu.1 3), ← pow_succ'] at h
  exact h.trans (mul_le_mul_of_nonneg_left hW (by unfold Kspin; positivity))

/-- Corollary 1: the finite-size bound for an arbitrary power-law envelope. -/
theorem ringBound_of_main (hm : Main) (hb : ∀ n, BondNorm n) : RingBound := by
  intro n M α C Jz Jp hn hM hα hC hclass
  refine ⟨ringStrength (hb n) hM hα hC hclass, ?_⟩
  intro J E₀ Δ hJ hu
  obtain ⟨hz, hΔ⟩ := ringGap hm hn (by omega) hJ hu (ringW_class hM hα hC hclass)
  exact ⟨hz, hΔ.trans_eq (by ring)⟩

/-- A fixed summable profile gives a size-independent strength, so the assumed
vanishing weighted second moment rules out a uniform positive gap. -/
theorem summableExclusion_of_main (hm : Main) (hb : ∀ n, BondNorm n) : SummableExclusion := by
  rintro n Jz Jp hn hsum hlim ⟨Δ, M₀, hgap⟩
  obtain ⟨J, hJ⟩ := summableStrength (hb n) hsum
  obtain ⟨_, hu₀⟩ := hgap M₀ le_rfl
  have h := hlim.const_mul (Kspin n * J ^ 2 * (8 * Real.pi ^ 2))
  rw [mul_zero] at h
  obtain ⟨M, hM, hM₀, hsmall⟩ := ((Filter.eventually_ge_atTop 1).and
    ((Filter.eventually_ge_atTop M₀).and (h.eventually_lt_const (pow_pos hu₀.1 4)))).exists
  obtain ⟨_, hu⟩ := hgap M hM₀
  have hΔ := (ringGap hm hn (by omega) (hJ M hM) hu (ringW hM Jp)).2
  exact hsmall.not_ge (hΔ.trans_eq (by ring))

end LSM.Gen
