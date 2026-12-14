import LSM.Gen.Main
import LSM.Gen.Ring
import LSM.Gen.Open
import LSM.Gen.Half

/-! # Consequences of the twist-energy theorem -/

open Matrix Complex LSM.Spec.Gen
open scoped Matrix.Norms.L2Operator

namespace LSM

/-- The norm of a single bond is at most `2 S² (|Jz| + |Jp|)`. -/
theorem Gen.bond_norm (n : ℕ) : Gen.BondNorm n := by
  intro L Jz Jp i j
  let S := (n : ℝ) / 2
  have h {A B : Gen.Op n L} (ha : ‖A‖ ≤ S) (hb : ‖B‖ ≤ S) : ‖A * B‖ ≤ S ^ 2 := by
    rw [sq]
    exact (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) (by unfold S; positivity))
  have hx := h (Gen.norm_SX_le n i) (Gen.norm_SX_le n j)
  have hy := h (Gen.norm_SY_le n i) (Gen.norm_SY_le n j)
  have hz := h (Gen.norm_SZ_le n i) (Gen.norm_SZ_le n j)
  have hxy := (norm_add_le _ _).trans (add_le_add hx hy)
  unfold bond
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  refine (add_le_add (mul_le_mul_of_nonneg_left hz (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hxy (abs_nonneg _))).trans ?_
  change |Jz i j| * S^2 + |Jp i j| * (S^2 + S^2) ≤ 2 * S^2 * (|Jz i j| + |Jp i j|)
  linarith only [mul_nonneg (abs_nonneg (Jz i j)) (sq_nonneg S)]

theorem gen_ringBound : LSM.Spec.Gen.RingBound :=
  Gen.ringBound_of_main gen_main Gen.bond_norm

theorem gen_ringRates : LSM.Spec.Gen.RingRates := Gen.ringRates_of_bound gen_ringBound

theorem gen_ringExclusion : LSM.Spec.Gen.RingExclusion := Gen.ringExclusion_of_bound gen_ringBound

theorem gen_summableExclusion : LSM.Spec.Gen.SummableExclusion :=
  Gen.summableExclusion_of_main gen_main Gen.bond_norm

theorem gen_openBound : LSM.Spec.Gen.OpenBound := Gen.openBound_of_main gen_main Gen.bond_norm

theorem gen_openLimit : LSM.Spec.Gen.OpenLimit := Gen.openLimit_of_main gen_main Gen.bond_norm

theorem gen_spinHalfExclusion : LSM.Spec.Gen.SpinHalfExclusion :=
  Gen.spinHalf_of_ring gen_ringExclusion

end LSM
