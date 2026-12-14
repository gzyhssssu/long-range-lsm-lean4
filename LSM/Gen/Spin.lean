import LSM.Gen.Prelim
import LSM.Gen.Norm

/-!
# Local observables and bonds

The `onSite` of the statement is QICLean's `placeAt` on the constant family of sites.
For the transverse terms it is useful to work in the raising and lowering basis.
-/

open Matrix Complex Finset LSM.Spec.Gen
open scoped Matrix.Norms.L2Operator

namespace LSM.Gen

abbrev Op (n L : ℕ) := Mat (Conf n L)

variable {n L : ℕ}

open NormAux (onSite_eq)

theorem site_comm {i j : Fin L} (h : i ≠ j) (A B : Mat (Fin (n+1))) :
    Commute (onSite i A) (onSite j B) := by
  rw [onSite_eq, onSite_eq]
  exact ManyBody.commute_of_mem_supportedOperators_of_disjoint
    (ManyBody.placeAt_mem_supportedOperators _ _) (ManyBody.placeAt_mem_supportedOperators _ _)
    (by simpa using h)

theorem site_comm_self (i j : Fin L) (A : Mat (Fin (n+1))) :
    Commute (onSite i A) (onSite j A) := by
  by_cases h : i = j
  · subst j; exact Commute.refl _
  · exact site_comm h _ _

noncomputable def up (n : ℕ) (i : Fin L) : Op n L := onSite i (locP n)

theorem sx_up (n : ℕ) (i : Fin L) :
    SX (n := n) i = (1/2 : ℂ) • (up n i + (up n i)ᴴ) := by
  simp only [SX, locX, up, onSite_eq, ManyBody.placeAt_smul, ManyBody.placeAt_add,
    ManyBody.placeAt_conjTranspose]

theorem sy_up (n : ℕ) (i : Fin L) :
    SY (n := n) i = (-I/2 : ℂ) • (up n i - (up n i)ᴴ) := by
  simp only [SY, locY, up, onSite_eq, ManyBody.placeAt_smul, ManyBody.placeAt_sub,
    ManyBody.placeAt_conjTranspose]

theorem sz_diag (n : ℕ) (i : Fin L) :
    SZ (n := n) i = diagonal fun σ : Conf n L => (mag n (σ i) : ℂ) := by
  rw [SZ, locZ, onSite_eq, ManyBody.placeAt_diagonal]

theorem sx_herm (n : ℕ) (i : Fin L) : (SX (n := n) i).IsHermitian := by
  rw [sx_up]
  change (_ • _)ᴴ = _
  simp [conjTranspose_smul, add_comm]

theorem sy_herm (n : ℕ) (i : Fin L) : (SY (n := n) i).IsHermitian := by
  rw [sy_up]
  change (_ • _)ᴴ = _
  simp [conjTranspose_smul, ← smul_neg, neg_div]

theorem sz_herm (n : ℕ) (i : Fin L) : (SZ (n := n) i).IsHermitian := by
  rw [sz_diag]
  change (diagonal _)ᴴ = _
  simp

theorem xy_up (n : ℕ) (i j : Fin L) :
    SX i * SX j + SY i * SY j =
      (1/2 : ℂ) • (up n i * (up n j)ᴴ + (up n i)ᴴ * up n j) := by
  simp only [sx_up, sy_up, smul_mul_assoc, mul_smul_comm]
  simp only [smul_smul, div_mul_div_comm, neg_mul_neg, I_mul_I, mul_add, add_mul, mul_sub, sub_mul]
  module

variable {Jz Jp : Fin L → Fin L → ℝ}

theorem bond_symm (n : ℕ) (hz : Symm Jz) (hp : Symm Jp) (i j : Fin L) :
    bond n Jz Jp i j = bond n Jz Jp j i := by
  simp only [bond, hz i j, hp i j, SX, SY, SZ, (site_comm_self i j _).eq]

theorem bond_herm (n : ℕ) (Jz Jp : Fin L → Fin L → ℝ) (i j : Fin L) :
    (bond n Jz Jp i j).IsHermitian := by
  have hx := ((sx_herm n i).commute_iff (sx_herm n j)).mp (site_comm_self i j (locX n))
  have hy := ((sy_herm n i).commute_iff (sy_herm n j)).mp (site_comm_self i j (locY n))
  have hz := ((sz_herm n i).commute_iff (sz_herm n j)).mp (site_comm_self i j (locZ n))
  exact (hz.smul (Complex.conj_ofReal _)).add ((hx.add hy).smul (Complex.conj_ofReal _))

theorem pairH_herm (n : ℕ) (Jz Jp : Fin L → Fin L → ℝ) : (pairH n Jz Jp).IsHermitian := by
  unfold pairH
  refine isSelfAdjoint_sum _ fun i _ => isSelfAdjoint_sum _ fun j _ => ?_
  split
  · exact bond_herm _ _ _ _ _
  · exact Matrix.isHermitian_zero

/-- Folding the ordered sum avoids a factor of two when working with `Strength`. -/
theorem fold_pairs {A : Type*} [AddCommMonoid A] (a : Fin L → Fin L → A)
    (hd : ∀ i, a i i = 0) :
    ∑ i, ∑ j, a i j = ∑ i, ∑ j, if i < j then a i j + a j i else 0 := by
  let g (i j : Fin L) := if i < j then a i j else 0
  let r (i j : Fin L) := if i < j then a j i else 0
  have e (i j) : a i j = g i j + r j i := by
    rcases lt_trichotomy i j with h | rfl | h <;> simp [g, r, *, not_lt_of_gt]
  calc
    _ = ∑ i, ∑ j, (g i j + r j i) := by
      apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; exact e i j
    _ = (∑ i, ∑ j, g i j) + ∑ i, ∑ j, r i j := by
      simp only [sum_add_distrib]; rw [sum_comm (f := fun i j => r j i)]
    _ = _ := by
      simp only [← sum_add_distrib]; apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro j _; by_cases h : i < j <;> simp [g,r,h]

theorem strength_sum {J : ℝ} (hz : Symm Jz) (hp : Symm Jp) (hs : Strength n Jz Jp J)
    (r : Fin L → ℝ) (hr : ∀ i, 0 ≤ r i) :
    (∑ i, ∑ j, if i < j then ‖bond n Jz Jp i j‖ * (r i + r j) else 0) ≤ J * ∑ i, r i := by
  let a (i j : Fin L) := if j ≠ i then ‖bond n Jz Jp i j‖ * r i else 0
  calc
    _ = ∑ i, ∑ j, a i j := by
      rw [fold_pairs a (fun i => by simp [a])]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      by_cases h : i < j
      · simp only [a, h, ite_true, ite_eq_left h.ne, ite_eq_left h.ne.symm, bond_symm n hz hp j i, mul_add]
      · simp [h]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun i _ => ?_
      simpa only [a, ← Finset.sum_filter, Finset.filter_ne', Finset.sum_mul] using
        mul_le_mul_of_nonneg_right (hs i) (hr i)

end LSM.Gen
