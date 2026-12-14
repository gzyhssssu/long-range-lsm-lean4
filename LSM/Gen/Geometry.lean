import LSM.Spec.General
import LSM.Core.Analysis

/-!
# Interaction strengths and twist weights on rings and open chains

For either geometry, at most two partners of a fixed site occur at any given distance.
We use this count both for the strength estimate (assuming the operator norm estimate for
one bond) and for the weight `Wsum`. On a ring the cosine allows the phase difference to
be computed along the shorter arc. On an open chain we keep the actual distance, so the
bound holds throughout the interpolation from the identity to the full twist.
-/

namespace LSM.Gen

open LSM.Spec.Gen LSM.Spec Matrix Complex
open scoped Matrix.Norms.L2Operator

variable {n L M : ℕ} {α C : ℝ}

/-- The operator norm bound needed for a single bond. -/
def BondNorm (n : ℕ) : Prop := ∀ {L : ℕ} (Jz Jp : Fin L → Fin L → ℝ) (i j : Fin L),
  ‖bond n Jz Jp i j‖ ≤ 2 * ((n : ℝ) / 2) ^ 2 * (|Jz i j| + |Jp i j|)

namespace GeomAux

open Finset

/-- Off the diagonal, the distance is in `[1, M]` and equals one of the two directed
cyclic displacements. -/
structure Geometry (D : Fin L → Fin L → ℕ) (M : ℕ) : Prop where
  pos : 1 ≤ L
  mem : ∀ i j, i ≠ j → D i j ∈ Icc 1 M
  dir : ∀ i j, D i j = (j - i).val ∨ D i j = (i - j).val

theorem ringGeometry (hM : 1 ≤ M) : Geometry (ringDist (L := 2 * M)) M where
  pos := by omega
  mem i j hij := mem_Icc.mpr ⟨one_le_ringDist hij, by have := two_mul_ringDist_le i j; omega⟩
  dir i j := min_choice _ _

def openDist (i j : Fin L) : ℕ := Nat.dist i.val j.val

theorem openGeometry (hL : 1 ≤ L) : Geometry (openDist (L := L)) (L - 1) where
  pos := hL
  mem i j hij := by
    rw [mem_Icc, openDist, Nat.dist]
    omega
  dir i j := by
    rcases le_total i j with hij | hji
    · exact Or.inl ((Nat.dist_eq_sub_of_le hij).trans (Fin.coe_sub_iff_le.mpr hij).symm)
    · exact Or.inr ((Nat.dist_eq_sub_of_le_right hji).trans (Fin.coe_sub_iff_le.mpr hji).symm)

theorem cast_openDist (i j : Fin L) : (openDist i j : ℝ) = |(i.val : ℝ) - j.val| := by
  unfold openDist
  rcases le_total i.val j.val with hij | hji
  · rw [Nat.dist_eq_sub_of_le hij, Nat.cast_sub hij, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hij))]
  · rw [Nat.dist_eq_sub_of_le_right hji, Nat.cast_sub hji,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hji))]

theorem open_envelope {Jz Jp : Fin L → Fin L → ℝ} (h : OpenClass α C Jz Jp) (i j : Fin L)
    (hij : i ≠ j) : |Jz i j| + |Jp i j| ≤ C * (openDist i j : ℝ) ^ (-α) := by
  rw [cast_openDist]
  exact h i j hij

variable {D : Fin L → Fin L → ℕ}

open Fin.NatCast in
/-- Summing by distance costs a factor of at most two, even at the antipode or an endpoint. -/
theorem Geometry.row_le (hD : Geometry D M) (i : Fin L) {f : ℕ → ℝ} (hf : ∀ d, 0 ≤ f d) :
    ∑ j ∈ univ.erase i, f (D i j) ≤ 2 * ∑ d ∈ Icc 1 M, f d := by
  have : NeZero L := i.neZero
  have hm : ∀ j ∈ univ.erase i, D i j ∈ Icc 1 M :=
    fun j hj => hD.mem i j (mem_erase.mp hj).1.symm
  rw [← sum_fiberwise_of_maps_to' hm f, mul_sum]
  refine sum_le_sum fun d _ => ?_
  rw [sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hf d)
  norm_cast
  calc
    _ ≤ ({(d : Fin L) + i, i - (d : Fin L)} : Finset (Fin L)).card := by
      apply card_le_card
      intro j hj
      have hd := (mem_filter.mp hj).2
      rw [mem_insert, mem_singleton, ← hd]
      rcases hD.dir i j with h | h
      · left; rw [h, Fin.cast_val_eq_self, sub_add_cancel]
      · right; rw [h, Fin.cast_val_eq_self, sub_sub_cancel]
    _ ≤ 2 := (card_insert_le _ _).trans (by simp)

/-- A uniform finite sum bound for the coupling envelope gives a uniform strength. -/
theorem Geometry.strength (hD : Geometry D M) (hb : BondNorm n)
    {Jz Jp : Fin L → Fin L → ℝ} {f : ℕ → ℝ} {B : ℝ} (hf : ∀ d, 0 ≤ f d)
    (hs : ∑ d ∈ Icc 1 M, f d ≤ B)
    (h : ∀ i j, i ≠ j → |Jz i j| + |Jp i j| ≤ f (D i j)) :
    Strength n Jz Jp ((n : ℝ) ^ 2 * B) := by
  intro i
  calc
    _ ≤ 2 * ((n : ℝ) / 2) ^ 2 * ∑ j ∈ univ.erase i, f (D i j) := by
      rw [mul_sum]
      exact sum_le_sum fun j hj => (hb Jz Jp i j).trans
        (mul_le_mul_of_nonneg_left (h i j (mem_erase.mp hj).1.symm) (by positivity))
    _ ≤ 2 * ((n : ℝ) / 2) ^ 2 * (2 * B) :=
      mul_le_mul_of_nonneg_left ((hD.row_le i hf).trans
        (mul_le_mul_of_nonneg_left hs (by norm_num))) (by positivity)
    _ = _ := by ring

theorem Geometry.strength_class (hD : Geometry D M) (hb : BondNorm n) (hα : 1 < α) (hC : 0 < C)
    {Jz Jp : Fin L → Fin L → ℝ}
    (h : ∀ i j, i ≠ j → |Jz i j| + |Jp i j| ≤ C * (D i j : ℝ) ^ (-α)) :
    Strength n Jz Jp ((n : ℝ) ^ 2 * C * zeta α) := by
  rw [mul_assoc]
  refine hD.strength hb (f := fun d => C * (d : ℝ) ^ (-α)) (fun _ => by positivity) ?_ h
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simpa only [zeta, Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ)] using
    (summable_zeta hα).sum_le_tsum (range M) (fun _ _ => by positivity)

/-! ### Angular factors -/

theorem cos_open (i j : Fin L) (t : ℝ) :
    Real.cos (t * lsmAngle L i - t * lsmAngle L j) =
      Real.cos (t * (2 * Real.pi / L) * (openDist i j : ℝ)) := by
  rw [cast_openDist,
    show t * lsmAngle L i - t * lsmAngle L j =
      t * (2 * Real.pi / L) * ((i.val : ℝ) - j.val) by unfold lsmAngle; ring]
  rcases le_total 0 ((i.val : ℝ) - j.val) with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, mul_neg, Real.cos_neg]

theorem cos_ring (i j : Fin L) (hij : i ≠ j) :
    Real.cos (lsmAngle L i - lsmAngle L j) =
      Real.cos (2 * Real.pi / L * (ringDist i j : ℝ)) := by
  have h := cos_open i j 1
  simp only [one_mul] at h
  have hmin : ringDist i j = min (openDist i j) (L - openDist i j) := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [ringDist_eq_of_lt hlt, openDist, Nat.dist_eq_sub_of_le hlt.le]
    · rw [ringDist_comm, ringDist_eq_of_lt hgt, openDist, Nat.dist_eq_sub_of_le_right hgt.le]
  rw [h, hmin]
  rcases min_choice (openDist i j) (L - openDist i j) with he | he
  · rw [he]
  · have hL : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
    have hd : openDist i j ≤ L := by unfold openDist Nat.dist; omega
    rw [he, Nat.cast_sub hd,
      show 2 * Real.pi / L * ((L : ℝ) - openDist i j) =
        2 * Real.pi - 2 * Real.pi / L * openDist i j by field_simp,
      Real.cos_two_pi_sub]

theorem angular_le (x : ℝ) (d : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (h : Real.cos x = Real.cos (t * (2 * Real.pi / L) * (d : ℝ))) :
    2 * (1 - Real.cos x) ≤ (2 * Real.pi / L) ^ 2 * (d : ℝ) ^ 2 := by
  have ht0 := ht.1
  calc
    _ ≤ (t * (2 * Real.pi / L) * (d : ℝ)) ^ 2 := by
      rw [h]
      linarith [Real.one_sub_sq_div_two_le_cos (x := t * (2 * Real.pi / L) * (d : ℝ))]
    _ ≤ (1 * (2 * Real.pi / L) * (d : ℝ)) ^ 2 := by gcongr; exact ht.2
    _ = _ := by rw [one_mul, mul_pow]

theorem ring_angular_le (i j : Fin L) (hij : i ≠ j) :
    2 * (1 - Real.cos (lsmAngle L i - lsmAngle L j)) ≤
      (2 * Real.pi / L) ^ 2 * (ringDist i j : ℝ) ^ 2 :=
  angular_le _ _ (t := 1) ⟨zero_le_one, le_rfl⟩ (by rw [one_mul]; exact cos_ring i j hij)

/-- Combine the per-site estimate with the angular bound, omitting the zero diagonal. -/
theorem Geometry.weight (hD : Geometry D M) {Jp : Fin L → Fin L → ℝ} {θ : Fin L → ℝ}
    (hθ : ∀ i j, i ≠ j → 2 * (1 - Real.cos (θ i - θ j)) ≤
      (2 * Real.pi / L) ^ 2 * (D i j : ℝ) ^ 2)
    {f : ℕ → ℝ} (hf : ∀ d, 0 ≤ f d)
    (h : ∀ i j, i ≠ j → (D i j : ℝ) ^ 2 * Jp i j ^ 2 ≤ f (D i j)) :
    Wsum Jp θ ≤ 8 * Real.pi ^ 2 / (L : ℝ) * ∑ d ∈ Icc 1 M, f d := by
  unfold Wsum
  calc
    _ ≤ ∑ _i : Fin L, (2 * Real.pi / L) ^ 2 * (2 * ∑ d ∈ Icc 1 M, f d) := by
      refine sum_le_sum fun i _ => ?_
      rw [← sum_erase_add _ _ (mem_univ i)]
      simp only [sub_self, Real.cos_zero, mul_zero, add_zero]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hD.row_le i hf) (sq_nonneg _))
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      have hij := (mem_erase.mp hj).1.symm
      calc
        _ ≤ Jp i j ^ 2 * ((2 * Real.pi / L) ^ 2 * (D i j : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (hθ i j hij) (sq_nonneg _)
        _ = (2 * Real.pi / L) ^ 2 * ((D i j : ℝ) ^ 2 * Jp i j ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (h i j hij) (sq_nonneg _)
    _ = _ := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hL : (0 : ℝ) < L := by exact_mod_cast (show 0 < L from hD.pos)
      field_simp
      ring

/-- Use the same envelope as in `strength_class`. The finite weight estimate itself
needs no summability condition on the exponent. -/
theorem Geometry.weight_class (hD : Geometry D M) (_hα : 1 < α) (hC : 0 < C)
    {Jz Jp : Fin L → Fin L → ℝ} {θ : Fin L → ℝ}
    (hθ : ∀ i j, i ≠ j → 2 * (1 - Real.cos (θ i - θ j)) ≤
      (2 * Real.pi / L) ^ 2 * (D i j : ℝ) ^ 2)
    (h : ∀ i j, i ≠ j → |Jz i j| + |Jp i j| ≤ C * (D i j : ℝ) ^ (-α)) :
    Wsum Jp θ ≤ 8 * Real.pi ^ 2 * C ^ 2 / (L : ℝ) *
      ∑ d ∈ Icc 1 M, (d : ℝ) ^ (2 - 2 * α) := by
  calc
    _ ≤ 8 * Real.pi ^ 2 / (L : ℝ) * ∑ d ∈ Icc 1 M, C ^ 2 * (d : ℝ) ^ (2 - 2 * α) := by
      refine hD.weight hθ (fun _ => by positivity) ?_
      intro i j hij
      have hd : 0 < (D i j : ℝ) := by
        exact_mod_cast (show 0 < D i j from (mem_Icc.mp (hD.mem i j hij)).1)
      have hp : |Jp i j| ≤ C * (D i j : ℝ) ^ (-α) :=
        (le_add_of_nonneg_left (abs_nonneg _)).trans (h i j hij)
      calc
        _ ≤ (D i j : ℝ) ^ 2 * (C * (D i j : ℝ) ^ (-α)) ^ 2 := by
          rw [← sq_abs (Jp i j), pow_two (|Jp i j|), pow_two (C * _)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul hp hp (abs_nonneg _) (by positivity))
            (sq_nonneg _)
        _ = _ := by
          rw [show (2 : ℝ) - 2 * α = 2 + (-α + -α) by ring,
            Real.rpow_add hd, Real.rpow_two, Real.rpow_add hd]
          ring
    _ = _ := by rw [← mul_sum]; ring

end GeomAux

open GeomAux

/-- Strength of an even ring with a power-law envelope. -/
theorem ringStrength (hb : BondNorm n) (hM : 1 ≤ M) (hα : 1 < α) (hC : 0 < C)
    {Jz Jp : ℕ → ℝ} (h : InClass α C Jz Jp) :
    Strength n (L := 2 * M) (ringC Jz) (ringC Jp) ((n : ℝ) ^ 2 * C * zeta α) :=
  (ringGeometry hM).strength_class hb hα hC fun _ _ hij => h _ (one_le_ringDist hij)

/-- A summable fixed profile bounds the strength independently of the ring size. -/
theorem summableStrength (hb : BondNorm n) {Jz Jp : ℕ → ℝ}
    (h : Summable (fun r => |Jz r| + |Jp r|)) :
    ∃ J : ℝ, ∀ M : ℕ, 1 ≤ M → Strength n (L := 2 * M) (ringC Jz) (ringC Jp) J := by
  refine ⟨(n : ℝ) ^ 2 * ∑' d, (|Jz d| + |Jp d|), fun M hM => ?_⟩
  exact (ringGeometry hM).strength hb (f := fun d => |Jz d| + |Jp d|) (fun _ => by positivity)
    (h.sum_le_tsum _ (fun _ _ => by positivity)) (fun _ _ _ => le_rfl)

/-- Strength of an open chain with a power-law envelope. -/
theorem openStrength (hb : BondNorm n) (hL : 1 ≤ L) (hα : 1 < α) (hC : 0 < C)
    {Jz Jp : Fin L → Fin L → ℝ} (h : OpenClass α C Jz Jp) :
    Strength n Jz Jp ((n : ℝ) ^ 2 * C * zeta α) :=
  (openGeometry hL).strength_class hb hα hC (open_envelope h)

/-- Ring weight in terms of the transverse profile, without a decay assumption. -/
theorem ringW (hM : 1 ≤ M) (Jp : ℕ → ℝ) :
    Wsum (ringC Jp) (lsmAngle (2 * M)) ≤
      8 * Real.pi ^ 2 / ((2 * M : ℕ) : ℝ) * ∑ d ∈ Finset.Icc 1 M, (d : ℝ) ^ 2 * Jp d ^ 2 := by
  exact (ringGeometry hM).weight ring_angular_le (fun _ => by positivity) (fun _ _ _ => le_rfl)

/-- Ring weight under a power-law envelope. -/
theorem ringW_class (hM : 1 ≤ M) (hα : 1 < α) (hC : 0 < C)
    {Jz Jp : ℕ → ℝ} (h : InClass α C Jz Jp) :
    Wsum (ringC Jp) (lsmAngle (2 * M)) ≤ 8 * Real.pi ^ 2 * C ^ 2 / ((2 * M : ℕ) : ℝ) *
      ∑ d ∈ Finset.Icc 1 M, (d : ℝ) ^ (2 - 2 * α) :=
  (ringGeometry hM).weight_class hα hC (Jz := ringC Jz) ring_angular_le
    (fun _ _ hij => h _ (one_le_ringDist hij))

/-- Open-chain weight, uniformly for all partial twists `0 ≤ t ≤ 1`. -/
theorem openW (hL : 1 ≤ L) (hα : 1 < α) (hC : 0 < C)
    {Jz Jp : Fin L → Fin L → ℝ} (h : OpenClass α C Jz Jp)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Wsum Jp (fun j => t * lsmAngle L j) ≤ 8 * Real.pi ^ 2 * C ^ 2 / (L : ℝ) *
      ∑ d ∈ Finset.Icc 1 (L - 1), (d : ℝ) ^ (2 - 2 * α) :=
  (openGeometry hL).weight_class hα hC
    (fun i j _ => angular_le _ _ ht (cos_open i j t)) (open_envelope h)

end LSM.Gen
