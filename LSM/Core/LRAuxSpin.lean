import LSM.Core.Spin
import LSM.Core.Analysis
import QICLean.ManyBody.Sites.Placement.PlaceAlong
import QICLean.ManyBody.Dynamics.Interaction

/-! The exchange Hamiltonian as a two-site interaction. Its incident bond norms at
one site sum to at most `C * zeta α`. -/

open Matrix Complex Finset
open LSM.Spec
open scoped Matrix.Norms.L2Operator

namespace LSM.LRAux

abbrev Sites (L : ℕ) : Fin L → Type := fun _ => Fin 2

inductive Axis | x | y | z

variable {L : ℕ}

noncomputable def spin (a : Axis) : Fin L → Matrix (Config L) (Config L) ℂ :=
  match a with
  | .x => Sx
  | .y => Sy
  | .z => Sz

private noncomputable def localSpin : Axis → Matrix (Fin 2) (Fin 2) ℂ
  | .x => fun a b => if b = a + 1 then 1 / 2 else 0
  | .y => fun a b => if b = a + 1 then yv a else 0
  | .z => Matrix.diagonal zv

private lemma spin_placeAt (a : Axis) (j : Fin L) :
    spin a j = ManyBody.placeAt (X := Sites L) j (localSpin a) := by
  cases a with
  | z => exact (ManyBody.placeAt_diagonal (X := Sites L) j zv).symm
  | x =>
    apply Matrix.mulVec_injective
    funext ψ σ
    rw [spin, Sx_mulVec, ManyBody.placeAt_mulVec_apply]
    simp [localSpin, ite_mul, flipAt]
  | y =>
    apply Matrix.mulVec_injective
    funext ψ σ
    rw [spin, Sy_mulVec, ManyBody.placeAt_mulVec_apply]
    simp [localSpin, ite_mul, flipAt]

lemma spin_supported (a : Axis) (j : Fin L) : spin a j ∈ ManyBody.supportedOperators (Sites L) {j} := by
  rw [spin_placeAt]; exact ManyBody.placeAt_mem_supportedOperators _ _

private lemma localSpin_hermitian (a : Axis) : (localSpin a).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [localSpin, yv, zv, Complex.star_def, Matrix.diagonal_apply]

lemma spin_hermitian (a : Axis) (j : Fin L) : (spin a j).IsHermitian := by
  rw [spin_placeAt]; exact ManyBody.isHermitian_placeAt (localSpin_hermitian a)

private lemma localSpin_square (a : Axis) :
    (localSpin a)ᴴ * localSpin a = (1 / 4 : ℂ) • 1 := by
  rw [(localSpin_hermitian a).eq]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [localSpin, yv, zv, Matrix.diagonal_apply,
      Matrix.smul_apply, Matrix.one_apply, div_mul_div_comm]

lemma norm_spin_le (a : Axis) (j : Fin L) : ‖spin a j‖ ≤ 1 / 2 := by
  rw [spin_placeAt]
  refine (ManyBody.norm_placeAt_le _ _).trans ?_
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (localSpin a)
  rw [localSpin_square, norm_smul] at h
  norm_num at h
  nlinarith

lemma spin_commute (a b : Axis) {i j : Fin L} (h : i ≠ j) : Commute (spin a i) (spin b j) :=
  ManyBody.commute_of_mem_supportedOperators_of_disjoint (spin_supported a i) (spin_supported b j)
    (by simpa using h)

abbrev Edge (L : ℕ) := Fin L × Fin L

def region (e : Edge L) : Finset (Fin L) := {e.1, e.2}

private noncomputable def bond (Jz Jp : ℕ → ℝ) (e : Edge L) : Matrix (Config L) (Config L) ℂ :=
  if e.1 < e.2 then
    (Jz (ringDist e.1 e.2) : ℂ) • (spin .z e.1 * spin .z e.2) +
      (Jp (ringDist e.1 e.2) : ℂ) • (spin .x e.1 * spin .x e.2 + spin .y e.1 * spin .y e.2)
  else 0

private lemma bond_supported (Jz Jp : ℕ → ℝ) (e : Edge L) :
    bond Jz Jp e ∈ ManyBody.supportedOperators (Sites L) (region e) := by
  have h (a : Axis) : spin a e.1 * spin a e.2 ∈ ManyBody.supportedOperators (Sites L) (region e) :=
    mul_mem (ManyBody.supportedOperators_mono (by simp [region]) (spin_supported a e.1))
      (ManyBody.supportedOperators_mono (by simp [region]) (spin_supported a e.2))
  unfold bond
  split_ifs
  · exact add_mem (SMulMemClass.smul_mem _ (h .z)) (SMulMemClass.smul_mem _ (add_mem (h .x) (h .y)))
  · exact zero_mem _

noncomputable def interaction (L : ℕ) (Jz Jp : ℕ → ℝ) :
    ManyBody.Interaction (Sites L) region := ⟨bond Jz Jp, bond_supported Jz Jp⟩

lemma interaction_hamiltonian (Jz Jp : ℕ → ℝ) :
    (interaction L Jz Jp).hamiltonian = exchangeH L Jz Jp := by
  rw [ManyBody.Interaction.hamiltonian, Fintype.sum_prod_type]; rfl

lemma interaction_hermitian (Jz Jp : ℕ → ℝ) (e : Edge L) : ((interaction L Jz Jp).term e).IsHermitian := by
  change (bond Jz Jp e).IsHermitian
  unfold bond
  split_ifs with he
  · have h (a : Axis) : (spin a e.1 * spin a e.2).IsHermitian :=
      ((spin_hermitian a e.1).commute_iff (spin_hermitian a e.2)).mp (spin_commute a a he.ne)
    exact ((h .z).smul (Complex.conj_ofReal _)).add (((h .x).add (h .y)).smul (Complex.conj_ofReal _))
  · exact Matrix.isHermitian_zero

private lemma norm_bond_le {α C : ℝ} {Jz Jp : ℕ → ℝ} (hJ : InClass α C Jz Jp)
    (e : Edge L) (he : e.1 < e.2) :
    ‖bond Jz Jp e‖ ≤ C / 2 * ((ringDist e.1 e.2 : ℕ) : ℝ) ^ (-α) := by
  let d := ringDist e.1 e.2
  have h (a : Axis) : ‖spin a e.1 * spin a e.2‖ ≤ 1 / 4 := by
    exact (norm_mul_le _ _).trans ((mul_le_mul (norm_spin_le a e.1) (norm_spin_le a e.2)
      (norm_nonneg _) (by norm_num)).trans_eq (by norm_num))
  have hxy : ‖spin .x e.1 * spin .x e.2 + spin .y e.1 * spin .y e.2‖ ≤ 1 / 2 := by
    linarith [norm_add_le (spin .x e.1 * spin .x e.2) (spin .y e.1 * spin .y e.2), h .x, h .y]
  rw [bond, ite_eq_left he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have hz := mul_le_mul_of_nonneg_left (h .z) (abs_nonneg (Jz d))
  have hp := mul_le_mul_of_nonneg_left hxy (abs_nonneg (Jp d))
  have henv := hJ d (one_le_ringDist he.ne)
  change _ ≤ C / 2 * (d : ℝ) ^ (-α)
  change |Jz d| * _ + |Jp d| * _ ≤ _
  linarith [abs_nonneg (Jz d)]

/-- A bond with ordered endpoints incident to `i` is indexed exactly once by its other endpoint. -/
private lemma sum_incident_pairs (g : Fin L → Fin L → ℝ) (hs : ∀ x y, g x y = g y x) (i : Fin L) :
    ∑ e : Edge L, (if e.1 < e.2 ∧ i ∈ region e then g e.1 e.2 else 0) =
      ∑ k ∈ univ.erase i, g i k := by
  classical
  have h (e : Edge L) : (if e.1 < e.2 ∧ i ∈ region e then g e.1 e.2 else 0) =
      (if i = e.1 then (if i < e.2 then g i e.2 else 0) else 0) +
      (if i = e.2 then (if e.1 < i then g e.1 i else 0) else 0) := by
    by_cases hi : i = e.1 <;> by_cases hj : i = e.2 <;> simp_all [region]
  simp only [h, Finset.sum_add_distrib]
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← Finset.sum_add_distrib, ← Finset.filter_ne', Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases lt_trichotomy i x with h | rfl | h
  · simp [h, h.ne', h.not_gt]
  · simp
  · simp [h, h.ne, h.not_gt, hs x i]

lemma interaction_budget {α C : ℝ} {Jz Jp : ℕ → ℝ} (hα : 1 < α) (hC : 0 < C)
    (hJ : InClass α C Jz Jp) (i : Fin L) :
    ∑ e : Edge L, (if i ∈ region e then ‖(interaction L Jz Jp).term e‖ else 0) ≤ C * zeta α := by
  classical
  let g (x y : Fin L) := C / 2 * ((ringDist x y : ℕ) : ℝ) ^ (-α)
  calc _ ≤ ∑ e : Edge L, (if e.1 < e.2 ∧ i ∈ region e then g e.1 e.2 else 0) := by
          refine Finset.sum_le_sum fun e _ => ?_
          by_cases hm : i ∈ region e <;> by_cases he : e.1 < e.2
          · simp only [hm, he, and_self, ite_true]; exact norm_bond_le hJ e he
          · simp [hm, he, interaction, bond]
          · simp [hm]
          · simp [hm]
    _ = ∑ k ∈ univ.erase i, g i k := sum_incident_pairs g (fun x y => by simp only [g, ringDist_comm x y]) i
    _ ≤ C / 2 * (2 * zeta α) := by
        dsimp only [g]
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_ringDist_rpow_le hα i) (by positivity)
    _ = _ := by ring

end LSM.LRAux
