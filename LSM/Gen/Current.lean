import LSM.Gen.Spin

/-!
# Diagonal rotations and the current

Record a definite change in the weighted magnetization on every nonzero matrix entry.
This describes both the infinitesimal action of `Zmode` and the finite action of the twist.
-/

open Matrix Complex Finset LSM.Spec.Gen

namespace LSM.Gen

variable {n L : ℕ}

noncomputable def angle (q : Fin L → ℝ) (σ : Conf n L) : ℝ := ∑ i, q i * mag n (σ i)

noncomputable def Zmode (n : ℕ) (q : Fin L → ℝ) : Op n L :=
  diagonal fun σ : Conf n L => (angle q σ : ℂ)

theorem Zmode_herm (n : ℕ) (q : Fin L → ℝ) : (Zmode n q).IsHermitian := by
  change (diagonal _)ᴴ = _
  simp [Zmode]

/-- A matrix all of whose transitions have the given change `x q` for every profile `q`. -/
def Shift (A : Op n L) (x : (Fin L → ℝ) → ℝ) : Prop :=
  ∀ q σ τ, A σ τ ≠ 0 → angle q σ - angle q τ = x q

variable {A B : Op n L} {x y : (Fin L → ℝ) → ℝ}

theorem Shift.mul (ha : Shift A x) (hb : Shift B y) : Shift (A * B) (fun q => x q + y q) := by
  intro q σ τ h
  rw [Matrix.mul_apply] at h
  obtain ⟨ρ, _, hρ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  dsimp only
  rw [← ha q σ ρ (left_ne_zero_of_mul hρ), ← hb q ρ τ (right_ne_zero_of_mul hρ)]
  ring

theorem Shift.adj (ha : Shift A x) : Shift Aᴴ (fun q => -x q) := by
  intro q σ τ h
  dsimp only
  rw [← ha q τ σ (by simpa using h), neg_sub]

theorem Shift.rotate (ha : Shift A x) (q : Fin L → ℝ) :
    turn (Zmode n q) A = (I * (x q : ℂ)) • A := by
  ext1 σ τ
  simp only [turn_apply, Zmode, Matrix.smul_apply, Matrix.sub_apply, diagonal_mul,
    mul_diagonal, smul_eq_mul]
  by_cases h : A σ τ = 0
  · simp [h]
  rw [← ha q σ τ h, ofReal_sub]
  ring

theorem Shift.rotate2 (ha : Shift A x) (q : Fin L → ℝ) :
    turn (Zmode n q) (turn (Zmode n q) A) = (-((x q : ℂ) ^ 2)) • A := by
  rw [ha.rotate, map_smul, ha.rotate, smul_smul, mul_mul_mul_comm, I_mul_I, neg_one_mul, sq]

theorem shift_up (n : ℕ) (i : Fin L) : Shift (up n i) (fun q => q i) := by
  intro q σ τ h
  simp only [up, onSite, locP] at h
  split_ifs at h with ho hi <;> try contradiction
  have hm : mag n (σ i) - mag n (τ i) = 1 := by
    simp only [mag, ← hi, Nat.cast_add, Nat.cast_one]
    ring
  unfold angle
  rw [← sum_sub_distrib, Finset.sum_eq_single i]
  · rw [← mul_sub, hm, mul_one]
  · intro j _ hj
    rw [ho j hj, sub_self]
  · simp

theorem shift_z (n : ℕ) (i : Fin L) : Shift (SZ (n := n) i) (fun _ => 0) := by
  intro q σ τ h
  rw [sz_diag, diagonal_apply] at h
  split at h
  · subst τ; exact sub_self _
  · contradiction

theorem rotate_X (n : ℕ) (q : Fin L → ℝ) (i : Fin L) :
    turn (Zmode n q) (SX i) = (-(q i : ℂ)) • SY i := by
  rw [sx_up, sy_up, map_smul, map_add, (shift_up n i).rotate, (shift_up n i).adj.rotate,
    ofReal_neg]
  module

theorem rotate_Y (n : ℕ) (q : Fin L → ℝ) (i : Fin L) :
    turn (Zmode n q) (SY i) = (q i : ℂ) • SX i := by
  rw [sx_up, sy_up, map_smul, map_sub, (shift_up n i).rotate, (shift_up n i).adj.rotate,
    ofReal_neg, smul_sub, smul_smul, smul_smul]
  have e : -I / 2 * (I * (q i : ℂ)) = (q i : ℂ) / 2 := by
    rw [← mul_assoc, div_mul_eq_mul_div, neg_mul, I_mul_I]
    ring
  rw [mul_neg, mul_neg, e]
  module

theorem rotate_Z (n : ℕ) (q : Fin L → ℝ) (i : Fin L) :
    turn (Zmode n q) (SZ i) = 0 := by
  simp [(shift_z n i).rotate]

/-- A transverse current with real coefficients. -/
noncomputable def curr (n : ℕ) (κ : Fin L → Fin L → ℝ) : Op n L :=
  ∑ i, ∑ j, (κ i j : ℂ) • (SX i * SY j)

theorem curr_hermitian (n : ℕ) (κ : Fin L → Fin L → ℝ) (hκ : ∀ i, κ i i = 0) :
    (curr n κ).IsHermitian := by
  unfold curr
  refine isSelfAdjoint_sum _ fun i _ => isSelfAdjoint_sum _ fun j _ => ?_
  by_cases h : i = j
  · subst j; simp [hκ]
  · have hxy := ((sx_herm n i).commute_iff (sy_herm n j)).mp (site_comm h (locX n) (locY n))
    exact hxy.smul (Complex.conj_ofReal _)

noncomputable def kap (Jp : Fin L → Fin L → ℝ) (q : Fin L → ℝ) (i j : Fin L) : ℝ :=
  Jp i j * (q i - q j)

theorem kap_self (Jp : Fin L → Fin L → ℝ) (q : Fin L → ℝ) (i : Fin L) : kap Jp q i i = 0 := by
  simp [kap]

variable {Jz Jp : Fin L → Fin L → ℝ}

theorem turn_pairH (n : ℕ) (Jz : Fin L → Fin L → ℝ) (hp : Symm Jp) (q : Fin L → ℝ) :
    turn (Zmode n q) (pairH n Jz Jp) = curr n (kap Jp q) := by
  unfold curr
  rw [fold_pairs _ (fun i => by simp [kap_self])]
  simp only [pairH, map_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i < j
  · have e : SY (n := n) i * SX j = SX j * SY i := (site_comm h.ne (locY n) (locX n)).eq
    simp only [ite_eq_left h, bond, map_add, map_smul, turn_mul, rotate_X, rotate_Y, rotate_Z,
      zero_mul, mul_zero, add_zero, smul_zero, zero_add, smul_mul_assoc, mul_smul_comm, e,
      kap, hp j i, Complex.ofReal_mul, Complex.ofReal_sub]
    module
  · simp [h]

theorem total_comm (n : ℕ) (Jz : Fin L → Fin L → ℝ) (hp : Symm Jp) :
    Commute (Zmode n (fun _ => (1 : ℝ))) (pairH n Jz Jp) := by
  have h := turn_pairH n Jz hp (fun _ => 1)
  simp only [curr, kap, sub_self, mul_zero, ofReal_zero, zero_smul, sum_const_zero,
    turn_apply, smul_eq_zero, I_ne_zero, false_or, sub_eq_zero] at h
  exact h

variable {E Δ : ℝ} {ψ : Conf n L → ℂ}

theorem State.ev_transverse (hg : State (pairH n Jz Jp) E Δ ψ) (hp : Symm Jp) (i : Fin L) :
    ev ψ (SX i) = 0 ∧ ev ψ (SY i) = 0 := by
  have h := hg.ev_turn_symmetry (Zmode_herm n _) (total_comm n Jz hp)
  constructor
  · simpa [rotate_Y] using h (SY i)
  · simpa [rotate_X] using h (SX i)

end LSM.Gen
