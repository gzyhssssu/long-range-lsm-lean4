import LSM.Gen.Current
import LSM.Core.Analysis

/-!
# Spin-flip and translation symmetries for arbitrary spin

Both symmetries act by permutations of the configurations. On the unique ground line
these preserve amplitude norms. The flip conjugates the twist phase, and on a ring
with half-odd-integer spin a translation negates it in the zero magnetization sector.
-/

open LSM.Spec.Gen LSM.Spec Matrix Complex Finset

namespace LSM.Gen

variable {n L : ℕ} {Jz Jp : Fin L → Fin L → ℝ} {E Δ : ℝ} {ψ : Conf n L → ℂ}

namespace SymmAux

section GroundLine

variable {ι : Type} [Fintype ι] {H : Mat ι} {v : ι → ℂ}

/-- A permutation symmetry of `H` acts by a phase on the ground line. -/
private lemma norm_perm (hg : State H E Δ v)
    (e : Equiv.Perm ι) (hH : H.submatrix e e = H) (σ : ι) : ‖v (e σ)‖ = ‖v σ‖ := by
  have heig : H *ᵥ (v ∘ e) = (E : ℂ) • (v ∘ e) := by
    have h := submatrix_mulVec_equiv H (v ∘ e) e e
    rw [hH, show (v ∘ e) ∘ e.symm = v by funext i; simp, hg.eig] at h
    exact h
  obtain ⟨c, hc⟩ := hg.uniq _ heig
  have he : (∑ τ, ‖(v ∘ e) τ‖ ^ 2) = 1 :=
    (Equiv.sum_comp e (fun τ => ‖v τ‖ ^ 2)).trans hg.sum_sq
  rw [hc] at he
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum, hg.sum_sq, mul_one] at he
  have hn : ‖c‖ = 1 := by nlinarith [norm_nonneg c]
  change ‖(v ∘ e) σ‖ = _
  rw [hc, Pi.smul_apply, smul_eq_mul, norm_mul, hn, one_mul]

end GroundLine

private lemma expect_twist (ψ : Conf n L → ℂ) (θ : Fin L → ℝ) :
    expect ψ (twist n θ) = ∑ σ, (‖ψ σ‖ : ℂ) ^ 2 *
      Complex.exp (I * ((∑ j, θ j * mag n (σ j) : ℝ) : ℂ)) := by
  apply Finset.sum_congr rfl
  intro σ _
  rw [twist, mulVec_diagonal, Complex.star_def, ← Complex.conj_mul']
  ring

private lemma pairH_apply (σ τ : Conf n L) : pairH n Jz Jp σ τ =
    ∑ i, ∑ j, if i < j then bond n Jz Jp i j σ τ else 0 := by
  simp only [pairH, Matrix.sum_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs <;> rfl

/-! ## Spin flip -/

private def spinFlip : Equiv.Perm (Conf n L) :=
  (Equiv.refl (Fin L)).arrowCongr Fin.revPerm

private lemma spinFlip_apply (σ : Conf n L) (j : Fin L) : spinFlip σ j = (σ j).rev := rfl

private lemma mag_rev (k : Fin (n + 1)) : mag n k.rev = -mag n k := by
  rw [mag, mag, Fin.val_rev, Nat.cast_sub (by omega)]
  push_cast
  ring

/-- The raising operator becomes the lowering operator. -/
private lemma locP_rev (a b : Fin (n + 1)) : locP n a.rev b.rev = locP n b a := by
  have he : a.rev.val + 1 = b.rev.val ↔ b.val + 1 = a.val := by
    simp only [Fin.val_rev]; omega
  simp only [locP, he]
  split_ifs with h
  · have hb : (b.rev.val : ℝ) = (n : ℝ) + 1 - a.val := by
      rw [Fin.val_rev, h, Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hb, show (n : ℝ) + 1 - (n + 1 - a.val) = a.val by ring, mul_comm]
  · rfl

private lemma star_locP (a b : Fin (n + 1)) : star (locP n a b) = locP n a b := by
  unfold locP
  split_ifs <;> simp

private lemma flip_SX (j : Fin L) :
    (SX (n := n) j).submatrix spinFlip spinFlip = SX j := by
  apply Matrix.ext
  intro σ τ
  simp only [submatrix_apply, SX, onSite, spinFlip_apply, Fin.rev_inj, locX,
    Matrix.smul_apply, Matrix.add_apply, conjTranspose_apply, locP_rev, star_locP, add_comm]

private lemma flip_SY (j : Fin L) :
    (SY (n := n) j).submatrix spinFlip spinFlip = -SY j := by
  apply Matrix.ext
  intro σ τ
  simp only [submatrix_apply, SY, onSite, spinFlip_apply, Fin.rev_inj, locY,
    Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply, conjTranspose_apply,
    locP_rev, star_locP, smul_eq_mul]
  split_ifs <;> ring

private lemma flip_SZ (j : Fin L) :
    (SZ (n := n) j).submatrix spinFlip spinFlip = -SZ j := by
  apply Matrix.ext
  intro σ τ
  simp only [submatrix_apply, SZ, onSite, spinFlip_apply, Fin.rev_inj, locZ,
    Matrix.neg_apply, diagonal_apply, mag_rev, Complex.ofReal_neg]
  split_ifs <;> simp

private lemma flip_bond (i j : Fin L) :
    (bond n Jz Jp i j).submatrix spinFlip spinFlip = bond n Jz Jp i j := by
  simp only [bond, submatrix_add, submatrix_smul, Pi.add_apply, Pi.smul_apply,
    ← submatrix_mul_equiv _ _ _ spinFlip _, flip_SZ, flip_SX, flip_SY, neg_mul_neg]

private lemma flip_H : (pairH n Jz Jp).submatrix spinFlip spinFlip = pairH n Jz Jp := by
  apply Matrix.ext
  intro σ τ
  simp only [submatrix_apply, pairH_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs
  · exact congrArg (fun A => A σ τ) (flip_bond i j)
  · rfl

end SymmAux

open SymmAux

/-- The spin flip preserves the ground-state probabilities and conjugates the twist. -/
theorem State.twist_real (hg : State (pairH n Jz Jp) E Δ ψ)
    (θ : Fin L → ℝ) : (expect ψ (twist n θ)).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [expect_twist, map_sum]
  refine Fintype.sum_equiv spinFlip _ _ fun σ => ?_
  rw [norm_perm hg spinFlip flip_H σ]
  simp [spinFlip_apply, mag_rev, ← Complex.exp_conj, Finset.sum_neg_distrib]

namespace SymmAux

/-- Conservation gives a fixed total magnetization on the support. The spin flip
preserves the support and reverses the magnetization, so that value is zero. -/
private lemma mag_zero (hg : State (pairH n Jz Jp) E Δ ψ) (hp : Symm Jp)
    (σ : Conf n L) (hσ : ψ σ ≠ 0) : ∑ j, mag n (σ j) = 0 := by
  let Q := Zmode n (fun _ : Fin L => 1)
  have hc : Commute Q (pairH n Jz Jp) := total_comm n Jz hp
  have heig : pairH n Jz Jp *ᵥ (Q *ᵥ ψ) = (E : ℂ) • (Q *ᵥ ψ) := by
    rw [mulVec_mulVec, ← hc.eq, ← mulVec_mulVec, hg.eig, mulVec_smul]
  obtain ⟨c, he⟩ := hg.uniq _ heig
  have he' (τ : Conf n L) (hτ : ψ τ ≠ 0) : ((∑ j, mag n (τ j) : ℝ) : ℂ) = c := by
    have h := congrFun he τ
    simp only [Q, Zmode, angle, mulVec_diagonal, one_mul, Pi.smul_apply, smul_eq_mul] at h
    exact mul_right_cancel₀ hτ h
  have hflip : ψ (spinFlip σ) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_perm hg spinFlip flip_H σ]
    exact norm_ne_zero_iff.mpr hσ
  have h := Complex.ofReal_injective ((he' _ hflip).trans (he' _ hσ).symm)
  simp only [spinFlip_apply, mag_rev, sum_neg_distrib, neg_eq_self] at h
  exact h

/-! ## Translation -/

private def translate : Equiv.Perm (Conf n L) :=
  (finRotate L).symm.arrowCongr (Equiv.refl (Fin (n + 1)))

private lemma translate_apply (σ : Conf n L) (j : Fin L) :
    translate σ j = σ (finRotate L j) := rfl

private lemma translate_onSite (j : Fin L) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    (onSite j A).submatrix translate translate = onSite (finRotate L j) A := by
  apply Matrix.ext
  intro σ τ
  have h : (∀ k, k ≠ j → σ (finRotate L k) = τ (finRotate L k)) ↔
      (∀ k, k ≠ finRotate L j → σ k = τ k) := by
    conv_rhs => rw [← (finRotate L).forall_congr_right]
    simp only [ne_eq, Equiv.apply_eq_iff_eq]
  simp only [submatrix_apply, onSite, translate_apply, h]

private lemma translate_bond (z p : ℕ → ℝ) (i j : Fin L) :
    (bond n (ringC z) (ringC p) i j).submatrix translate translate =
      bond n (ringC z) (ringC p) (finRotate L i) (finRotate L j) := by
  simp only [bond, submatrix_add, submatrix_smul, Pi.add_apply, Pi.smul_apply,
    ← submatrix_mul_equiv _ _ _ translate _, SZ, SX, SY, translate_onSite,
    ringC, ringDist_finRotate]

/-- Symmetrize before translating: the cyclic permutation need not preserve `<`. -/
private lemma sum_lt_eq_half (F : Fin L → Fin L → ℂ) (hF : ∀ i j, F i j = F j i) :
    (∑ i, ∑ j, if i < j then F i j else 0) = (∑ i, ∑ j, if i ≠ j then F i j else 0) / 2 := by
  rw [eq_div_iff (two_ne_zero' ℂ), mul_two]
  conv_lhs => rhs; rw [sum_comm]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.ne, h.not_gt]
  · simp
  · simp [h, h.ne', h.not_gt, hF j i]

private lemma sum_lt_rotate (F G : Fin L → Fin L → ℂ) (hG : ∀ i j, G i j = G j i)
    (h : ∀ i j, F i j = G (finRotate L i) (finRotate L j)) :
    (∑ i, ∑ j, if i < j then F i j else 0) = ∑ i, ∑ j, if i < j then G i j else 0 := by
  have hF (i j : Fin L) : F i j = F j i := by rw [h, h, hG]
  rw [sum_lt_eq_half F hF, sum_lt_eq_half G hG]
  congr 1
  refine Fintype.sum_equiv (finRotate L) _ _ fun i => Fintype.sum_equiv (finRotate L) _ _ fun j => ?_
  simp only [ne_eq, Equiv.apply_eq_iff_eq, h]

private lemma translate_H {z p : ℕ → ℝ}
    (hb : ∀ i j : Fin L, bond n (ringC z) (ringC p) i j = bond n (ringC z) (ringC p) j i) :
    (pairH n (L := L) (ringC z) (ringC p)).submatrix translate translate =
      pairH n (ringC z) (ringC p) := by
  apply Matrix.ext
  intro σ τ
  simp only [submatrix_apply, pairH_apply]
  refine sum_lt_rotate _ _ (fun i j => ?_) (fun i j => ?_)
  · rw [hb i j]
  · exact congrArg (fun A => A σ τ) (translate_bond z p i j)

/-- Reindexing by the rotation decrements the angle by `2π/L` with one wraparound. -/
private lemma angle_translate [NeZero L] (σ : Conf n L) :
    ∑ j, lsmAngle L j * mag n (translate σ j) =
      (∑ j, lsmAngle L j * mag n (σ j)) - 2 * Real.pi / L * (∑ j, mag n (σ j)) +
        2 * Real.pi * mag n (σ 0) := by
  have hzero : ((finRotate L).symm 0).val = L - 1 := by
    cases L with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ m =>
      have h : (finRotate (m + 1)).symm 0 = Fin.last m :=
        (finRotate (m + 1)).symm_apply_eq.mpr finRotate_last.symm
      simp [h]
  let f (k : Fin L) : ℝ := lsmAngle L ((finRotate L).symm k) * mag n (σ k)
  calc
    _ = ∑ k, f (finRotate L k) := by simp only [f, translate_apply, Equiv.symm_apply_apply]
    _ = ∑ k, f k := Equiv.sum_comp (finRotate L) f
    _ = ∑ k, (lsmAngle L k * mag n (σ k) - 2 * Real.pi / L * mag n (σ k) +
        if k = 0 then 2 * Real.pi * mag n (σ 0) else 0) := by
      refine sum_congr rfl fun k _ => ?_
      dsimp only [f, lsmAngle]
      by_cases hk : k = 0
      · subst k
        rw [hzero, Nat.cast_sub (by have := NeZero.pos L; omega)]
        simp
      · rw [coe_finRotate_symm_of_ne_zero hk,
            Nat.cast_sub (by have := Fin.val_ne_zero_iff.mpr hk; omega)]
        simp [hk]
        ring
    _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

/-- For half-odd-integer spin, going around once contributes a minus sign. -/
private lemma exp_wrap (hn : Odd n) (k : Fin (n + 1)) :
    Complex.exp (I * ((2 * Real.pi * mag n k : ℝ) : ℂ)) = -1 := by
  obtain ⟨m, hm⟩ := hn
  have hm' : (n : ℂ) = 2 * (m : ℂ) + 1 := by exact_mod_cast hm
  have h : I * ((2 * Real.pi * mag n k : ℝ) : ℂ) =
      ((m : ℂ) * (2 * Real.pi * I) - (k.val : ℂ) * (2 * Real.pi * I)) + Real.pi * I := by
    unfold mag
    push_cast
    rw [hm']
    ring
  rw [h, Complex.exp_add_pi_mul_I, Complex.exp_sub, Complex.exp_nat_mul_two_pi_mul_I,
    Complex.exp_nat_mul_two_pi_mul_I, div_one]

end SymmAux

/-- Translation preserves ground-state probabilities but negates the LSM twist on
its support. Thus the twisted vector is orthogonal to the ground vector. -/
theorem State.ring_zero {z p : ℕ → ℝ} (hg : State (pairH n (ringC z) (ringC p)) E Δ ψ)
    (hn : Odd n) (hL : 1 ≤ L) : expect ψ (twist n (lsmAngle L)) = 0 := by
  have : NeZero L := NeZero.of_pos hL
  have hs (f : ℕ → ℝ) : Symm (L := L) (ringC f) := fun i j => congrArg f (ringDist_comm i j)
  have hb := bond_symm n (hs z) (hs p)
  rw [expect_twist, ← neg_eq_self, ← sum_neg_distrib]
  refine Fintype.sum_equiv translate _ _ fun σ => ?_
  rw [norm_perm hg translate (translate_H hb) σ]
  by_cases hσ : ψ σ = 0
  · simp [hσ]
  · rw [angle_translate, mag_zero hg (hs p) σ hσ, mul_zero, sub_zero,
      Complex.ofReal_add, mul_add, Complex.exp_add, exp_wrap hn]
    ring

end LSM.Gen
