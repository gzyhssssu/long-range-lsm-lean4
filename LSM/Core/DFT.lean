import Mathlib

/-!
# Fourier pairing of a circulant coefficient with a capped correlation form

For `a : ℕ → ℝ` and a real symmetric `G` on `Fin L` with `0 ≤ cᵀGc ≤ Λ‖c‖²`,
`|∑_{i,j} a_{(j-i) mod L} G_ij| ≤ Λ ∑_n |â_n|`, `â_n = ∑_{r<L} a_r e^{-2πinr/L}`.
(Write `a_r = L⁻¹ ∑_n â_n e^{2πinr/L}`; the plane-wave forms `S_n = ∑ e^{iq_n(j-i)} G_ij`
are `cos`- plus `sin`-quadratic forms, hence in `[0, Λ L]`.)
-/

open Finset Complex

open scoped ComplexConjugate

namespace LSM

/-- Complexification of the bound on the real quadratic form. Symmetry kills the
imaginary part; the real part is the sum of the forms on `re w` and `im w`. -/
private lemma complex_form_le {ι : Type*} [Fintype ι] (G : ι → ι → ℝ)
    (hsymm : ∀ i j, G i j = G j i)
    (hpsd : ∀ c : ι → ℝ, 0 ≤ ∑ k, ∑ l, c k * c l * G k l)
    (Λ : ℝ) (hΛ : ∀ c : ι → ℝ, ∑ k, ∑ l, c k * c l * G k l ≤ Λ * ∑ k, c k ^ 2)
    (w : ι → ℂ) :
    ‖∑ i, ∑ j, conj (w i) * w j * (G i j : ℂ)‖ ≤ Λ * ∑ k, ‖w k‖ ^ 2 := by
  let T := ∑ i, ∑ j, conj (w i) * w j * (G i j : ℂ)
  let Q (c : ι → ℝ) := ∑ i, ∑ j, c i * c j * G i j
  let x (i : ι) := (w i).re
  let y (i : ι) := (w i).im
  have hreal : (T.re : ℂ) = T := Complex.conj_eq_iff_re.mp (by
    simp only [T, map_sum, map_mul, starRingEnd_self_apply, Complex.conj_ofReal]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [hsymm j i, mul_comm (w j)])
  have hsplit : T.re = Q x + Q y := by
    simp [T, Q, x, y, Complex.mul_re, add_mul, sum_add_distrib]
  calc
    ‖T‖ = ‖(T.re : ℂ)‖ := congrArg norm hreal.symm
    _ = Q x + Q y := by
      rw [Complex.norm_real, Real.norm_eq_abs, hsplit, abs_of_nonneg (add_nonneg (hpsd x) (hpsd y))]
    _ ≤ Λ * (∑ k, x k ^ 2) + Λ * (∑ k, y k ^ 2) := add_le_add (hΛ x) (hΛ y)
    _ = Λ * ∑ k, ‖w k‖ ^ 2 := by
      rw [← mul_add, ← sum_add_distrib]
      congr 1
      exact sum_congr rfl fun k _ => by rw [Complex.sq_norm]; simp [x, y, Complex.normSq_apply, sq]

private lemma sum_zmod_val {L : ℕ} [NeZero L] {A : Type*} [AddCommMonoid A] (f : ℕ → A) :
    ∑ r : ZMod L, f r.val = ∑ r ∈ range L, f r := by
  cases L with
  | zero => exact (NeZero.ne (0 : ℕ) rfl).elim
  | succ L => exact Fin.sum_univ_eq_sum_range f _

/-- Express Mathlib's transform on residues using the unreduced integer exponents. -/
private lemma dft_eq_range {L : ℕ} [NeZero L] (a : ℕ → ℝ) (n : ZMod L) :
    ZMod.dft (fun r : ZMod L => (a r.val : ℂ)) n =
      ∑ r ∈ range L, (a r : ℂ) * Complex.exp (-(2 * Real.pi * I * n.val * r / L)) := by
  rw [ZMod.dft_apply, ← sum_zmod_val]
  refine sum_congr rfl fun r _ => ?_
  rw [smul_eq_mul, mul_comm _ (a r.val : ℂ)]
  congr 1
  calc
    ZMod.stdAddChar (-(r * n)) = ZMod.stdAddChar ((-((n.val : ℤ) * r.val) : ℤ) : ZMod L) := by
      simp only [Int.cast_neg, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, mul_comm r n]
    _ = _ := by
      rw [ZMod.stdAddChar_coe]
      push_cast
      congr 1
      ring

private lemma phase_sub {L : ℕ} [NeZero L] (n i j : ZMod L) :
    ZMod.stdAddChar (n * (j - i)) = conj (ZMod.stdAddChar (n * i)) * ZMod.stdAddChar (n * j) := by
  rw [mul_sub, AddChar.map_sub_eq_div, div_eq_mul_inv,
    Complex.inv_eq_conj (z := ZMod.stdAddChar (n * i)) (by simp [ZMod.stdAddChar_apply]), mul_comm]

private lemma fourier_inversion {L : ℕ} [NeZero L] (f : ZMod L → ℂ) (k : ZMod L) :
    f k = (L : ℂ)⁻¹ * ∑ n, ZMod.stdAddChar (n * k) * ZMod.dft f n := by
  simpa only [ZMod.invDFT_apply, smul_eq_mul] using
    (congrFun (ZMod.dft.symm_apply_apply f) k).symm

/-- Expansion of the pairing as a sum over individual frequencies. -/
private lemma pairing_inversion {L : ℕ} [NeZero L] (f : ZMod L → ℂ)
    (G : ZMod L → ZMod L → ℝ) :
    ∑ i, ∑ j, f (j - i) * (G i j : ℂ) = ∑ n, (L : ℂ)⁻¹ * ZMod.dft f n *
      ∑ i, ∑ j, conj (ZMod.stdAddChar (n * i)) * ZMod.stdAddChar (n * j) * (G i j : ℂ) := by
  let z (n i j : ZMod L) := (L : ℂ)⁻¹ * ZMod.dft f n *
    (ZMod.stdAddChar (n * (j - i)) * (G i j : ℂ))
  calc
    _ = ∑ i, ∑ j, ∑ n, z n i j := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [fourier_inversion f (j - i), mul_sum, sum_mul]
      exact sum_congr rfl fun n _ => by dsimp only [z]; ring
    _ = ∑ n, ∑ i, ∑ j, z n i j := by
      conv_rhs => rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_comm
    _ = _ := by simp only [z, mul_sum, phase_sub]

private lemma abs_pairing_zmod {L : ℕ} [NeZero L] (a : ZMod L → ℝ) (G : ZMod L → ZMod L → ℝ)
    (hsymm : ∀ i j, G i j = G j i)
    (hpsd : ∀ c : ZMod L → ℝ, 0 ≤ ∑ k, ∑ l, c k * c l * G k l)
    (Λ : ℝ) (hΛ : ∀ c : ZMod L → ℝ, ∑ k, ∑ l, c k * c l * G k l ≤ Λ * ∑ k, c k ^ 2) :
    |∑ i, ∑ j, a (j - i) * G i j| ≤ Λ * ∑ n, ‖ZMod.dft (fun r => (a r : ℂ)) n‖ := by
  let f (r : ZMod L) : ℂ := a r
  let S (n : ZMod L) := ∑ i, ∑ j,
    conj (ZMod.stdAddChar (n * i)) * ZMod.stdAddChar (n * j) * (G i j : ℂ)
  let P := ∑ i, ∑ j, a (j - i) * G i j
  have hS (n : ZMod L) : ‖S n‖ ≤ Λ * (L : ℝ) := by
    simpa [S, ZMod.stdAddChar_apply] using
      complex_form_le G hsymm hpsd Λ hΛ (fun i => ZMod.stdAddChar (n * i))
  have hP : (P : ℂ) = ∑ n, (L : ℂ)⁻¹ * ZMod.dft f n * S n := by
    simpa only [P, Complex.ofReal_sum, Complex.ofReal_mul, f, S] using pairing_inversion f G
  calc
    |P| = ‖(P : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖∑ n, (L : ℂ)⁻¹ * ZMod.dft f n * S n‖ := congrArg norm hP
    _ ≤ ∑ n, ‖(L : ℂ)⁻¹ * ZMod.dft f n * S n‖ := norm_sum_le _ _
    _ ≤ ∑ n, Λ * ‖ZMod.dft f n‖ := by
      refine sum_le_sum fun n _ => ?_
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
      calc
        _ ≤ (L : ℝ)⁻¹ * ‖ZMod.dft f n‖ * (Λ * L) :=
          mul_le_mul_of_nonneg_left (hS n) (by positivity)
        _ = _ := by
          have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
          field_simp [hL]
    _ = _ := (mul_sum univ _ _).symm

theorem abs_sum_circulant_le {L : ℕ} (a : ℕ → ℝ) (G : Fin L → Fin L → ℝ)
    (hsymm : ∀ i j, G i j = G j i)
    (hpsd : ∀ c : Fin L → ℝ, 0 ≤ ∑ k, ∑ l, c k * c l * G k l)
    (Λ : ℝ) (hΛ : ∀ c : Fin L → ℝ, ∑ k, ∑ l, c k * c l * G k l ≤ Λ * ∑ k, c k ^ 2) :
    |∑ i : Fin L, ∑ j : Fin L, a (j - i).val * G i j| ≤
      Λ * ∑ n ∈ range L,
        ‖∑ r ∈ range L, (a r : ℂ) * Complex.exp (-(2 * Real.pi * I * n * r / L))‖ := by
  cases L with
  | zero => simp
  | succ L =>
    refine (abs_pairing_zmod (L := L + 1) (fun r => a r.val) G hsymm hpsd Λ hΛ).trans_eq ?_
    congr 1
    conv_rhs => rw [← sum_zmod_val (L := L + 1)]
    simp only [dft_eq_range]

end LSM
