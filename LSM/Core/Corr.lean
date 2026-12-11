import Mathlib

/-!
# Row bound for a positive semidefinite form with a capped quadratic form

If `G` is real symmetric with `0 ≤ cᵀ G c ≤ Λ ‖c‖²` for all real `c`, then every row satisfies
`∑_l G_il² ≤ Λ G_ii` (Cauchy–Schwarz for the form, applied to `c = G_i·`).
-/

open Finset

namespace LSM

namespace CorrAux

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem quad_shift (G : n → n → ℝ) (hsymm : ∀ i j, G i j = G j i) (i : n) (t : ℝ) :
    ∑ k, ∑ l, (G i k - t * (if k = i then 1 else 0)) * (G i l - t * (if l = i then 1 else 0)) *
        G k l =
      G i i * (t * t) + (-2 * ∑ l, G i l ^ 2) * t + ∑ k, ∑ l, G i k * G i l * G k l := by
  have e1 : ∀ k l, (G i k - t * (if k = i then 1 else 0)) * (G i l - t * (if l = i then 1 else 0)) *
      G k l = G i k * G i l * G k l - t * ((if k = i then 1 else 0) * (G i l * G k l))
        - t * ((if l = i then 1 else 0) * (G i k * G k l))
        + t * t * ((if k = i then 1 else 0) * ((if l = i then 1 else 0) * G k l)) := by
    intro k l; ring
  have hlin : ∀ (A B C D : n → n → ℝ), ∑ k, ∑ l, (A k l - t * B k l - t * C k l + t * t * D k l) =
      ∑ k, ∑ l, A k l - t * ∑ k, ∑ l, B k l - t * ∑ k, ∑ l, C k l + t * t * ∑ k, ∑ l, D k l := by
    intro A B C D; simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  simp only [e1]
  rw [hlin (fun k l => G i k * G i l * G k l) (fun k l => (if k = i then 1 else 0) * (G i l * G k l))
    (fun k l => (if l = i then 1 else 0) * (G i k * G k l))
    (fun k l => (if k = i then 1 else 0) * ((if l = i then 1 else 0) * G k l))]
  have h2 : ∑ k, ∑ l, (if k = i then (1 : ℝ) else 0) * (G i l * G k l) = ∑ l, G i l ^ 2 := by
    rw [Fintype.sum_eq_single i (fun k hk => by simp [hk])]
    simp only [ite_true, one_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  have h3 : ∑ k, ∑ l, (if l = i then (1 : ℝ) else 0) * (G i k * G k l) = ∑ l, G i l ^ 2 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_eq_single i (fun l hl => by simp [hl])]
    simp only [ite_true, one_mul]
    rw [hsymm k i]; ring
  have h4 : ∑ k, ∑ l, (if k = i then (1 : ℝ) else 0) * ((if l = i then (1 : ℝ) else 0) * G k l) =
      G i i := by
    rw [Fintype.sum_eq_single i (fun k hk => by simp [hk])]
    rw [Fintype.sum_eq_single i (fun l hl => by simp [hl])]
    simp
  rw [h2, h3, h4]; ring

theorem quad_single (G : n → n → ℝ) (i : n) :
    ∑ k, ∑ l, (if k = i then (1 : ℝ) else 0) * (if l = i then (1 : ℝ) else 0) * G k l = G i i := by
  rw [Fintype.sum_eq_single i (fun k hk => by simp [hk])]
  rw [Fintype.sum_eq_single i (fun l hl => by simp [hl])]
  simp

end CorrAux

theorem row_sq_le {n : Type*} [Fintype n] [DecidableEq n] (G : n → n → ℝ)
    (hsymm : ∀ i j, G i j = G j i)
    (hpsd : ∀ c : n → ℝ, 0 ≤ ∑ k, ∑ l, c k * c l * G k l)
    (Λ : ℝ) (hΛ : ∀ c : n → ℝ, ∑ k, ∑ l, c k * c l * G k l ≤ Λ * ∑ k, c k ^ 2) (i : n) :
    ∑ l, G i l ^ 2 ≤ Λ * G i i := by
  set S := ∑ l, G i l ^ 2 with hS
  set Q := ∑ k, ∑ l, G i k * G i l * G k l with hQ
  have hdisc : discrim (G i i) (-2 * S) Q ≤ 0 := by
    apply discrim_le_zero
    intro t
    rw [← CorrAux.quad_shift G hsymm i t]
    exact hpsd _
  have hGii : 0 ≤ G i i := by
    have := hpsd (fun k => if k = i then 1 else 0)
    rwa [CorrAux.quad_single] at this
  have hΛG : G i i ≤ Λ := by
    have := hΛ (fun k => if k = i then 1 else 0)
    rw [CorrAux.quad_single] at this
    simpa using this
  have hQS : Q ≤ Λ * S := hΛ (fun k => G i k)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun l _ => sq_nonneg _
  unfold discrim at hdisc
  have h1 : S ^ 2 ≤ G i i * Q := by nlinarith
  have h2 : S ^ 2 ≤ (Λ * G i i) * S := by nlinarith
  have hΛG0 : 0 ≤ Λ * G i i := mul_nonneg (le_trans hGii hΛG) hGii
  by_contra hcon
  push Not at hcon
  have hSpos : 0 < S := lt_of_le_of_lt hΛG0 hcon
  nlinarith [mul_lt_mul_of_pos_right hcon hSpos]
end LSM
