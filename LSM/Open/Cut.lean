import LSM.Open.Current

/-!
# Open problem, averaging over bipartitions

For `ε : Fin L → Bool`, `cut κ ε` keeps the coefficients `κ_ij` with `ε i = true`, `ε j = false`.
Each off-diagonal pair is kept by exactly `2^(L-2)` of the `2^L` bipartitions, so
`∑_ε curr (cut κ ε) = 2^(L-2) curr κ`, and by Cauchy–Schwarz
`‖(1-P) curr κ ψ‖² ≤ 16 · 2^{-L} ∑_ε ‖(1-P) curr (cut κ ε) ψ‖²`.
-/

open Matrix Complex Finset
open LSM.Spec
open scoped Matrix.Norms.L2Operator

namespace LSM

namespace OpenAux

open FSumAux

variable {L : ℕ}

/-- Keep `κ_ij` only for `ε i = true`, `ε j = false`. -/
noncomputable def cut (κ : Fin L → Fin L → ℝ) (ε : Fin L → Bool) (i j : Fin L) : ℝ :=
  if ε i = true ∧ ε j = false then κ i j else 0

theorem cut_self (κ : Fin L → Fin L → ℝ) (ε : Fin L → Bool) (i : Fin L) : cut κ ε i i = 0 := by
  cases h : ε i <;> simp [cut, h]

/-- Exactly `2^(L-2)` bipartitions separate `i ∈ D` from `j ∉ D` when `i ≠ j`. -/
theorem card_sep {i j : Fin L} (hij : i ≠ j) :
    ∑ ε : Fin L → Bool, (if ε i = true ∧ ε j = false then (1 : ℝ) else 0) = 2 ^ (L - 2) := by
  classical
  let d := ((univ : Finset (Fin L)).erase i).erase j
  have hj : j ∈ (univ : Finset (Fin L)).erase i := by simp [hij.symm]
  have split_prod (f : Fin L → ℝ) : ∏ k, f k = ((∏ k ∈ d, f k) * f j) * f i := by
    rw [show d = (univ.erase i).erase j from rfl, prod_erase_mul _ _ hj,
      prod_erase_mul _ _ (mem_univ i)]
  have hd {k} (hk : k ∈ d) : k ≠ i ∧ k ≠ j :=
    ⟨(mem_erase.mp (mem_erase.mp hk).2).1, (mem_erase.mp hk).1⟩
  let g (k : Fin L) (b : Bool) : ℝ := if k = i then (if b then 1 else 0)
    else if k = j then (if b then 0 else 1) else 1
  have hp (ε : Fin L → Bool) : ∏ k, g k (ε k) =
      if ε i = true ∧ ε j = false then 1 else 0 := by
    rw [split_prod, prod_eq_one (fun k hk => by simp [g, (hd hk).1, (hd hk).2])]
    cases ε i <;> cases ε j <;> simp [g, hij.symm]
  simp_rw [← hp]
  rw [← Fintype.prod_sum, split_prod]
  have hrest : ∏ k ∈ d, ∑ b, g k b = ∏ _k ∈ d, (2 : ℝ) := by
    apply prod_congr rfl
    intro k hk
    simp [g, (hd hk).1, (hd hk).2]
  have hcard : d.card = L - 2 := by
    simp only [d, card_erase_of_mem hj, card_erase_of_mem (mem_univ i), card_univ,
      Fintype.card_fin]; omega
  rw [hrest, prod_const, hcard]
  simp [g, hij.symm]

theorem sum_cut (κ : Fin L → Fin L → ℝ) (hκ : ∀ i, κ i i = 0) (i j : Fin L) :
    ∑ ε : Fin L → Bool, cut κ ε i j = 2 ^ (L - 2) * κ i j := by
  by_cases h : i = j
  · subst j
    simp [cut_self, hκ]
  · rw [← card_sep h, sum_mul]
    apply sum_congr rfl
    intro ε _
    by_cases he : ε i = true ∧ ε j = false <;> simp [cut, he]

theorem sum_cut_sq (κ : Fin L → Fin L → ℝ) (hκ : ∀ i, κ i i = 0) :
    ∑ ε : Fin L → Bool, ∑ i, ∑ j, cut κ ε i j ^ 2 = 2 ^ (L - 2) * ∑ i, ∑ j, κ i j ^ 2 := by
  classical
  let κ' (i j : Fin L) := κ i j ^ 2
  have hc (ε i j) : cut κ ε i j ^ 2 = cut κ' ε i j := by
    by_cases h : ε i = true ∧ ε j = false <;> simp [cut, κ', h]
  simp_rw [hc]
  rw [sum_comm]
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  exact sum_cut κ' (fun a => by simp [κ', hκ]) i j

theorem curr_sum_cut (κ : Fin L → Fin L → ℝ) (hκ : ∀ i, κ i i = 0) :
    ∑ ε : Fin L → Bool, curr (cut κ ε) = ((2 : ℂ) ^ (L - 2)) • curr κ := by
  classical
  unfold curr
  rw [sum_comm]
  simp_rw [smul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sum_smul, ← Complex.ofReal_sum, sum_cut κ hκ, smul_smul]
  norm_cast

/-- Jensen over bipartitions. -/
theorem vn_dev_curr_sq_le (ψ : Config L → ℂ) (hL : 2 ≤ L) (κ : Fin L → Fin L → ℝ)
    (hκ : ∀ i, κ i i = 0) :
    vn (dev ψ (curr κ)) ^ 2 ≤
      16 / 2 ^ L * ∑ ε : Fin L → Bool, vn (dev ψ (curr (cut κ ε))) ^ 2 := by
  classical
  let f (ε : Fin L → Bool) := vn (dev ψ (curr (cut κ ε)))
  have ht := vn_sum_le univ (fun ε => dev ψ (curr (cut κ ε)))
  rw [← dev_sum, curr_sum_cut κ hκ, dev_smul, vn_smul, norm_pow] at ht
  have ht' : (2 : ℝ) ^ (L - 2) * vn (dev ψ (curr κ)) ≤ ∑ ε, f ε := by
    simpa [f] using ht
  have hcs : (∑ ε, f ε) ^ 2 ≤ (2 : ℝ)^L * ∑ ε, f ε ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := univ) (f := f)
  have hsq := (pow_le_pow_left₀ (mul_nonneg (by positivity) (vn_nonneg _)) ht' 2).trans hcs
  rw [mul_pow] at hsq
  have hpow : (2 : ℝ)^L = 2^(L-2) * 4 := by
    calc (2 : ℝ)^L = 2^(L-2+2) := by congr 1; omega
         _ = _ := by rw [pow_add]; norm_num
  calc vn (dev ψ (curr κ)) ^ 2 ≤ (2 ^ L * ∑ ε, f ε ^ 2) / ((2 : ℝ)^(L-2))^2 := by
         apply (le_div_iff₀ (by positivity)).2
         simpa [mul_comm] using hsq
       _ = 16 / 2 ^ L * ∑ ε, f ε ^ 2 := by
         rw [hpow]; field_simp; ring

end OpenAux

end LSM
