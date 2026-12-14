import LSM.Gen.Current

/-!
# Average over independent bipartitions

Toggling either endpoint of an edge gives a bijection on the space of cuts. Averaging
over the four choices of toggles recovers the edge exactly once. This avoids a lower
bound on `L` in the counting argument.
-/

open Matrix Complex Finset LSM.Spec.Gen

namespace LSM.Gen

variable {n L : ℕ}

/-- Keep only directed pairs from the `true` side of the cut to the `false` side. -/
noncomputable def cut (κ : Fin L → Fin L → ℝ) (ε : Fin L → Bool) (i j : Fin L) : ℝ :=
  if ε i = true ∧ ε j = false then κ i j else 0

theorem cut_self (κ : Fin L → Fin L → ℝ) (ε : Fin L → Bool) (i : Fin L) : cut κ ε i i = 0 := by
  cases h : ε i <;> simp [cut, h]

private def toggle (i : Fin L) : Equiv.Perm (Fin L → Bool) :=
  let f (ε : Fin L → Bool) (j : Fin L) := if j = i then !(ε j) else ε j
  Function.Involutive.toPerm f (by intro ε; funext j; by_cases h : j = i <;> simp [f, h])

private theorem toggle_apply (i : Fin L) (ε : Fin L → Bool) (j : Fin L) :
    toggle i ε j = if j = i then !(ε j) else ε j := rfl

private theorem sum_cut (κ : Fin L → Fin L → ℝ) (hκ : ∀ i, κ i i = 0) (i j : Fin L) :
    ∑ ε : Fin L → Bool, cut κ ε i j = 2 ^ L / 4 * κ i j := by
  by_cases h : i = j
  · subst j; simp [cut_self, hκ]
  let f := fun ε => cut κ ε i j
  have he : ∑ ε, (f ε + f (toggle i ε) + f (toggle j ε) +
      f (((toggle j).trans (toggle i)) ε)) = ∑ _ε : Fin L → Bool, κ i j := by
    refine sum_congr rfl fun ε _ => ?_
    cases hi : ε i <;> cases hj : ε j <;>
      simp [f, cut, toggle_apply, h, Ne.symm h, hi, hj]
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, Equiv.sum_comp,
    Equiv.sum_comp, Equiv.sum_comp, sum_const, card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at he
  change ∑ ε, f ε = _
  linarith only [he]

private theorem sum_cut_sq (κ : Fin L → Fin L → ℝ) (hκ : ∀ i, κ i i = 0) :
    ∑ ε : Fin L → Bool, ∑ i, ∑ j, cut κ ε i j ^ 2 = 2 ^ L / 4 * ∑ i, ∑ j, κ i j ^ 2 := by
  rw [sum_comm, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simpa [cut, ite_pow] using sum_cut (fun i j => κ i j ^ 2) (by simp [hκ]) i j

private theorem curr_sum_cut (n : ℕ) (κ : Fin L → Fin L → ℝ) (hκ : ∀ i, κ i i = 0) :
    ∑ ε : Fin L → Bool, curr n (cut κ ε) = ((2 : ℂ) ^ L / 4) • curr n κ := by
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
  push_cast
  rfl

/-- Jensen's inequality and the probability `1/4` of separation. The average costs a
factor of four in the variance bound, including the gain in the squared coefficients. -/
theorem average_current (ψ : Conf n L → ℂ) (κ : Fin L → Fin L → ℝ) (hκ : ∀ i, κ i i = 0)
    (Δ K : ℝ) (hcut : ∀ ε, Δ ^ 2 * vn (dev ψ (curr n (cut κ ε))) ^ 2 ≤
      K / 4 * ∑ i, ∑ j, cut κ ε i j ^ 2) :
    Δ ^ 2 * vn (dev ψ (curr n κ)) ^ 2 ≤ K * ∑ i, ∑ j, κ i j ^ 2 := by
  classical
  let f (ε : Fin L → Bool) := vn (dev ψ (curr n (cut κ ε)))
  have ht := vn_sum_le univ (fun ε => dev ψ (curr n (cut κ ε)))
  rw [← dev_sum, curr_sum_cut n κ hκ, dev_smul, vn_smul, norm_div, norm_pow] at ht
  have ht' : (2 : ℝ) ^ L / 4 * vn (dev ψ (curr n κ)) ≤ ∑ ε, f ε := by
    simpa [f] using ht
  have hcs : (∑ ε, f ε) ^ 2 ≤ (2 : ℝ)^L * ∑ ε, f ε ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := univ) (f := f)
  have hsq := (pow_le_pow_left₀ (mul_nonneg (by positivity) (vn_nonneg _)) ht' 2).trans hcs
  rw [mul_pow] at hsq
  have havg : Δ ^ 2 * ∑ ε, f ε ^ 2 ≤ K / 4 * (2 ^ L / 4 * ∑ i, ∑ j, κ i j ^ 2) := by
    rw [← sum_cut_sq κ hκ, Finset.mul_sum, Finset.mul_sum]
    exact sum_le_sum fun ε _ => hcut ε
  apply le_of_mul_le_mul_left (a := ((2 : ℝ)^L / 4)^2) _ (by positivity)
  calc
    _ = Δ ^ 2 * ((2 ^ L / 4)^2 * vn (dev ψ (curr n κ)) ^ 2) := by ring
    _ ≤ Δ ^ 2 * (2 ^ L * ∑ ε, f ε ^ 2) := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    _ = 2 ^ L * (Δ ^ 2 * ∑ ε, f ε ^ 2) := by ring
    _ ≤ 2 ^ L * (K / 4 * (2 ^ L / 4 * ∑ i, ∑ j, κ i j ^ 2)) :=
      mul_le_mul_of_nonneg_left havg (by positivity)
    _ = _ := by ring

end LSM.Gen
