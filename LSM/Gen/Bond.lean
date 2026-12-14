import LSM.Gen.Fields
import LSM.Gen.Average

/-!
# Current fluctuations: the one-bond estimate

A cut current is quadratic in the commuting operators `P_j = pop n ε j`. Relative to a
bond `(u,v)` it is `A + P_u F_u + P_v F_v + k P_u P_v`, where `A`, `F_u` and `F_v`
are supported off the bond. Expand the double commutator, then use Cauchy–Schwarz
on the two field vectors and the operator norm on the local factors.
-/

open LSM.Spec.Gen Matrix Complex Finset
open scoped Matrix.Norms.L2Operator

namespace LSM.Gen

variable {n L : ℕ}

/-- Coefficients of the field at `u` from sites outside the bond `(u,v)`. -/
noncomputable def fld (κ : Fin L → Fin L → ℝ) (ε : Fin L → Bool) (u v j : Fin L) : ℝ :=
  if j = u ∨ j = v then 0 else cut κ ε u j + cut κ ε j u

private lemma curr_cut_eq_pop (n : ℕ) (κ : Fin L → Fin L → ℝ) (ε : Fin L → Bool) :
    curr n (cut κ ε) = ∑ i, ∑ j, (cut κ ε i j : ℂ) • (pop n ε i * pop n ε j) := by
  unfold curr
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  cases hi : ε i <;> cases hj : ε j <;> simp [cut, pop, hi, hj]

/-- Double rotation by `A + ∑ a, l a * f a` when `A` and the `f a` commute with
all the local operators and each other. -/
private lemma turn2_expand (h A : Op n L) (l f : Fin 3 → Op n L) (hAh : Commute A h)
    (hAl : ∀ a, Commute A (l a)) (hAf : ∀ a, Commute A (f a)) (hfh : ∀ a, Commute (f a) h)
    (hfl : ∀ a b, Commute (f a) (l b)) (hff : ∀ a b, Commute (f a) (f b)) :
    turn (A + ∑ a, l a * f a) (turn (A + ∑ a, l a * f a) h) =
      ∑ a, ∑ b, turn (l a) (turn (l b) h) * f a * f b := by
  let T := A + ∑ a, l a * f a
  change turn T (turn T h) = _
  have hzero {X Y : Op n L} (hc : Commute X Y) : turn X Y = 0 := by
    simp [turn_apply, hc.eq]
  have firstTurn (Y : Op n L) (hAY : Commute A Y) (hfY : ∀ a, Commute (f a) Y) :
      turn T Y = ∑ a, turn (l a) Y * f a := by
    simp only [T, map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply, hzero hAY, zero_add]
    refine sum_congr rfl fun a _ => ?_
    simp only [turn_apply, smul_mul_assoc, sub_mul, mul_assoc, (hfY a).eq]
  have hfb (b : Fin 3) : turn T (f b) = 0 := by
    rw [firstTurn (f b) (hAf b) (fun a => hff a b)]
    have hz (a : Fin 3) := hzero ((hfl b a).symm)
    simp [hz]
  rw [firstTurn h hAh hfh, map_sum, Finset.sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [turn_mul, hfb, mul_zero, add_zero,
    firstTurn _ (commute_turn (hAl b) hAh) (fun a => commute_turn (hfl a b) (hfh a)),
    Finset.sum_mul]

private noncomputable def bondOutside (u v : Fin L) := (univ.erase u).erase v

private lemma bond_split {G : Type*} [AddCommMonoid G] {u v : Fin L} (huv : u ≠ v)
    (g : Fin L → G) : ∑ i, g i = (∑ i ∈ bondOutside u v, g i) + g v + g u := by
  rw [bondOutside, Finset.sum_erase_add _ _ (by simp [huv.symm]),
    Finset.sum_erase_add _ _ (mem_univ _)]

private lemma bond_out {u v j : Fin L} (hj : j ∈ bondOutside u v) : j ≠ u ∧ j ≠ v :=
  ⟨(mem_erase.mp (mem_erase.mp hj).2).1, (mem_erase.mp hj).1⟩

private noncomputable def bondL (n : ℕ) (ε : Fin L → Bool) (u v : Fin L) : Fin 3 → Op n L :=
  ![pop n ε u, pop n ε v, pop n ε u * pop n ε v]

private noncomputable def bondF (n : ℕ) (κ : Fin L → Fin L → ℝ) (ε : Fin L → Bool)
    (u v : Fin L) : Fin 3 → Op n L :=
  ![pfield n ε (fld κ ε u v), pfield n ε (fld κ ε v u), ((cut κ ε u v + cut κ ε v u : ℝ) : ℂ) • 1]

private noncomputable def bondA (n : ℕ) (κ : Fin L → Fin L → ℝ) (ε : Fin L → Bool)
    (u v : Fin L) : Op n L :=
  ∑ i ∈ bondOutside u v, ∑ j ∈ bondOutside u v, (cut κ ε i j : ℂ) • (pop n ε i * pop n ε j)

private lemma bond_decomp (n : ℕ) (κ : Fin L → Fin L → ℝ) (ε : Fin L → Bool) {u v : Fin L}
    (huv : u ≠ v) :
    curr n (cut κ ε) = bondA n κ ε u v + ∑ a, bondL n ε u v a * bondF n κ ε u v a := by
  let m (i j : Fin L) := (cut κ ε i j : ℂ) • (pop n ε i * pop n ε j)
  have diag (i : Fin L) : m i i = 0 := by simp [m, cut_self]
  have pf (p q : Fin L) (hpq : p ≠ q) :
      pop n ε p * pfield n ε (fld κ ε p q) =
        (∑ j ∈ bondOutside p q, m p j) + ∑ j ∈ bondOutside p q, m j p := by
    unfold pfield
    rw [Matrix.mul_sum, bond_split hpq, ← Finset.sum_add_distrib]
    simp only [fld, true_or, or_true, ite_true, ofReal_zero, zero_smul, mul_zero, add_zero]
    refine sum_congr rfl fun j hj => ?_
    simp only [(bond_out hj).1, (bond_out hj).2, or_self, ite_false, ofReal_add,
      mul_add, mul_smul_comm, add_smul, m]
    rw [(pop_commute n ε j p).eq]
  have hpair : pop n ε u * pop n ε v * (((cut κ ε u v + cut κ ε v u : ℝ) : ℂ) • 1) =
      m u v + m v u := by
    simp only [mul_add, mul_smul_comm, mul_one, ofReal_add, add_smul, m]
    rw [(pop_commute n ε v u).eq]
  have hout : bondOutside v u = bondOutside u v := Finset.erase_right_comm
  rw [curr_cut_eq_pop]
  change (∑ i, ∑ j, m i j) = _
  rw [bond_split huv (fun i => ∑ j, m i j)]
  simp_rw [bond_split huv (m _)]
  rw [Fin.sum_univ_three]
  change _ = (∑ i ∈ bondOutside u v, ∑ j ∈ bondOutside u v, m i j) +
    (pop n ε u * pfield n ε (fld κ ε u v) + pop n ε v * pfield n ε (fld κ ε v u) +
      pop n ε u * pop n ε v * (((cut κ ε u v + cut κ ε v u : ℝ) : ℂ) • 1))
  rw [pf u v huv, pf v u huv.symm, hout, hpair]
  simp only [Finset.sum_add_distrib, diag, add_zero]
  abel

private lemma bond_commF (κ : Fin L → Fin L → ℝ) (ε : Fin L → Bool) (u v : Fin L) {X : Op n L}
    (hc : ∀ j, j ≠ u → j ≠ v → Commute X (pop n ε j)) (a : Fin 3) :
    Commute X (bondF n κ ε u v a) := by
  have hp (p q : Fin L) (h : ∀ j, j ≠ p → j ≠ q → Commute X (pop n ε j)) :
      Commute X (pfield n ε (fld κ ε p q)) := by
    apply Commute.sum_right
    intro j _
    by_cases hj : j = p ∨ j = q
    · simp [fld, hj, Commute.zero_right]
    · exact (h j (mt Or.inl hj) (mt Or.inr hj)).smul_right _
  fin_cases a
  · exact hp u v hc
  · exact hp v u (fun j hjv hju => hc j hju hjv)
  · exact (Commute.one_right X).smul_right _

private lemma bond_commA (κ : Fin L → Fin L → ℝ) (ε : Fin L → Bool) (u v : Fin L) {X : Op n L}
    (hc : ∀ j, j ≠ u → j ≠ v → Commute X (pop n ε j)) : Commute X (bondA n κ ε u v) := by
  exact Commute.sum_right _ _ _ fun i hi => Commute.sum_right _ _ _ fun j hj =>
    ((hc i (bond_out hi).1 (bond_out hi).2).mul_right
      (hc j (bond_out hj).1 (bond_out hj).2)).smul_right _

private lemma bond_commL (n : ℕ) (ε : Fin L → Bool) (u v j : Fin L) (a : Fin 3) :
    Commute (bondL n ε u v a) (pop n ε j) := by
  fin_cases a
  · exact pop_commute _ _ _ _
  · exact pop_commute _ _ _ _
  · exact (pop_commute n ε u j).mul_left (pop_commute n ε v j)

private lemma bond_sum_norm (ψ : Conf n L → ℂ) (h : Op n L) (l f : Fin 3 → Op n L)
    (hfh : ∀ a, Commute (f a) h) (hfl : ∀ a b, Commute (f a) (l b))
    (hherm : ∀ a, (f a).IsHermitian) :
    ‖ev ψ (∑ a, ∑ b, turn (l a) (turn (l b) h) * f a * f b)‖ ≤
      4 * ‖h‖ * (∑ a, ‖l a‖ * vn (f a *ᵥ ψ)) ^ 2 := by
  simp only [map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a, ∑ b, 4 * ‖h‖ * (‖l a‖ * vn (f a *ᵥ ψ)) * (‖l b‖ * vn (f b *ᵥ ψ)) := by
      apply sum_le_sum; intro a _
      refine (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
      let X := turn (l a) (turn (l b) h)
      have hc : Commute (f a) X := commute_turn (hfl _ _) (commute_turn (hfl _ _) (hfh _))
      change ‖ip ψ ((X * f a * f b) *ᵥ ψ)‖ ≤ _
      rw [← hc.eq, mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, ip_mulVec_of_hermitian (hherm a)]
      refine (norm_ip_mulVec_le' _ _ _).trans ?_
      calc
        _ ≤ (2 * ‖l a‖ * (2 * ‖l b‖ * ‖h‖)) * vn (f a *ᵥ ψ) * vn (f b *ᵥ ψ) := by
          gcongr
          · exact vn_nonneg _
          · exact vn_nonneg _
          · exact (norm_turn _ _).trans (mul_le_mul_of_nonneg_left (norm_turn _ _) (by positivity))
        _ = _ := by ring
    _ = _ := by simp only [sq, ← Finset.mul_sum, ← Finset.sum_mul]; ring

private lemma bond_sq_three (x y z : ℝ) : (x + y + z)^2 ≤ 3 * (x^2 + y^2 + z^2) := by
  linarith only [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z)]

/-- The double commutator of a cut current with one bond, for any spin `S = n/2`. -/
theorem bond_le {ψ : Conf n L → ℂ} (hψ : ip ψ ψ = 1) (κ : Fin L → Fin L → ℝ)
    (ε : Fin L → Bool) {u v : Fin L} (huv : u ≠ v) (h : Op n L)
    (hcomm : ∀ k, k ≠ u → k ≠ v → Commute h (pop n ε k)) :
    ‖ev ψ (turn (curr n (cut κ ε)) (turn (curr n (cut κ ε)) h))‖ ≤
      12 * ‖h‖ * (((n : ℝ)/2)^2 * vn (pfield n ε (fld κ ε u v) *ᵥ ψ) ^ 2 +
        ((n : ℝ)/2)^2 * vn (pfield n ε (fld κ ε v u) *ᵥ ψ) ^ 2 +
        ((n : ℝ)/2)^4 * (cut κ ε u v + cut κ ε v u) ^ 2) := by
  let l := bondL n ε u v
  let f := bondF n κ ε u v
  let A := bondA n κ ε u v
  have hfp (a : Fin 3) (j : Fin L) : Commute (f a) (pop n ε j) :=
    (bond_commF κ ε u v (fun k _ _ => pop_commute n ε j k) a).symm
  have hfl (a b : Fin 3) : Commute (f a) (l b) :=
    (bond_commF κ ε u v (fun j _ _ => bond_commL n ε u v j b) a).symm
  have hfh (a : Fin 3) : Commute (f a) h := (bond_commF κ ε u v hcomm a).symm
  have hherm (a : Fin 3) : (f a).IsHermitian := by
    fin_cases a
    · exact pfield_hermitian _ _ _
    · exact pfield_hermitian _ _ _
    · change (((_ : ℝ) : ℂ) • (1 : Op n L))ᴴ = _
      simp [f, bondF]
  rw [bond_decomp n κ ε huv]
  rw [turn2_expand h A l f (bond_commA κ ε u v hcomm).symm
    (fun a => (bond_commA κ ε u v (fun j _ _ => bond_commL n ε u v j a)).symm)
    (fun a => (bond_commA κ ε u v (fun j _ _ => hfp a j)).symm) hfh hfl
    (fun a b => bond_commF κ ε u v (fun j _ _ => hfp a j) b)]
  refine (bond_sum_norm ψ h l f hfh hfl hherm).trans ?_
  let S := (n : ℝ) / 2
  let x := vn (pfield n ε (fld κ ε u v) *ᵥ ψ)
  let y := vn (pfield n ε (fld κ ε v u) *ᵥ ψ)
  let k := cut κ ε u v + cut κ ε v u
  have hp : vn ψ = 1 := by
    apply (sq_eq_sq₀ (vn_nonneg _) zero_le_one).mp
    rw [vn_sq, hψ, Complex.one_re, one_pow]
  have hk : vn (f 2 *ᵥ ψ) = |k| := by
    change vn (((k : ℂ) • (1 : Op n L)) *ᵥ ψ) = _
    rw [smul_mulVec, one_mulVec, vn_smul, hp, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hl : ‖l 2‖ ≤ S^2 := by
    rw [sq]
    exact (norm_mul_le (pop n ε u) (pop n ε v)).trans
      (mul_le_mul (norm_pop_le n ε u) (norm_pop_le n ε v) (norm_nonneg _) (by positivity))
  have hs : (∑ a, ‖l a‖ * vn (f a *ᵥ ψ)) ≤ S*x + S*y + S^2*|k| := by
    rw [Fin.sum_univ_three, hk]
    change ‖pop n ε u‖ * x + ‖pop n ε v‖ * y + ‖l 2‖ * |k| ≤ _
    exact add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right (norm_pop_le n ε u) (vn_nonneg _))
      (mul_le_mul_of_nonneg_right (norm_pop_le n ε v) (vn_nonneg _)))
      (mul_le_mul_of_nonneg_right hl (abs_nonneg _))
  have hn : 0 ≤ ∑ a, ‖l a‖ * vn (f a *ᵥ ψ) :=
    sum_nonneg fun a _ => mul_nonneg (norm_nonneg _) (vn_nonneg _)
  calc
    _ ≤ 4 * ‖h‖ * (3 * ((S*x)^2 + (S*y)^2 + (S^2*|k|)^2)) :=
      mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hn hs 2).trans (bond_sq_three _ _ _))
        (by positivity)
    _ = _ := by
      change _ = 12 * ‖h‖ * (S^2 * x^2 + S^2 * y^2 + S^4 * k^2)
      simp only [mul_pow, sq_abs]
      ring

end LSM.Gen
