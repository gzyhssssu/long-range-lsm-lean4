import LSM.Open.BondAlg

/-!
# Open problem, the bond estimate for a cut current

For a bipartition `ε`, `curr (cut κ ε) = ∑_{i,j} cut_ij P_i P_j` with pairwise commuting `P_k = pop ε k`.
Relative to a bond `(u,v)` write `T = A + P_u F_u + P_v F_v + k P_u P_v` with `A, F_u, F_v` built from
`P_j`, `j ∉ {u,v}` (`fld`), and `k = cut_uv + cut_vu`. Then
`[T,[h,T]] = ∑_{a,b} [L_a,[h,L_b]] F_a F_b` (`turn2_expand`), and Cauchy–Schwarz with the operator norm
gives `bond_le`. Summing over bonds with the linear-field bound gives `GroundData.turn_curr_cut_le`.
-/

open Matrix Complex Finset
open LSM.Spec
open scoped Matrix.Norms.L2Operator

namespace LSM

namespace OpenAux

open FSumAux

variable {L : ℕ}

/-- Field coefficients seen by site `u` across the bond `(u,v)`. -/
noncomputable def fld (κ : Fin L → Fin L → ℝ) (ε : Fin L → Bool) (u v j : Fin L) : ℝ :=
  if j = u ∨ j = v then 0 else cut κ ε u j + cut κ ε j u

private noncomputable def bondOutside (u v : Fin L) := (univ.erase u).erase v

private lemma bond_split {G : Type*} [AddCommMonoid G] {u v : Fin L} (huv : u ≠ v)
    (g : Fin L → G) : ∑ i, g i = (∑ i ∈ bondOutside u v, g i) + g v + g u := by
  rw [bondOutside, Finset.sum_erase_add _ _ (by simp [Ne.symm huv]), Finset.sum_erase_add _ _ (mem_univ _)]

private lemma bond_out {u v j : Fin L} (hj : j ∈ bondOutside u v) : j ≠ u ∧ j ≠ v :=
  ⟨(mem_erase.mp (mem_erase.mp hj).2).1, (mem_erase.mp hj).1⟩

private noncomputable def bondL (ε : Fin L → Bool) (u v : Fin L) : Fin 3 → Op L :=
  ![pop ε u, pop ε v, pop ε u * pop ε v]

private noncomputable def bondF (κ : Fin L → Fin L → ℝ) (ε : Fin L → Bool) (u v : Fin L) : Fin 3 → Op L :=
  ![pfield ε (fld κ ε u v), pfield ε (fld κ ε v u), ((cut κ ε u v + cut κ ε v u : ℝ) : ℂ) • 1]

private noncomputable def bondA (κ : Fin L → Fin L → ℝ) (ε : Fin L → Bool) (u v : Fin L) : Op L :=
  ∑ i ∈ bondOutside u v, ∑ j ∈ bondOutside u v, (cut κ ε i j : ℂ) • (pop ε i * pop ε j)

private lemma bond_decomp (κ : Fin L → Fin L → ℝ) (ε : Fin L → Bool) {u v : Fin L} (huv : u ≠ v) :
    curr (cut κ ε) = bondA κ ε u v + ∑ a, bondL ε u v a * bondF κ ε u v a := by
  let m (i j : Fin L) := (cut κ ε i j : ℂ) • (pop ε i * pop ε j)
  have diag (i : Fin L) : m i i = 0 := by simp [m, cut_self]
  have pf (p q : Fin L) (he : (p = u ∧ q = v) ∨ (p = v ∧ q = u)) :
      pop ε p * pfield ε (fld κ ε p q) =
        (∑ j ∈ bondOutside u v, m p j) + ∑ j ∈ bondOutside u v, m j p := by
    unfold pfield
    rw [Matrix.mul_sum, bond_split huv, ← Finset.sum_add_distrib]
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp only [fld, true_or, or_true, ite_true, ofReal_zero, zero_smul, mul_zero, add_zero] <;>
      apply sum_congr rfl <;> intro j hj <;>
      simp only [(bond_out hj).1, (bond_out hj).2, or_self, ite_false, ofReal_add, mul_add, mul_smul_comm, add_smul, m] <;>
      rw [(pop_commute ε j p).eq]
  have hpair : pop ε u * pop ε v * (((cut κ ε u v + cut κ ε v u : ℝ) : ℂ) • 1) = m u v + m v u := by
    simp only [mul_add, mul_smul_comm, mul_one, ofReal_add, add_smul, m]
    rw [(pop_commute ε v u).eq]
  rw [curr_cut_eq_pop]
  change (∑ i, ∑ j, m i j) = _
  rw [bond_split huv (fun i => ∑ j, m i j)]
  simp_rw [bond_split huv (m _)]
  rw [Fin.sum_univ_three]
  change _ = (∑ i ∈ bondOutside u v, ∑ j ∈ bondOutside u v, m i j) +
    (pop ε u * pfield ε (fld κ ε u v) + pop ε v * pfield ε (fld κ ε v u) +
      pop ε u * pop ε v * (((cut κ ε u v + cut κ ε v u : ℝ) : ℂ) • 1))
  rw [pf u v (.inl ⟨rfl,rfl⟩), pf v u (.inr ⟨rfl,rfl⟩), hpair]
  simp only [Finset.sum_add_distrib, diag, add_zero]
  abel

private lemma bond_commF (κ : Fin L → Fin L → ℝ) (ε : Fin L → Bool) (u v : Fin L) {X : Op L}
    (hc : ∀ j, j ≠ u → j ≠ v → Commute X (pop ε j)) (a : Fin 3) : Commute X (bondF κ ε u v a) := by
  have hp (p q : Fin L) (he : (p = u ∧ q = v) ∨ (p = v ∧ q = u)) : Commute X (pfield ε (fld κ ε p q)) := by
    apply Commute.sum_right
    intro j _
    by_cases hj : j = p ∨ j = q
    · simp [fld, hj, Commute.zero_right]
    · exact (hc j (by rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> tauto) (by rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> tauto)).smul_right _
  fin_cases a
  · exact hp u v (Or.inl ⟨rfl,rfl⟩)
  · exact hp v u (Or.inr ⟨rfl,rfl⟩)
  · exact (Commute.one_right X).smul_right _

private lemma bond_commA (κ : Fin L → Fin L → ℝ) (ε : Fin L → Bool) (u v : Fin L) {X : Op L}
    (hc : ∀ j, j ≠ u → j ≠ v → Commute X (pop ε j)) : Commute X (bondA κ ε u v) := by
  exact Commute.sum_right _ _ _ fun i hi => Commute.sum_right _ _ _ fun j hj =>
    ((hc i (bond_out hi).1 (bond_out hi).2).mul_right (hc j (bond_out hj).1 (bond_out hj).2)).smul_right _

private lemma bond_commL (ε : Fin L → Bool) (u v j : Fin L) (a : Fin 3) : Commute (bondL ε u v a) (pop ε j) := by
  fin_cases a
  · exact pop_commute _ _ _
  · exact pop_commute _ _ _
  · exact (pop_commute ε u j).mul_left (pop_commute ε v j)

private lemma bond_norm_turn (A B : Op L) : ‖turn A B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  rw [turn_apply, norm_smul, Complex.norm_I, one_mul]
  exact (norm_sub_le _ _).trans (by linarith [norm_mul_le A B, norm_mul_le B A])

private lemma bond_commTurn {X A B : Op L} (hA : Commute X A) (hB : Commute X B) : Commute X (turn A B) := by
  rw [turn_apply]
  exact ((hA.mul_right hB).sub_right (hB.mul_right hA)).smul_right I

private lemma bond_sum_norm (ψ : Config L → ℂ) (h : Op L) (l f : Fin 3 → Op L)
    (hfh : ∀ a, Commute (f a) h) (hfl : ∀ a b, Commute (f a) (l b)) (hherm : ∀ a, (f a).IsHermitian) :
    ‖ev ψ (∑ a, ∑ b, turn (l a) (turn (l b) h) * f a * f b)‖ ≤
      4 * ‖h‖ * (∑ a, ‖l a‖ * vn (f a *ᵥ ψ)) ^ 2 := by
  simp only [map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a, ∑ b, 4 * ‖h‖ * (‖l a‖ * vn (f a *ᵥ ψ)) * (‖l b‖ * vn (f b *ᵥ ψ)) := by
      apply sum_le_sum; intro a _
      refine (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
      let X := turn (l a) (turn (l b) h)
      have hc : Commute (f a) X := bond_commTurn (hfl _ _) (bond_commTurn (hfl _ _) (hfh _))
      change ‖ip ψ ((X * f a * f b) *ᵥ ψ)‖ ≤ _
      rw [← hc.eq, mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, ip_mulVec_of_hermitian (hherm a)]
      refine (norm_ip_mulVec_le' _ _ _).trans ?_
      calc
        _ ≤ (2 * ‖l a‖ * (2 * ‖l b‖ * ‖h‖)) * vn (f a *ᵥ ψ) * vn (f b *ᵥ ψ) := by
          gcongr
          · exact vn_nonneg _
          · exact vn_nonneg _
          · exact (bond_norm_turn _ _).trans (mul_le_mul_of_nonneg_left (bond_norm_turn _ _) (by positivity))
        _ = _ := by ring
    _ = _ := by simp only [sq, ← Finset.mul_sum, ← Finset.sum_mul]; ring

theorem bond_le {ψ : Config L → ℂ} (hψ : ip ψ ψ = 1) (κ : Fin L → Fin L → ℝ)
    (ε : Fin L → Bool) {u v : Fin L} (huv : u ≠ v) (h : Op L)
    (hcomm : ∀ k, k ≠ u → k ≠ v → Commute h (pop ε k)) :
    ‖ev ψ (turn (curr (cut κ ε)) (turn (curr (cut κ ε)) h))‖ ≤
      3 * ‖h‖ * (vn (pfield ε (fld κ ε u v) *ᵥ ψ) ^ 2 + vn (pfield ε (fld κ ε v u) *ᵥ ψ) ^ 2 +
        (cut κ ε u v + cut κ ε v u) ^ 2 / 4) := by
  let l := bondL ε u v
  let f := bondF κ ε u v
  let A := bondA κ ε u v
  have hfp (a : Fin 3) (j : Fin L) : Commute (f a) (pop ε j) :=
    (bond_commF κ ε u v (fun k _ _ => pop_commute ε j k) a).symm
  have hfl (a b : Fin 3) : Commute (f a) (l b) :=
    (bond_commF κ ε u v (fun j _ _ => bond_commL ε u v j b) a).symm
  have hfh (a : Fin 3) : Commute (f a) h := (bond_commF κ ε u v hcomm a).symm
  have hherm (a : Fin 3) : (f a).IsHermitian := by
    fin_cases a
    · exact pfield_hermitian _ _
    · exact pfield_hermitian _ _
    · change (((_ : ℝ) : ℂ) • (1 : Op L))ᴴ = _
      simp [f, bondF]
  rw [bond_decomp κ ε huv]
  rw [turn2_expand h A l f (bond_commA κ ε u v hcomm).symm
    (fun a => (bond_commA κ ε u v (fun j _ _ => bond_commL ε u v j a)).symm)
    (fun a => (bond_commA κ ε u v (fun j _ _ => hfp a j)).symm) hfh hfl
    (fun a b => bond_commF κ ε u v (fun j _ _ => hfp a j) b)]
  refine (bond_sum_norm ψ h l f hfh hfl hherm).trans ?_
  let x := vn (pfield ε (fld κ ε u v) *ᵥ ψ)
  let y := vn (pfield ε (fld κ ε v u) *ᵥ ψ)
  let k := cut κ ε u v + cut κ ε v u
  have hp : vn ψ = 1 := by
    have he := vn_sq ψ
    rw [hψ, Complex.one_re] at he
    nlinarith [vn_nonneg ψ]
  have hk : vn (f 2 *ᵥ ψ) = |k| := by
    change vn (((k : ℂ) • (1 : Op L)) *ᵥ ψ) = _
    rw [smul_mulVec, one_mulVec, vn_smul, hp, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hl : ‖l 2‖ ≤ 1/4 := (norm_mul_le (pop ε u) (pop ε v)).trans (by
    calc
      _ ≤ (1/2:ℝ) * (1/2) := mul_le_mul (norm_pop_le _ _) (norm_pop_le _ _) (norm_nonneg _) (by norm_num)
      _ = _ := by norm_num)
  have hs : (∑ a, ‖l a‖ * vn (f a *ᵥ ψ)) ≤ x/2 + y/2 + |k|/4 := by
    rw [Fin.sum_univ_three, hk]
    change ‖pop ε u‖ * x + ‖pop ε v‖ * y + ‖l 2‖ * |k| ≤ _
    linarith [mul_le_mul_of_nonneg_right (norm_pop_le ε u) (vn_nonneg (pfield ε (fld κ ε u v) *ᵥ ψ)),
      mul_le_mul_of_nonneg_right (norm_pop_le ε v) (vn_nonneg (pfield ε (fld κ ε v u) *ᵥ ψ)),
      mul_le_mul_of_nonneg_right hl (abs_nonneg k)]
  have hn : 0 ≤ ∑ a, ‖l a‖ * vn (f a *ᵥ ψ) := sum_nonneg fun a _ => mul_nonneg (norm_nonneg _) (vn_nonneg _)
  have hc : 4 * (x/2 + y/2 + |k|/4)^2 ≤ 3 * (x^2 + y^2 + k^2/4) := by
    nlinarith [sq_nonneg (x-y), sq_nonneg (x-|k|/2), sq_nonneg (y-|k|/2), sq_abs k]
  calc
    _ ≤ 4 * ‖h‖ * (x/2 + y/2 + |k|/4)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hs 2) (by positivity)
    _ ≤ _ := by simpa only [x, y, k, mul_assoc, mul_left_comm, mul_comm] using mul_le_mul_of_nonneg_left hc (norm_nonneg h)

end OpenAux

open OpenAux FSumAux

variable {M : ℕ} {α C : ℝ} {Jz Jp : ℕ → ℝ} {E₀ Δ : ℝ} {ψ : Config (2 * M) → ℂ}

private lemma bond_ordered_weight {L : ℕ} {α : ℝ} (hα : 1 < α) (r : Fin L → ℝ) (hr : ∀ i, 0 ≤ r i) :
    (∑ i, ∑ j, if i < j then weight α i j * (r i + r j) else 0) ≤ 2 * zeta α * ∑ i, r i := by
  let g (i j : Fin L) := if i < j then weight α i j * r j else 0
  have es (i j : Fin L) : (if i < j then weight α i j * (r i + r j) else 0) =
      (if i < j then weight α i j * r i else 0) + g i j := by split_ifs with hij <;> simp [g, hij, mul_add]
  simp only [es, sum_add_distrib]
  rw [sum_comm (f := g), ← sum_add_distrib, Finset.mul_sum]
  apply sum_le_sum; intro i _
  rw [← sum_add_distrib]
  calc
    _ = ∑ j, weight α i j * r i := by
      apply sum_congr rfl; intro j _
      rcases lt_trichotomy i j with hij | rfl | hij
      · simp [g, hij, hij.not_gt]
      · simp [g, weight]
      · simp [g, hij, hij.not_gt, weight_comm α j i]
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (weight_row hα i) (hr _)

/-- `⟨[T,[H,T]]⟩ ≤ 6 J (1 + 4J/Δ) ∑ cut²` for a cut current, `J = C ζ(α)`. -/
theorem GroundData.turn_curr_cut_le (hα : 1 < α) (hC : 0 < C) (hJ : InClass α C Jz Jp)
    (hg : GroundData (2 * M) Jz Jp E₀ Δ ψ) (κ : Fin (2 * M) → Fin (2 * M) → ℝ)
    (ε : Fin (2 * M) → Bool) :
    (ev ψ (turn (curr (cut κ ε)) (turn (curr (cut κ ε)) (exchangeH (2 * M) Jz Jp)))).re ≤
      6 * (C * zeta α) * (1 + 4 * (C * zeta α) / Δ) * ∑ i, ∑ j, cut κ ε i j ^ 2 := by
  classical
  let J := C * zeta α
  let r (u : Fin (2*M)) := ∑ j, (cut κ ε u j ^ 2 + cut κ ε j u ^ 2)
  have hr (u) : 0 ≤ r u := sum_nonneg fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hJ0 : 0 < J := mul_pos hC (zeta_pos hα)
  have hD := hg.pos
  let d := 1 + 4*J/Δ
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hf (u v) : vn (pfield ε (fld κ ε u v) *ᵥ ψ)^2 ≤ (4*J/Δ) * r u := by
    refine (hg.vn_pfield_sq_le hα hC hJ ε _).trans ?_
    have he : ∑ j, fld κ ε u v j ^ 2 ≤ 2 * r u := by
      dsimp only [r]; rw [Finset.mul_sum]
      apply sum_le_sum; intro j _
      unfold fld; split_ifs
      · simp only [zero_pow (by decide : 2 ≠ 0)]; positivity
      · nlinarith [sq_nonneg (cut κ ε u j - cut κ ε j u)]
    calc
      _ ≤ 2 * (J / Δ) * (2 * r u) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by ring
  have hk (u v) : (cut κ ε u v + cut κ ε v u)^2 / 4 ≤ r u + r v := by
    have he : (cut κ ε u v ^ 2 + cut κ ε v u ^ 2) ≤ r u :=
      single_le_sum (f := fun j => cut κ ε u j ^ 2 + cut κ ε j u ^ 2) (fun j _ => by positivity) (mem_univ v)
    nlinarith [sq_nonneg (cut κ ε u v - cut κ ε v u), hr u, hr v]
  have hs (u v) : vn (pfield ε (fld κ ε u v) *ᵥ ψ)^2 + vn (pfield ε (fld κ ε v u) *ᵥ ψ)^2 +
      (cut κ ε u v + cut κ ε v u)^2 / 4 ≤ d * (r u + r v) := by
    unfold d; linarith only [hf u v, hf v u, hk u v]
  have hnorm {u v : Fin (2*M)} (huv : u < v) : ‖bondOp Jz Jp u v‖ ≤ C/2 * weight α u v := by
    have he := hJ (ringDist u v) (one_le_ringDist huv.ne)
    rw [weight, ite_eq_right huv.ne]
    linarith [norm_bondOp_le Jz Jp u v]
  have es : ∑ u, r u = 2 * ∑ i, ∑ j, cut κ ε i j ^ 2 := by
    unfold r
    simp only [sum_add_distrib]; rw [sum_comm (f := fun i j => cut κ ε j i ^ 2)]; ring
  rw [exchangeH_eq_sum_bondOp]
  simp only [map_sum, Complex.re_sum]
  calc
    _ ≤ (3 * (C/2) * d) * ∑ u, ∑ v, if u < v then weight α u v * (r u + r v) else 0 := by
      simp only [Finset.mul_sum]
      apply sum_le_sum; intro u _; apply sum_le_sum; intro v _
      split_ifs with huv
      · refine (Complex.re_le_norm _).trans ((bond_le hg.norm κ ε huv.ne _ (fun k hu hv => bondOp_commute_pop _ _ _ hu hv)).trans ?_)
        calc
          _ ≤ 3 * ‖bondOp Jz Jp u v‖ * (d * (r u + r v)) := mul_le_mul_of_nonneg_left (hs u v) (by positivity)
          _ ≤ 3 * (C/2 * weight α u v) * (d * (r u + r v)) := by gcongr; exact hnorm huv
          _ = _ := by ring
      · simp
    _ ≤ 3 * (C/2) * d * (2 * zeta α * ∑ u, r u) :=
      mul_le_mul_of_nonneg_left (bond_ordered_weight hα r hr) (by positivity)
    _ = _ := by rw [es]; dsimp [d,J]; ring

end LSM
