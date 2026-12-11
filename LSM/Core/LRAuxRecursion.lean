import QICLean.ManyBody.Dynamics.CommutatorRecursion
import QICLean.Analysis.Calculus.Volterra

/-! Row estimates for a two-site interaction with bounded incident bond norms.  We sum the
restricted commutator recursion over the final site, then apply finite Volterra comparison.
The bound for commuting initial probes retains the cancellation at time zero by Duhamel's formula. -/

open Matrix Finset ManyBody
open scoped Matrix.Norms.L2Operator

namespace LSM.LRAux

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ j, Fintype (X j)]
  [∀ j, DecidableEq (X j)] {κ : Type*} [Fintype κ] {T : κ → Finset V}

private abbrev Op (X : V → Type*) := Matrix (ManyBody.Config X) (ManyBody.Config X) ℂ

/-- Total restricted commutator norm from the region `S` to the one-site probes. -/
private noncomputable def probeRow (H : Op X) (B : V → Op X) (S : Finset V) (t : ℝ) :=
  ∑ y, heisenbergCommutatorNorm H (B y) S t

private lemma continuous_probeRow (H : Op X) (B : V → Op X) (S : Finset V) :
    Continuous (probeRow H B S) :=
  continuous_finsetSum _ fun y _ => continuous_heisenbergCommutatorNorm H (B y) S

private lemma probeRow_zero_le (H : Op X) (B : V → Op X)
    (hB : ∀ y, B y ∈ supportedOperators X {y}) (hn : ∀ y, ‖B y‖ ≤ 1 / 2) (S : Finset V) :
    probeRow H B S 0 ≤ S.card := by
  classical
  calc _ ≤ ∑ y : V, (if y ∈ S then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun y _ => ?_
          by_cases h : y ∈ S
          · simp only [h, ite_true]
            linarith [heisenbergCommutatorNorm_zero_le H (B y) S, hn y]
          · rw [ite_eq_right h, heisenbergCommutatorNorm_zero_of_disjoint H (B y) S {y}
              (hB y) (by simpa using h)]
    _ = _ := by simp

private noncomputable def rate (Φ : Interaction X T) (S : Finset V) (j : κ) :=
  if Disjoint S (T j) then 0 else 2 * ‖Φ.term j‖

omit [Fintype κ] in
private lemma rate_nonneg (Φ : Interaction X T) (S : Finset V) (j : κ) : 0 ≤ rate Φ S j := by
  unfold rate; split_ifs <;> positivity

/-- Union bound over sites of the initial region. -/
private lemma sum_rate_le (Φ : Interaction X T) (b : ℝ)
    (hb : ∀ x, ∑ j, (if x ∈ T j then ‖Φ.term j‖ else 0) ≤ b) (S : Finset V) :
    ∑ j, rate Φ S j ≤ 2 * (S.card * b) := by
  classical
  let w (x : V) (j : κ) := if x ∈ T j then ‖Φ.term j‖ else 0
  have hw (x : V) (j : κ) : 0 ≤ w x j := by unfold w; split_ifs <;> positivity
  calc _ ≤ ∑ j, 2 * ∑ x ∈ S, w x j := by
          refine Finset.sum_le_sum fun j _ => ?_
          unfold rate
          split_ifs with h
          · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => hw x j)
          · obtain ⟨x, hx, hj⟩ := Finset.not_disjoint_iff.mp h
            have hle := Finset.single_le_sum (s := S) (f := fun x => w x j) (fun x _ => hw x j) hx
            exact mul_le_mul_of_nonneg_left (by simpa only [w, hj, ite_true] using hle) (by norm_num)
    _ = 2 * ∑ x ∈ S, ∑ j, w x j := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 2 * ∑ _x ∈ S, b := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hb x) (by norm_num)
    _ = _ := by simp

private lemma probeRow_le_integral (Φ : Interaction X T) (hΦ : ∀ e, (Φ.term e).IsHermitian)
    (B : V → Op X) (S : Finset V) {t : ℝ} (ht : 0 ≤ t) :
    probeRow Φ.hamiltonian B S t ≤ probeRow Φ.hamiltonian B S 0 +
      ∑ j, rate Φ S j * ∫ u in (0 : ℝ)..t, probeRow Φ.hamiltonian B (T j) u := by
  classical
  let F (y : V) (S : Finset V) (u : ℝ) := heisenbergCommutatorNorm Φ.hamiltonian (B y) S u
  have h (y : V) : F y S t ≤ F y S 0 + ∑ j, rate Φ S j * ∫ u in (0 : ℝ)..t, F y (T j) u := by
    refine (heisenbergCommutatorNorm_le_integral Φ hΦ (B y) S t ht).trans_eq ?_
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold F rate
    split_ifs <;> ring
  refine (Finset.sum_le_sum (s := univ) fun y _ => h y).trans_eq ?_
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold probeRow
  rw [← Finset.mul_sum, intervalIntegral.integral_finsetSum (fun y _ =>
    (continuous_heisenbergCommutatorNorm Φ.hamiltonian (B y) (T j)).intervalIntegrable 0 t)]

private lemma probeRow_edge_le (Φ : Interaction X T) (hΦ : ∀ e, (Φ.term e).IsHermitian)
    (hT : ∀ e, (T e).card ≤ 2) (b : ℝ) (hb : 0 ≤ b)
    (hbudget : ∀ x, ∑ j, (if x ∈ T j then ‖Φ.term j‖ else 0) ≤ b)
    (B : V → Op X) (hB : ∀ y, B y ∈ supportedOperators X {y}) (hn : ∀ y, ‖B y‖ ≤ 1 / 2)
    {t : ℝ} (ht : 0 ≤ t) (e : κ) :
    probeRow Φ.hamiltonian B (T e) t ≤ 2 * Real.exp (4 * b * t) := by
  classical
  let f (u : ℝ) (k : κ) := probeRow Φ.hamiltonian B (T k) u
  let w (_ : κ) := (1 : ℝ)
  have hf : Continuous f := continuous_pi fun k => continuous_probeRow Φ.hamiltonian B (T k)
  have hcard (k : κ) : ((T k).card : ℝ) ≤ 2 := by exact_mod_cast hT k
  have hRow (k : κ) : ∑ j, rate Φ (T k) j * w j ≤ 4 * b * w k := by
    simp only [w, mul_one]
    exact (sum_rate_le Φ b hbudget (T k)).trans (by nlinarith [mul_le_mul_of_nonneg_right (hcard k) hb])
  have hcomp := finite_volterra_le_weight_mul_exp f hf (fun k => rate Φ (T k))
    (fun k => rate_nonneg Φ (T k)) w (fun _ => by norm_num [w]) 2 (4 * b) t (by norm_num)
    (by positivity) hRow (fun u _ k => Finset.sum_nonneg fun y _ => heisenbergCommutatorNorm_nonneg
      Φ.hamiltonian (B y) (T k) u) (fun u hu k => (probeRow_le_integral Φ hΦ B (T k) hu.1).trans
        (add_le_add (by simpa only [w, mul_one] using (probeRow_zero_le Φ.hamiltonian B hB hn (T k)).trans (hcard k)) le_rfl))
  simpa [w, f] using hcomp t ⟨ht, le_rfl⟩ e

private noncomputable def commWith (B : Op X) : Op X →L[ℂ] Op X :=
  (ContinuousLinearMap.mul ℂ (Op X)).flip B - ContinuousLinearMap.mul ℂ (Op X) B

private lemma commWith_apply (B A : Op X) : commWith B A = A * B - B * A := rfl

private lemma continuous_evolve (H A : Op X) : Continuous (fun t : ℝ => heisenbergEvolution H t A) :=
  ((Matrix.continuous_hermitianUnitaryPath H).mul continuous_const).mul
    ((Matrix.continuous_hermitianUnitaryPath H).comp continuous_neg)

/-- Duhamel before estimating the first bond, so that the initial term is the actual
`[A,B]` (zero), rather than the norm of a restricted commutator map. -/
private lemma duhamel_commuting (H A B : Op X) (hAB : Commute A B) {t : ℝ} (ht : 0 ≤ t) :
    ‖commWith B (heisenbergEvolution H t A)‖ ≤
      ∫ u in (0 : ℝ)..t, ‖commWith B (heisenbergEvolution H u (Complex.I • (H * A - A * H)))‖ := by
  let F (u : ℝ) := heisenbergEvolution H u (Complex.I • (H * A - A * H))
  have hF : Continuous F := continuous_evolve ..
  have h0 : commWith B A = 0 := sub_eq_zero.mpr hAB.eq
  have heq : commWith B (heisenbergEvolution H t A) = ∫ u in (0 : ℝ)..t, commWith B (F u) := calc
    _ = commWith B (heisenbergEvolution H t A - A) := by rw [map_sub, h0, sub_zero]
    _ = commWith B (∫ u in (0 : ℝ)..t, F u) := congrArg _ (heisenbergEvolution_sub_eq_integral H A t)
    _ = _ := ((commWith B).intervalIntegral_comp_comm (hF.intervalIntegrable _ _)).symm
  rw [heq]
  exact intervalIntegral.norm_integral_le_integral_norm ht

private lemma interaction_row_nonneg (Φ : Interaction X T) (hΦ : ∀ e, (Φ.term e).IsHermitian)
    (hT : ∀ e, (T e).card ≤ 2) (b : ℝ) (hb : 0 < b)
    (hbudget : ∀ x, ∑ j, (if x ∈ T j then ‖Φ.term j‖ else 0) ≤ b)
    (B : V → Op X) (hB : ∀ y, B y ∈ supportedOperators X {y}) (hn : ∀ y, ‖B y‖ ≤ 1 / 2)
    (i : V) (A : Op X) (hA : A ∈ supportedOperators X {i}) (hnA : ‖A‖ ≤ 1 / 2)
    (hAB : ∀ y, Commute A (B y)) {t : ℝ} (ht : 0 ≤ t) :
    ∑ y, ‖heisenbergEvolution Φ.hamiltonian t A * B y - B y * heisenbergEvolution Φ.hamiltonian t A‖ ≤
      (Real.exp (4 * b * t) - 1) / 2 := by
  classical
  let H := Φ.hamiltonian
  let K (e : κ) := Complex.I • commWith A (Φ.term e)
  let D := Complex.I • (H * A - A * H)
  have hD : D = ∑ e, K e := by
    change Complex.I • commWith A (∑ e, Φ.term e) = ∑ e, K e
    rw [map_sum, Finset.smul_sum]
  have hzero (e : κ) (hi : i ∉ T e) : K e = 0 := by
    have h := commute_of_mem_supportedOperators_of_disjoint (Φ.mem e) hA (by simpa using hi)
    simp only [K, commWith_apply, h.eq, sub_self, smul_zero]
  have hK (e : κ) : K e ∈ supportedOperators X (T e) := by
    by_cases hi : i ∈ T e
    · have hAe : A ∈ supportedOperators X (T e) := supportedOperators_mono (by simpa using hi) hA
      exact SMulMemClass.smul_mem _ (sub_mem (mul_mem (Φ.mem e) hAe) (mul_mem hAe (Φ.mem e)))
    · rw [hzero e hi]; exact zero_mem _
  have hKn : ∑ e, ‖K e‖ ≤ b := by
    refine (Finset.sum_le_sum (s := univ) (f := fun e => ‖K e‖) (g := fun e => if i ∈ T e then ‖Φ.term e‖ else 0)
      (fun e _ => ?_)).trans (hbudget i)
    split_ifs with hi
    · rw [show ‖K e‖ = ‖commWith A (Φ.term e)‖ by simp only [K, norm_smul, Complex.norm_I, one_mul]]
      exact (norm_commutator_le (Φ.term e) A).trans (by
        nlinarith [mul_le_mul_of_nonneg_right hnA (norm_nonneg (Φ.term e))])
    · simp only [hzero e hi, norm_zero, le_refl]
  let F (y : V) (u : ℝ) := ‖commWith (B y) (heisenbergEvolution H u D)‖
  have hF (y : V) : Continuous (F y) := ((commWith (B y)).continuous.comp (continuous_evolve H D)).norm
  have hsum (u : ℝ) (hu : 0 ≤ u) : ∑ y, F y u ≤ (2 * Real.exp (4 * b * u)) * b := by
    calc ∑ y, F y u ≤ ∑ y, ∑ e, heisenbergCommutatorNorm H (B y) (T e) u * ‖K e‖ := by
            refine Finset.sum_le_sum fun y _ => ?_
            have hτ : heisenbergEvolution H u D = ∑ e, heisenbergEvolution H u (K e) := by
              simp only [heisenbergEvolution, hD, Finset.mul_sum, Finset.sum_mul]
            dsimp only [F]
            rw [hτ, map_sum]
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ =>
              norm_heisenberg_commutator_le_heisenbergCommutatorNorm H (B y) (T e) u (hK e))
      _ = ∑ e, probeRow H B (T e) u * ‖K e‖ := by
            rw [Finset.sum_comm]; simp only [probeRow, Finset.sum_mul]
      _ ≤ ∑ e, (2 * Real.exp (4 * b * u)) * ‖K e‖ := Finset.sum_le_sum fun e _ =>
            mul_le_mul_of_nonneg_right (probeRow_edge_le Φ hΦ hT b hb.le hbudget B hB hn hu e) (norm_nonneg _)
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hKn (by positivity)
  calc _ ≤ ∫ u in (0 : ℝ)..t, ∑ y, F y u := by
          rw [intervalIntegral.integral_finsetSum fun y _ => (hF y).intervalIntegrable 0 t]
          exact Finset.sum_le_sum fun y _ => duhamel_commuting H A (B y) (hAB y) ht
    _ ≤ ∫ u in (0 : ℝ)..t, (2 * Real.exp (4 * b * u)) * b :=
          intervalIntegral.integral_mono_on ht
            ((continuous_finsetSum _ fun y _ => hF y).intervalIntegrable _ _)
            ((show Continuous fun u : ℝ => (2 * Real.exp (4 * b * u)) * b by fun_prop).intervalIntegrable _ _)
            (fun u hu => hsum u hu.1)
    _ = _ := by
          rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_comp_mul_left Real.exp (by positivity : 4 * b ≠ 0), integral_exp]
          simp only [mul_zero, Real.exp_zero, smul_eq_mul]
          field_simp
          ring

/-- Row bound for a pair interaction of incident norm at most `b`, for initially commuting
single-site probes of norms at most `1/2`. -/
lemma interaction_probe_row_bound (Φ : Interaction X T) (hΦ : ∀ e, (Φ.term e).IsHermitian)
    (hT : ∀ e, (T e).card ≤ 2) (b : ℝ) (hb : 0 < b)
    (hbudget : ∀ x, ∑ j, (if x ∈ T j then ‖Φ.term j‖ else 0) ≤ b)
    (B : V → Op X) (hB : ∀ y, B y ∈ supportedOperators X {y}) (hn : ∀ y, ‖B y‖ ≤ 1 / 2)
    (i : V) (A : Op X) (hA : A ∈ supportedOperators X {i}) (hnA : ‖A‖ ≤ 1 / 2)
    (hAB : ∀ y, Commute A (B y)) (t : ℝ) :
    ∑ y, ‖heisenbergEvolution Φ.hamiltonian t A * B y - B y * heisenbergEvolution Φ.hamiltonian t A‖ ≤
      (Real.exp (4 * b * |t|) - 1) / 2 := by
  rcases le_or_gt 0 t with h | h
  · simpa only [abs_of_nonneg h] using interaction_row_nonneg Φ hΦ hT b hb hbudget B hB hn i A hA hnA hAB h
  · have hneg : ∀ s, heisenbergEvolution (-Φ.hamiltonian) s A = heisenbergEvolution Φ.hamiltonian (-s) A :=
      fun s => by simpa using heisenbergEvolution_smul Φ.hamiltonian (-1) s A
    have bound := interaction_row_nonneg (-Φ) (fun e => (hΦ e).neg) hT b hb
      (by simpa only [Interaction.neg_term, norm_neg] using hbudget) B hB hn i A hA hnA hAB (neg_nonneg.mpr h.le)
    simpa only [Interaction.hamiltonian_neg, hneg, neg_neg, abs_of_neg h] using bound

end LSM.LRAux
