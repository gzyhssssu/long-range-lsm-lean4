import LSM.Spec.General
import QICLean.ManyBody.Sites.Placement.PlaceAlong

/-!
# Site norms for general spin

For an edge between levels `k` and `k+1`, split its squared transverse matrix
entry into the product of two directed weights `(n-k)/2` and `(k+1)/2`.
The weights out of each level sum to `n/2`, giving a sharp operator bound by
Cauchy–Schwarz. For the transverse lower bound we use the ladder operators'
squared column norms and the parallelogram identity.
-/

open LSM.Spec.Gen Matrix Complex
open scoped Matrix.Norms.L2Operator

namespace LSM.Gen

variable {n L : ℕ}

namespace NormAux

abbrev Sites (n L : ℕ) : Fin L → Type := fun _ => Fin (n + 1)

lemma onSite_eq (i : Fin L) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    onSite i A = ManyBody.placeAt (X := Sites n L) i A := by
  ext σ τ
  rw [ManyBody.placeAt_apply]
  unfold onSite
  split_ifs <;> rfl

/-- A Schur bound using a factorization of the entry norms squared. -/
lemma norm_le_of_weights {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (w : ι → ι → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hw : ∀ i j, 0 ≤ w i j) (hsum : ∀ i, ∑ j, w i j = c)
    (ha : ∀ i j, ‖A i j‖ ^ 2 = w i j * w j i) : ‖A‖ ≤ c := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp ?_
  rw [EuclideanSpace.norm_sq_eq, ofLp_toEuclideanCLM, mul_pow, EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ i, c * ∑ j, w j i * ‖x.ofLp j‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      calc
        _ ≤ (∑ j, ‖A i j * x.ofLp j‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ ≤ (∑ j, w i j) * ∑ j, w j i * ‖x.ofLp j‖ ^ 2 := by
          refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => hw i j)
            (fun j _ => mul_nonneg (hw j i) (sq_nonneg _)) fun j _ => ?_
          rw [norm_mul, mul_pow, ha, mul_assoc]
        _ = _ := by rw [hsum]
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [← Finset.sum_mul, hsum, ← Finset.mul_sum, ← mul_assoc, sq]

noncomputable def lev (a : Fin (n + 1)) : ℝ := a.val

lemma lev_nonneg (a : Fin (n + 1)) : 0 ≤ lev a := Nat.cast_nonneg _

lemma lev_le (a : Fin (n + 1)) : lev a ≤ n := Nat.cast_le.mpr a.is_le

lemma lev_step {a b : Fin (n + 1)} (h : a.val + 1 = b.val) : lev b = lev a + 1 := by
  unfold lev
  exact_mod_cast h.symm

lemma sum_next (a : Fin (n + 1)) (x : ℝ) (hx : a.val = n → x = 0) :
    ∑ b : Fin (n + 1), (if a.val + 1 = b.val then x else 0) = x := by
  by_cases h : a.val = n
  · simp [hx h]
  let b : Fin (n + 1) := ⟨a.val + 1, by omega⟩
  rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _) ?_,
    ite_eq_left (show a.val + 1 = b.val from rfl)]
  exact fun d _ hd => ite_eq_right fun he => hd (Fin.ext he.symm)

lemma sum_prev (a : Fin (n + 1)) (x : ℝ) (hx : a.val = 0 → x = 0) :
    ∑ b : Fin (n + 1), (if b.val + 1 = a.val then x else 0) = x := by
  by_cases h : a.val = 0
  · simp [hx h]
  let b : Fin (n + 1) := ⟨a.val - 1, by omega⟩
  have hb : b.val + 1 = a.val := by dsimp [b]; omega
  rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _) ?_, ite_eq_left hb]
  exact fun d _ hd => ite_eq_right fun he => hd (Fin.ext (by omega))

noncomputable def weight (a b : Fin (n + 1)) : ℝ :=
  ((if a.val + 1 = b.val then n - lev a else 0) +
   (if b.val + 1 = a.val then lev a else 0)) / 2

lemma weight_nonneg (a b : Fin (n + 1)) : 0 ≤ weight a b := by
  have hsub := sub_nonneg.mpr (lev_le a)
  have hlev := lev_nonneg a
  unfold weight
  split_ifs <;> positivity

lemma weight_sum (a : Fin (n + 1)) : ∑ b, weight a b = (n : ℝ) / 2 := by
  unfold weight
  rw [← Finset.sum_div, Finset.sum_add_distrib, sum_next, sum_prev]
  · ring
  · intro h; simp [lev, h]
  · intro h; simp [lev, h]

lemma norm_locP_sq (a b : Fin (n + 1)) :
    ‖locP n a b‖ ^ 2 = if a.val + 1 = b.val then lev b * (n + 1 - lev b) else 0 := by
  unfold locP
  split_ifs
  · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hb : lev b ≤ n + 1 := by linarith [lev_le b]
    exact Real.sq_sqrt (mul_nonneg (lev_nonneg b) (sub_nonneg.mpr hb))
  · simp

lemma weight_mul (a b : Fin (n + 1)) :
    weight a b * weight b a = (‖locP n a b‖ ^ 2 + ‖locP n b a‖ ^ 2) / 4 := by
  by_cases h : a.val + 1 = b.val
  · have h' : b.val + 1 ≠ a.val := by omega
    simp only [norm_locP_sq, weight, h, h', ↓reduceIte, lev_step h]; ring
  by_cases h' : b.val + 1 = a.val
  · simp only [norm_locP_sq, weight, h, h', ↓reduceIte, lev_step h']; ring
  simp [norm_locP_sq, weight, h, h']

lemma transverse_entries (a b : Fin (n + 1)) :
    ‖locX n a b‖ ^ 2 = weight a b * weight b a ∧
    ‖locY n a b‖ ^ 2 = weight a b * weight b a := by
  have hzero : locP n a b = 0 ∨ locP n b a = 0 := by
    unfold locP
    by_cases h : a.val + 1 = b.val
    · exact Or.inr (ite_eq_right (by omega))
    · exact Or.inl (ite_eq_right h)
  simp only [weight_mul, locX, locY, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.conjTranspose_apply, norm_smul, norm_div, norm_one, norm_neg, norm_I, Complex.norm_ofNat]
  rcases hzero with h | h <;>
    simp only [h, norm_zero, zero_add, zero_sub, star_zero, add_zero, sub_zero, norm_neg,
      norm_star] <;> constructor <;> ring

end NormAux

open NormAux

theorem norm_SX_le (n : ℕ) (i : Fin L) : ‖SX (n := n) i‖ ≤ (n : ℝ) / 2 := by
  rw [SX, onSite_eq]
  refine (ManyBody.norm_placeAt_le _ _).trans ?_
  exact norm_le_of_weights _ weight _ (by positivity) weight_nonneg weight_sum
    (fun a b => (transverse_entries a b).1)

theorem norm_SY_le (n : ℕ) (i : Fin L) : ‖SY (n := n) i‖ ≤ (n : ℝ) / 2 := by
  rw [SY, onSite_eq]
  refine (ManyBody.norm_placeAt_le _ _).trans ?_
  exact norm_le_of_weights _ weight _ (by positivity) weight_nonneg weight_sum
    (fun a b => (transverse_entries a b).2)

theorem norm_SZ_le (n : ℕ) (i : Fin L) : ‖SZ (n := n) i‖ ≤ (n : ℝ) / 2 := by
  rw [SZ, onSite_eq]
  refine (ManyBody.norm_placeAt_le _ _).trans ?_
  rw [locZ, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  change |(n : ℝ) / 2 - lev a| ≤ _
  exact abs_le.mpr ⟨by linarith [lev_le a], by linarith [lev_nonneg a]⟩

namespace NormAux

/-- A matrix with at most one nonzero entry per row has orthogonal columns. -/
lemma gram_sparse {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (d : ι → ℝ)
    (hA : ∀ i j k, j ≠ k → A i j = 0 ∨ A i k = 0) (hd : ∀ j, ∑ i, ‖A i j‖ ^ 2 = d j) :
    Aᴴ * A = diagonal fun j => (d j : ℂ) := by
  ext j k
  by_cases h : j = k
  · subst k
    rw [diagonal_apply_eq, ← hd j]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul',
      Complex.ofReal_sum, Complex.ofReal_pow]
  rw [diagonal_apply_ne _ h, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases hA i j k h with hj | hk <;> simp [*]

lemma locP_gram (n : ℕ) :
    (locP n)ᴴ * locP n = diagonal fun a => ((lev a * (n + 1 - lev a) : ℝ) : ℂ) := by
  refine gram_sparse _ _ ?_ ?_
  · intro i j k h
    unfold locP
    by_cases h' : i.val + 1 = j.val
    · exact Or.inr (ite_eq_right (by omega))
    · exact Or.inl (ite_eq_right h')
  intro b
  simp only [norm_locP_sq]
  exact sum_prev _ _ (by intro h; simp [lev, h])

lemma locP_adj_gram (n : ℕ) :
    ((locP n)ᴴ)ᴴ * (locP n)ᴴ = diagonal fun a => (((lev a + 1) * (n - lev a) : ℝ) : ℂ) := by
  refine gram_sparse _ _ ?_ ?_
  · intro i j k h
    simp only [Matrix.conjTranspose_apply, star_eq_zero, locP]
    by_cases h' : j.val + 1 = i.val
    · exact Or.inr (ite_eq_right (by omega))
    · exact Or.inl (ite_eq_right h')
  intro b
  simp only [Matrix.conjTranspose_apply, norm_star, norm_locP_sq]
  refine Eq.trans ?_ (sum_next b _ (by intro h; simp [lev, h]))
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h
  · rw [lev_step h]; ring
  · rfl

lemma norm_sq_of_gram {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (d : ι → ℝ)
    (h : Aᴴ * A = diagonal fun j => (d j : ℂ)) (ψ : ι → ℂ) :
    ‖WithLp.toLp 2 (A *ᵥ ψ)‖ ^ 2 = ∑ j, d j * ‖ψ j‖ ^ 2 := by
  have hnorm (v : ι → ℂ) : ((‖WithLp.toLp 2 v‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := by
    simp only [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum, Complex.ofReal_pow, dotProduct,
      Pi.star_apply, Complex.star_def, Complex.conj_mul']
  apply Complex.ofReal_injective
  rw [hnorm, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, h]
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Matrix.mulVec_diagonal,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm, Complex.conj_mul']

lemma norm_placeAt_sq (i : Fin L) (ψ : Conf n L → ℂ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (d : Fin (n + 1) → ℝ) (h : Aᴴ * A = diagonal fun a => (d a : ℂ)) :
    ‖WithLp.toLp 2 (ManyBody.placeAt (X := Sites n L) i A *ᵥ ψ)‖ ^ 2 =
      ∑ σ, d (σ i) * ‖ψ σ‖ ^ 2 := by
  refine norm_sq_of_gram _ (fun σ => d (σ i)) ?_ ψ
  rw [← ManyBody.placeAt_conjTranspose, ← ManyBody.placeAt_mul, h, ManyBody.placeAt_diagonal]

lemma half_parallelogram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (u v : E) :
    ‖(1 / 2 : ℂ) • (u + v)‖ ^ 2 + ‖(-I / 2 : ℂ) • (u - v)‖ ^ 2 =
      (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 := by
  simp only [norm_smul, norm_div, norm_neg, norm_one, norm_I, Complex.norm_ofNat, mul_pow]
  rw [← mul_add, parallelogram_law_with_norm ℂ]
  ring

/-- The transverse quadratic form is diagonal with entries `S + k(n-k)`. -/
lemma transverse_norm_eq (i : Fin L) (ψ : Conf n L → ℂ) :
    ‖WithLp.toLp 2 (SX i *ᵥ ψ)‖ ^ 2 + ‖WithLp.toLp 2 (SY i *ᵥ ψ)‖ ^ 2 =
      ∑ σ, ((n : ℝ) / 2 + lev (σ i) * (n - lev (σ i))) * ‖ψ σ‖ ^ 2 := by
  simp only [SX, SY, onSite_eq, locX, locY, ManyBody.placeAt_add, ManyBody.placeAt_sub,
    ManyBody.placeAt_smul, smul_mulVec, add_mulVec, sub_mulVec, WithLp.toLp_smul,
    WithLp.toLp_add, WithLp.toLp_sub]
  rw [half_parallelogram, norm_placeAt_sq i ψ _ _ (locP_gram n),
    norm_placeAt_sq i ψ _ _ (locP_adj_gram n), ← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun σ _ => by ring

end NormAux

theorem transverse_lower (i : Fin L) (ψ : Conf n L → ℂ) (hψ : ∑ σ, ‖ψ σ‖ ^ 2 = 1) :
    (n : ℝ) / 2 ≤ ‖WithLp.toLp 2 (SX i *ᵥ ψ)‖ ^ 2 + ‖WithLp.toLp 2 (SY i *ᵥ ψ)‖ ^ 2 := by
  rw [transverse_norm_eq]
  calc
    _ = ∑ σ, (n : ℝ) / 2 * ‖ψ σ‖ ^ 2 := by rw [← Finset.mul_sum, hψ, mul_one]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact le_add_of_nonneg_right (mul_nonneg (lev_nonneg _) (sub_nonneg.mpr (lev_le _)))

end LSM.Gen
