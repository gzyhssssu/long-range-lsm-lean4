import LSM.Core.Symmetry
import LSM.Core.Analysis

/-!
# The double-commutator (f-sum) bound on transverse spin waves

For real `c`, `A = ∑_k c_k S^x_k` has `⟨ψ, A ψ⟩ = 0` at a unique size, so the gap gives
`Δ ‖Aψ‖² ≤ ⟨Aψ, (H - E₀) Aψ⟩ = ½ ⟨ψ, [A,[H,A]] ψ⟩ ≤ C ζ(α) ∑ c_k²`. In terms of `G`,
`‖Aψ‖² = ½ ∑_{k,l} c_k c_l G_kl`.
-/

open Matrix Complex Finset
open LSM.Spec

namespace LSM

theorem G_symm {L : ℕ} (ψ : Config L → ℂ) (i j : Fin L) : G ψ i j = G ψ j i := by
  unfold G
  simp_rw [flipAt_comm i j]

theorem GroundData.G_self {L : ℕ} {Jz Jp : ℕ → ℝ} {E₀ Δ : ℝ} {ψ : Config L → ℂ}
    (hg : GroundData L Jz Jp E₀ Δ ψ) (i : Fin L) : G ψ i i = 1 / 2 := by
  simp only [G, flipAt_flipAt]
  change (ip ψ ψ).re / 2 = _
  rw [hg.norm, Complex.one_re]

namespace FSumAux

abbrev Op (L : ℕ) := Matrix (Config L) (Config L) ℂ

variable {L : ℕ}

/-- Spin wave in the x direction. -/
noncomputable def wave (c : Fin L → ℝ) : Op L := ∑ i, (c i : ℂ) • Sx i

/-- Expectation, linear in the operator. -/
noncomputable def ev (ψ : Config L → ℂ) : Op L →ₗ[ℂ] ℂ where
  toFun A := ip ψ (A *ᵥ ψ)
  map_add' A B := by
    change star ψ ⬝ᵥ ((A + B) *ᵥ ψ) = _
    rw [add_mulVec, dotProduct_add]
    rfl
  map_smul' z A := by
    change star ψ ⬝ᵥ ((z • A) *ᵥ ψ) = _
    rw [smul_mulVec, dotProduct_smul]
    rfl

theorem ip_mulVec_of_hermitian {A : Op L} (h : A.IsHermitian) (v w : Config L → ℂ) :
    ip v (A *ᵥ w) = ip (A *ᵥ v) w := by
  change star v ⬝ᵥ (A *ᵥ w) = star (A *ᵥ v) ⬝ᵥ w
  rw [star_mulVec, h.eq, dotProduct_mulVec]

theorem sx_hermitian (i : Fin L) : (Sx i).IsHermitian := by
  ext σ τ
  have h : σ = flipAt i τ ↔ τ = flipAt i σ := by
    constructor <;> rintro rfl <;> simp [flipAt_flipAt]
  by_cases h' : τ = flipAt i σ <;> simp [conjTranspose_apply, Sx, h, h', flipAt_flipAt]

theorem wave_hermitian (c : Fin L → ℝ) : (wave c).IsHermitian := by
  change (wave c)ᴴ = wave c
  simp [wave, conjTranspose_sum, conjTranspose_smul, (sx_hermitian _).eq]

theorem ip_self_re (v : Config L → ℂ) : (ip v v).re = ∑ σ, ‖v σ‖ ^ 2 := by
  simp only [ip, Complex.re_sum, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem re_ev_xx (ψ : Config L → ℂ) (i j : Fin L) :
    (ev ψ (Sx i * Sx j)).re = G ψ i j / 2 := by
  change (ip ψ ((Sx i * Sx j) *ᵥ ψ)).re = _
  rw [← mulVec_mulVec, Sx_mulVec, Sx_mulVec]
  unfold ip G
  simp_rw [flipAt_comm j i]
  have e (σ : Config L) :
      star (ψ σ) * (1 / 2 * (1 / 2 * ψ (flipAt i (flipAt j σ)))) =
        (star (ψ σ) * ψ (flipAt i (flipAt j σ))) / 4 := by ring
  simp only [e, ← Finset.sum_div]
  simp
  ring

theorem quad_eq (ψ : Config L → ℂ) (c : Fin L → ℝ) :
    ∑ i, ∑ j, c i * c j * G ψ i j = 2 * (ip (wave c *ᵥ ψ) (wave c *ᵥ ψ)).re := by
  rw [← ip_mulVec_of_hermitian (wave_hermitian c), mulVec_mulVec]
  change _ = 2 * (ev ψ (wave c * wave c)).re
  simp only [wave, Matrix.sum_mul, smul_mul_assoc, mul_smul_comm,
    map_sum, map_smul, smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, re_ev_xx,
    Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [G_symm ψ j i]
  ring

end FSumAux

open FSumAux

theorem G_quad_nonneg {L : ℕ} (ψ : Config L → ℂ) (c : Fin L → ℝ) :
    0 ≤ ∑ k, ∑ l, c k * c l * G ψ k l := by
  rw [quad_eq, ip_self_re]
  positivity

namespace FSumAux

variable {L : ℕ}

theorem ndown_flip_ne (i : Fin L) (σ : Config L) : ndown (flipAt i σ) ≠ ndown σ := by
  classical
  have splitCount (τ : Config L) : ndown τ =
      (∑ k ∈ univ.erase i, if τ k = 1 then (1 : ℕ) else 0) + (if τ i = 1 then 1 else 0) := by
    rw [Finset.sum_erase_add univ (fun k => if τ k = 1 then (1 : ℕ) else 0) (mem_univ i),
      Finset.sum_boole]
    rfl
  have h : (∑ k ∈ univ.erase i, if flipAt i σ k = 1 then (1 : ℕ) else 0) =
      ∑ k ∈ univ.erase i, if σ k = 1 then (1 : ℕ) else 0 := by
    apply sum_congr rfl; intro k hk
    rw [flipAt_apply_of_ne (mem_erase.mp hk).1]
  rw [splitCount, splitCount σ, h, flipAt_apply_self]
  generalize σ i = a
  fin_cases a <;> simp

theorem wave_orth {M : ℕ} {Jz Jp : ℕ → ℝ} {E₀ Δ : ℝ} {ψ : Config (2 * M) → ℂ}
    (hg : GroundData (2 * M) Jz Jp E₀ Δ ψ) (c : Fin (2 * M) → ℝ) :
    ip ψ (wave c *ᵥ ψ) = 0 := by
  have hs (i : Fin (2 * M)) : ev ψ (Sx i) = 0 := by
    change ip ψ (Sx i *ᵥ ψ) = 0
    rw [Sx_mulVec]
    apply Finset.sum_eq_zero; intro σ _
    by_cases hz : ψ σ = 0
    · simp [hz]
    · have hflip : ψ (flipAt i σ) = 0 := by
        by_contra hn
        exact ndown_flip_ne i σ ((hg.ndown_eq hn).trans (hg.ndown_eq hz).symm)
      simp [hflip]
  change ev ψ (wave c) = 0
  simp [wave, map_sum, hs]

/-- Infinitesimal rotation of an observable `T`: `i [A,T]`.  Its second action on
`H` is precisely the double commutator `[A,[H,A]]`. -/
noncomputable def turn : Op L →ₗ[ℂ] Op L →ₗ[ℂ] Op L :=
  I • (LinearMap.mul ℂ (Op L) - (LinearMap.mul ℂ (Op L)).flip)

theorem turn_apply (A T : Op L) : turn A T = I • (A * T - T * A) := rfl

theorem turn_mul (A S T : Op L) : turn A (S * T) = turn A S * T + S * turn A T := by
  simp only [turn_apply, smul_mul_assoc, mul_smul_comm, ← smul_add]
  congr 1
  noncomm_ring

theorem turn_twice (A H : Op L) : turn A (turn A H) =
    A * H * A + A * H * A - (A * A * H + H * (A * A)) := by
  simp only [turn_apply, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul,
    Complex.I_mul_I, neg_one_smul]
  noncomm_ring

theorem ev_eig_right {H : Op L} {E : ℝ} {ψ : Config L → ℂ}
    (h : H *ᵥ ψ = (E : ℂ) • ψ) (T : Op L) : ev ψ (T * H) = (E : ℂ) * ev ψ T := by
  change star ψ ⬝ᵥ ((T * H) *ᵥ ψ) = _
  rw [← mulVec_mulVec, h, mulVec_smul, dotProduct_smul]
  rfl

theorem ev_eig_left {H : Op L} {E : ℝ} {ψ : Config L → ℂ} (hh : H.IsHermitian)
    (h : H *ᵥ ψ = (E : ℂ) • ψ) (T : Op L) : ev ψ (H * T) = (E : ℂ) * ev ψ T := by
  change ip ψ ((H * T) *ᵥ ψ) = _
  rw [← mulVec_mulVec, ip_mulVec_of_hermitian hh, h]
  change star ((E : ℂ) • ψ) ⬝ᵥ (T *ᵥ ψ) = _
  rw [star_smul, smul_dotProduct]
  simp only [Complex.star_def, Complex.conj_ofReal]
  rfl

theorem gap_le_turn {M : ℕ} {Jz Jp : ℕ → ℝ} {E₀ Δ : ℝ} {ψ : Config (2 * M) → ℂ}
    (hg : GroundData (2 * M) Jz Jp E₀ Δ ψ) (c : Fin (2 * M) → ℝ) :
    Δ * ∑ i, ∑ j, c i * c j * G ψ i j ≤
      (ev ψ (turn (wave c) (turn (wave c) (exchangeH _ Jz Jp)))).re := by
  let A := wave c
  let H := exchangeH (2 * M) Jz Jp
  have hA : A.IsHermitian := wave_hermitian c
  have hH : H.IsHermitian := exchangeH_isHermitian Jz Jp
  have h₁ : ev ψ (A * H * A) = ip (A *ᵥ ψ) (H *ᵥ (A *ᵥ ψ)) := by
    change ip ψ ((A * H * A) *ᵥ ψ) = _
    rw [mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, ip_mulVec_of_hermitian hA]
  have h₂ : ev ψ (A * A) = ip (A *ᵥ ψ) (A *ᵥ ψ) := by
    change ip ψ ((A * A) *ᵥ ψ) = _
    rw [← mulVec_mulVec, ip_mulVec_of_hermitian hA]
  have hgap := hg.gap (A *ᵥ ψ)
  rw [wave_orth hg c] at hgap
  simp only [Complex.normSq_zero, sub_zero] at hgap
  rw [quad_eq]
  change Δ * (2 * _) ≤ (ev ψ (turn A (turn A H))).re
  rw [turn_twice, map_sub, map_add, map_add, h₁, ev_eig_right hg.eig, ev_eig_left hH hg.eig,
    h₂]
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  dsimp only [A, H] at *
  linarith

/-! ### Action of the infinitesimal rotation on local observables -/

theorem turn_x_apply (i : Fin L) (T : Op L) (v : Config L → ℂ) (σ : Config L) :
    ((turn (Sx i) T) *ᵥ v) σ = I * (1 / 2 * (T *ᵥ v) (flipAt i σ) -
      (T *ᵥ (fun τ => (1 / 2 : ℂ) * v (flipAt i τ))) σ) := by
  simp only [turn_apply, smul_mulVec, sub_mulVec, ← mulVec_mulVec, Sx_mulVec,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul]

theorem turn_xx (i j : Fin L) : turn (Sx i) (Sx j) = 0 := by
  apply ext_iff_mulVec.mpr; intro v; funext σ
  simp only [turn_x_apply, Sx_mulVec, zero_mulVec, Pi.zero_apply, flipAt_comm i j σ,
    sub_self, mul_zero]

theorem xy_coeff (a : Fin 2) : I * (1 / 2 * yv (a + 1) - yv a * (1 / 2)) = -zv a := by
  fin_cases a <;> norm_num [yv, zv, Complex.ext_iff, Complex.mul_re, Complex.mul_im]

theorem xz_coeff (a : Fin 2) : I * (1 / 2 * zv (a + 1) - zv a * (1 / 2)) = yv a := by
  fin_cases a <;> norm_num [yv, zv, Complex.ext_iff, Complex.mul_re, Complex.mul_im]

theorem turn_xy (i j : Fin L) : turn (Sx i) (Sy j) = if i = j then -Sz j else 0 := by
  by_cases h : i = j
  · subst i
    rw [ite_eq_left rfl]
    apply ext_iff_mulVec.mpr; intro v; funext σ
    simp only [turn_x_apply, Sy_mulVec, flipAt_apply_self, flipAt_flipAt, neg_mulVec,
      Pi.neg_apply, Sz_mulVec]
    linear_combination v σ * xy_coeff (σ j)
  · rw [ite_eq_right h]
    apply ext_iff_mulVec.mpr; intro v; funext σ
    simp only [turn_x_apply, Sy_mulVec, flipAt_apply_of_ne (Ne.symm h), zero_mulVec, Pi.zero_apply,
      flipAt_comm i j σ]
    ring

theorem turn_xz (i j : Fin L) : turn (Sx i) (Sz j) = if i = j then Sy j else 0 := by
  by_cases h : i = j
  · subst i
    rw [ite_eq_left rfl]
    apply ext_iff_mulVec.mpr; intro v; funext σ
    simp only [turn_x_apply, Sz_mulVec, flipAt_apply_self, Sy_mulVec]
    linear_combination v (flipAt j σ) * xz_coeff (σ j)
  · rw [ite_eq_right h]
    apply ext_iff_mulVec.mpr; intro v; funext σ
    simp only [turn_x_apply, Sz_mulVec, flipAt_apply_of_ne (Ne.symm h), zero_mulVec, Pi.zero_apply]
    ring

theorem turn_wave_x (c : Fin L → ℝ) (j : Fin L) : turn (wave c) (Sx j) = 0 := by
  simp [wave, map_sum, LinearMap.sum_apply, turn_xx]

theorem turn_wave_y (c : Fin L → ℝ) (j : Fin L) :
    turn (wave c) (Sy j) = (-(c j : ℂ)) • Sz j := by
  simp [wave, map_sum, LinearMap.sum_apply, turn_xy, smul_ite]

theorem turn_wave_z (c : Fin L → ℝ) (j : Fin L) :
    turn (wave c) (Sz j) = (c j : ℂ) • Sy j := by
  simp [wave, map_sum, LinearMap.sum_apply, turn_xz, smul_ite]

theorem turn2_zz (c : Fin L → ℝ) (i j : Fin L) :
    turn (wave c) (turn (wave c) (Sz i * Sz j)) =
      (-(c i ^ 2 + c j ^ 2 : ℝ) : ℂ) • (Sz i * Sz j) +
      ((2 * c i * c j : ℝ) : ℂ) • (Sy i * Sy j) := by
  simp only [turn_mul, turn_wave_z, turn_wave_y, smul_mul_assoc, mul_smul_comm, map_add,
    map_smul, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
  module

theorem turn2_yy (c : Fin L → ℝ) (i j : Fin L) :
    turn (wave c) (turn (wave c) (Sy i * Sy j)) =
      (-(c i ^ 2 + c j ^ 2 : ℝ) : ℂ) • (Sy i * Sy j) +
      ((2 * c i * c j : ℝ) : ℂ) • (Sz i * Sz j) := by
  simp only [turn_mul, turn_wave_z, turn_wave_y, smul_mul_assoc, mul_smul_comm, map_add,
    map_smul, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
  module

/-! ### Unit-vector bounds on each rotated bond -/

/-- Cauchy's inequality for amplitudes permuted in the configuration basis. -/
theorem overlap_le (ψ : Config L → ℂ) (e : Equiv.Perm (Config L)) :
    ∑ σ, ‖ψ σ‖ * ‖ψ (e σ)‖ ≤ (ip ψ ψ).re := by
  calc
    _ ≤ ∑ σ, (‖ψ σ‖ ^ 2 + ‖ψ (e σ)‖ ^ 2) / 2 := by
      apply sum_le_sum; intro σ _
      nlinarith [sq_nonneg (‖ψ σ‖ - ‖ψ (e σ)‖)]
    _ = _ := by
      rw [← Finset.sum_div, sum_add_distrib, Equiv.sum_comp e (fun σ => ‖ψ σ‖ ^ 2), ip_self_re]
      ring

theorem norm_ev_monomial {ψ : Config L → ℂ} (hn : ip ψ ψ = 1) (T : Op L)
    (e : Equiv.Perm (Config L))
    (hT : ∀ σ, ‖(T *ᵥ ψ) σ‖ = 1 / 4 * ‖ψ (e σ)‖) : ‖ev ψ T‖ ≤ 1 / 4 := by
  calc
    _ ≤ ∑ σ, ‖star (ψ σ) * (T *ᵥ ψ) σ‖ := norm_sum_le _ _
    _ = 1 / 4 * ∑ σ, ‖ψ σ‖ * ‖ψ (e σ)‖ := by
      simp only [norm_mul, norm_star, hT, Finset.mul_sum]
      apply sum_congr rfl; intro σ _; ring
    _ ≤ 1 / 4 * (ip ψ ψ).re := by gcongr; exact overlap_le ψ e
    _ = _ := by simp [hn]

theorem norm_zv (a : Fin 2) : ‖zv a‖ = 1 / 2 := by
  fin_cases a <;> norm_num [zv]

theorem norm_yv (a : Fin 2) : ‖yv a‖ = 1 / 2 := by
  fin_cases a <;> norm_num [yv, norm_div]

theorem norm_ev_zz {ψ : Config L → ℂ} (hn : ip ψ ψ = 1) (i j : Fin L) :
    ‖ev ψ (Sz i * Sz j)‖ ≤ 1 / 4 := by
  apply norm_ev_monomial hn _ (Equiv.refl _)
  intro σ
  simp only [← mulVec_mulVec, Sz_mulVec, norm_mul, norm_zv, Equiv.refl_apply]
  ring

theorem norm_ev_yy {ψ : Config L → ℂ} (hn : ip ψ ψ = 1) (i j : Fin L) :
    ‖ev ψ (Sy i * Sy j)‖ ≤ 1 / 4 := by
  let e (k : Fin L) := (flipAt_involutive k).toPerm (flipAt k)
  apply norm_ev_monomial hn _ ((e i).trans (e j))
  intro σ
  change ‖((Sy i * Sy j) *ᵥ ψ) σ‖ = 1 / 4 * ‖ψ (flipAt j (flipAt i σ))‖
  simp only [← mulVec_mulVec, Sy_mulVec, norm_mul, norm_yv]
  ring

/-- The diagonal and cross terms of either rotated bond are bounded with the same
constant, using `|2xy| ≤ x²+y²`. -/
theorem coeff_bound (x y : ℝ) (u v : ℂ) (hu : ‖u‖ ≤ 1 / 4) (hv : ‖v‖ ≤ 1 / 4) :
    ‖(-(x ^ 2 + y ^ 2 : ℝ) : ℂ) * u + ((2 * x * y : ℝ) : ℂ) * v‖ ≤
      (x ^ 2 + y ^ 2) / 2 := by
  have hs : 0 ≤ x ^ 2 + y ^ 2 := by positivity
  have hxy : |2 * x * y| ≤ x ^ 2 + y ^ 2 := abs_le.mpr
    ⟨by nlinarith [sq_nonneg (x + y)], by nlinarith [sq_nonneg (x - y)]⟩
  calc
    _ ≤ _ := norm_add_le _ _
    _ = (x ^ 2 + y ^ 2) * ‖u‖ + |2 * x * y| * ‖v‖ := by
      simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs, abs_mul]
    _ ≤ (x ^ 2 + y ^ 2) * (1 / 4) + (x ^ 2 + y ^ 2) * (1 / 4) := by gcongr
    _ = _ := by ring

theorem bond_bound {ψ : Config L → ℂ} (hn : ip ψ ψ = 1) (c : Fin L → ℝ) (i j : Fin L)
    (z p : ℝ) :
    (ev ψ (turn (wave c) (turn (wave c) ((z : ℂ) • (Sz i * Sz j) +
      (p : ℂ) • (Sx i * Sx j + Sy i * Sy j))))).re ≤
        (|z| + |p|) * ((c i ^ 2 + c j ^ 2) / 2) := by
  have hzz : ‖ev ψ (turn (wave c) (turn (wave c) (Sz i * Sz j)))‖ ≤
      (c i ^ 2 + c j ^ 2) / 2 := by
    rw [turn2_zz, map_add, map_smul, map_smul]
    exact coeff_bound _ _ _ _ (norm_ev_zz hn i j) (norm_ev_yy hn i j)
  have hyy : ‖ev ψ (turn (wave c) (turn (wave c) (Sy i * Sy j)))‖ ≤
      (c i ^ 2 + c j ^ 2) / 2 := by
    rw [turn2_yy, map_add, map_smul, map_smul]
    exact coeff_bound _ _ _ _ (norm_ev_yy hn i j) (norm_ev_zz hn i j)
  have hxx : turn (wave c) (Sx i * Sx j) = 0 := by simp [turn_mul, turn_wave_x]
  simp only [map_add, map_smul, hxx, zero_add, smul_eq_mul]
  calc
    _ ≤ _ := Complex.re_le_norm _
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, add_mul]
      gcongr

/-! ### Summing the decay envelope around the ring -/

noncomputable def weight (α : ℝ) (i j : Fin L) : ℝ :=
  if i = j then 0 else (ringDist i j : ℝ) ^ (-α)

theorem weight_nonneg (α : ℝ) (i j : Fin L) : 0 ≤ weight α i j := by
  unfold weight
  split_ifs <;> positivity

theorem weight_comm (α : ℝ) (i j : Fin L) : weight α i j = weight α j i := by
  simp only [weight, eq_comm (a := i) (b := j), ringDist_comm i j]

theorem weight_row {α : ℝ} (hα : 1 < α) (i : Fin L) : ∑ j, weight α i j ≤ 2 * zeta α := by
  refine le_trans (le_of_eq ?_) (sum_ringDist_rpow_le hα i)
  rw [← univ.sum_erase_add (weight α i) (mem_univ i)]
  simp only [weight, ite_true, add_zero]
  apply sum_congr rfl; intro j hj
  rw [ite_eq_right (Ne.symm (mem_erase.mp hj).1)]

theorem pair_sum_bound {α C : ℝ} (hα : 1 < α) (hC : 0 < C) (c : Fin L → ℝ) :
    ∑ i, ∑ j, C * weight α i j * ((c i ^ 2 + c j ^ 2) / 2) ≤
      2 * (C * zeta α) * ∑ i, c i ^ 2 := by
  have hsym : (∑ i, ∑ j, weight α i j * c j ^ 2) = ∑ i, ∑ j, weight α i j * c i ^ 2 := by
    rw [Finset.sum_comm]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    rw [weight_comm α j i]
  have hrow : (∑ i, ∑ j, weight α i j * c i ^ 2) ≤ 2 * zeta α * ∑ i, c i ^ 2 := by
    rw [Finset.mul_sum]
    apply sum_le_sum; intro i _
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (weight_row hα i) (sq_nonneg _)
  calc
    _ = C / 2 * ((∑ i, ∑ j, weight α i j * c i ^ 2) +
        (∑ i, ∑ j, weight α i j * c j ^ 2)) := by
      have h (i j : Fin L) : C * weight α i j * ((c i ^ 2 + c j ^ 2) / 2) =
          C / 2 * (weight α i j * c i ^ 2 + weight α i j * c j ^ 2) := by ring
      simp only [h, ← Finset.mul_sum, sum_add_distrib]
    _ = C * ∑ i, ∑ j, weight α i j * c i ^ 2 := by rw [hsym]; ring
    _ ≤ C * (2 * zeta α * ∑ i, c i ^ 2) := mul_le_mul_of_nonneg_left hrow hC.le
    _ = _ := by ring

theorem turn_energy_le {α C : ℝ} {Jz Jp : ℕ → ℝ} {ψ : Config L → ℂ} (hα : 1 < α)
    (hC : 0 < C) (hJ : InClass α C Jz Jp) (hn : ip ψ ψ = 1) (c : Fin L → ℝ) :
    (ev ψ (turn (wave c) (turn (wave c) (exchangeH L Jz Jp)))).re ≤
      2 * (C * zeta α) * ∑ i, c i ^ 2 := by
  refine le_trans ?_ (pair_sum_bound hα hC c)
  simp only [exchangeH, map_sum, Complex.re_sum]
  apply sum_le_sum; intro i _
  apply sum_le_sum; intro j _
  split_ifs with hij
  · refine (bond_bound hn c i j _ _).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    simpa only [weight, ite_eq_right (ne_of_lt hij)] using hJ _ (one_le_ringDist (ne_of_lt hij))
  · simp only [map_zero, Complex.zero_re]
    exact mul_nonneg (mul_nonneg hC.le (weight_nonneg α i j)) (by positivity)

end FSumAux

theorem GroundData.fsum {M : ℕ} {α C : ℝ} {Jz Jp : ℕ → ℝ} {E₀ Δ : ℝ}
    {ψ : Config (2 * M) → ℂ} (hα : 1 < α) (hC : 0 < C) (hJ : InClass α C Jz Jp)
    (hg : GroundData (2 * M) Jz Jp E₀ Δ ψ) (c : Fin (2 * M) → ℝ) :
    Δ * ∑ k, ∑ l, c k * c l * G ψ k l ≤ 2 * (C * zeta α) * ∑ k, c k ^ 2 := by
  exact (gap_le_turn hg c).trans (turn_energy_le hα hC hJ hg.norm c)

end LSM
