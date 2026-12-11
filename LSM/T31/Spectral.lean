import LSM.Core.FSum
import LSM.Core.LR
import QICLean.Analysis.Exponential.MatrixFilter

/-!
# Spectral expansion of the transverse correlations

For the ground amplitude `ψ` (unique, gapped, magnetization `M` on the ring of length `2M`), expand
`X_i ψ = ∑_k a i k • u_k` in an orthonormal eigenbasis `u_k` of `H = exchangeH` with
excitation energies `ω k = λ_k - E₀`. Then
* only excitations with `ω k ≥ Δ` carry weight (the ground direction has `⟨ψ, X_i ψ⟩ = 0`);
* `G ψ i j = 2 ∑_k Re(conj (a i k) * a j k)`;
* the sine-weighted sum is controlled by the commutators `[τ_{±t}(X_i), X_j]`:
  `D_ij(t) := ⟨ψ, [τ_t(X_i), X_j] ψ⟩ = ∑_k (e^{-itω_k} conj(a_ik) a_jk - e^{itω_k} conj(a_jk) a_ik)`, so
  `(i/2)(D_ij(t) - D_ij(-t)) = 2 ∑_k sin(ω_k t) Re(conj(a_ik) a_jk)`.
-/

open Matrix Complex Finset
open LSM.Spec
open scoped Matrix.Norms.L2Operator

namespace LSM

/-- The commutator `[τ_t(X_i), X_j]`. -/
noncomputable def xcomm (L : ℕ) (Jz Jp : ℕ → ℝ) (t : ℝ) (i j : Fin L) :
    Matrix (Config L) (Config L) ℂ :=
  ManyBody.heisenbergEvolution (exchangeH L Jz Jp) t (Sx i) * Sx j -
    Sx j * ManyBody.heisenbergEvolution (exchangeH L Jz Jp) t (Sx i)

namespace SpectralAux

open scoped InnerProductSpace
open FSumAux

variable {L : ℕ}

private lemma ip_as_inner (v w : EuclideanSpace ℂ (Config L)) :
    ip v.ofLp w.ofLp = ⟪v, w⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

/-- Parseval in amplitude coordinates (the conjugate is in the first slot). -/
private lemma ip_parseval (b : OrthonormalBasis (Config L) ℂ (EuclideanSpace ℂ (Config L)))
    (v w : Config L → ℂ) : ip v w = ∑ k, star (ip (b k).ofLp v) * ip (b k).ofLp w := by
  let x := WithLp.toLp 2 v
  let y := WithLp.toLp 2 w
  change ip x.ofLp y.ofLp = ∑ k, star (ip (b k).ofLp x.ofLp) * ip (b k).ofLp y.ofLp
  simp only [ip_as_inner, Complex.star_def, inner_conj_symm, b.sum_inner_mul_inner]

private lemma ip_smul_left (c : ℂ) (v w : Config L → ℂ) :
    ip (c • v) w = star c * ip v w := by
  change star (c • v) ⬝ᵥ w = _
  rw [star_smul, smul_dotProduct]
  rfl

private lemma ip_smul_right (c : ℂ) (v w : Config L → ℂ) :
    ip v (c • w) = c * ip v w := by
  change star v ⬝ᵥ (c • w) = _
  rw [dotProduct_smul]
  rfl

/-- A transverse excitation with nonzero weight cannot lie on the ground line. -/
private lemma gap_of_weight {M : ℕ} {Jz Jp : ℕ → ℝ} {E₀ Δ E : ℝ}
    {ψ u : Config (2 * M) → ℂ} (hg : GroundData (2 * M) Jz Jp E₀ Δ ψ)
    (hu : exchangeH (2 * M) Jz Jp *ᵥ u = (E : ℂ) • u) (hn : ip u u = 1)
    {i : Fin (2 * M)} (hi : ip u (Sx i *ᵥ ψ) ≠ 0) : Δ ≤ E - E₀ := by
  have he : E ≠ E₀ := by
    rintro rfl
    obtain ⟨c, rfl⟩ := hg.uniq u hu
    have hs : ip ψ (Sx i *ᵥ ψ) = 0 := by
      have hsingle : wave (Pi.single i 1) = Sx i := by
        rw [wave, Finset.sum_eq_single i] <;> simp_all
      simpa only [hsingle] using wave_orth hg (Pi.single i 1)
    exact hi (by rw [ip_smul_left, hs, mul_zero])
  have horth : ip ψ u = 0 := by
    have h := ip_mulVec_of_hermitian (exchangeH_isHermitian Jz Jp) ψ u
    rw [hu, hg.eig, ip_smul_right, ip_smul_left, Complex.star_def, Complex.conj_ofReal] at h
    by_contra hne
    exact he (Complex.ofReal_injective (mul_right_cancel₀ hne h))
  have hgap := hg.gap u
  rw [hu, ip_smul_right, hn, horth] at hgap
  simpa using hgap

/-- Insert the resolution of the identity between two observables in an expectation. -/
private lemma ev_pair (b : OrthonormalBasis (Config L) ℂ (EuclideanSpace ℂ (Config L)))
    {A : Op L} (hA : A.IsHermitian) (B : Op L) (ψ : Config L → ℂ) :
    ev ψ (A * B) = ∑ k, star (ip (b k).ofLp (A *ᵥ ψ)) * ip (b k).ofLp (B *ᵥ ψ) := by
  change ip ψ ((A * B) *ᵥ ψ) = _
  rw [← mulVec_mulVec, ip_mulVec_of_hermitian hA, ip_parseval b]

private noncomputable def phase (s : ℝ) : ℂ := Complex.exp ((s : ℂ) * I)

private lemma star_phase (s : ℝ) : star (phase s) = phase (-s) := by
  simp [phase, ← Complex.exp_conj]

private lemma evolved_hermitian {H A : Op L} (hH : H.IsHermitian) (hA : A.IsHermitian)
    (t : ℝ) : (ManyBody.heisenbergEvolution H t A).IsHermitian := by
  simp only [ManyBody.heisenbergEvolution, Matrix.IsHermitian, conjTranspose_mul,
    SpectralFilter.hermitianUnitaryPath_conjTranspose hH, hA.eq, neg_neg, mul_assoc]

/-- Matrix elements of the evolved spin have a single relative phase on each eigenline. -/
private lemma ip_evolved {H : Op L} (hH : H.IsHermitian) (A : Op L)
    {u v : Config L → ℂ} {E E₀ : ℝ} (hu : H *ᵥ u = (E : ℂ) • u)
    (hv : H *ᵥ v = (E₀ : ℂ) • v) (t : ℝ) :
    ip u (ManyBody.heisenbergEvolution H t A *ᵥ v) = phase ((E - E₀) * t) * ip u (A *ᵥ v) := by
  change star u ⬝ᵥ ((hermitianUnitaryPath H t * A * hermitianUnitaryPath H (-t)) *ᵥ v) =
    phase ((E - E₀) * t) * (star u ⬝ᵥ (A *ᵥ v))
  rw [SpectralFilter.dotProduct_conj_mulVec hH A hu hv t]
  simp only [phase, mul_comm (E - E₀) t, Complex.ofReal_mul, Complex.ofReal_sub]

/-- Contribution of a transition of phase `s` and amplitude product `z` to the commutator. -/
private noncomputable def response (s : ℝ) (z : ℂ) := phase (-s) * z - phase s * star z

private lemma response_odd (s : ℝ) (z : ℂ) :
    I / 2 * (response s z - response (-s) z) = ((2 * (Real.sin s * z.re) : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp only [response, phase, neg_neg, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.I_re, Complex.I_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg] <;> ring

end SpectralAux

open SpectralAux

theorem GroundData.exists_spectral {M : ℕ} {Jz Jp : ℕ → ℝ} {E₀ Δ : ℝ}
    {ψ : Config (2 * M) → ℂ} (hg : GroundData (2 * M) Jz Jp E₀ Δ ψ) :
    ∃ (ω : Config (2 * M) → ℝ) (a : Fin (2 * M) → Config (2 * M) → ℂ),
      (∀ k, (∃ i, a i k ≠ 0) → Δ ≤ ω k) ∧
      (∀ i j, G ψ i j = 2 * ∑ k, (star (a i k) * a j k).re) ∧
      (∀ i j (t : ℝ), |2 * ∑ k, Real.sin (ω k * t) * (star (a i k) * a j k).re| ≤
        (‖xcomm (2 * M) Jz Jp t i j‖ + ‖xcomm (2 * M) Jz Jp (-t) i j‖) / 2) := by
  let hH := exchangeH_isHermitian (L := 2 * M) Jz Jp
  let u (k : Config (2 * M)) := (hH.eigenvectorBasis k).ofLp
  let ω (k : Config (2 * M)) := hH.eigenvalues k - E₀
  let a (i : Fin (2 * M)) (k : Config (2 * M)) := ip (u k) (Sx i *ᵥ ψ)
  have hu (k : Config (2 * M)) :
      exchangeH (2 * M) Jz Jp *ᵥ u k = (hH.eigenvalues k : ℂ) • u k := by
    rw [Complex.coe_smul]
    exact hH.mulVec_eigenvectorBasis k
  refine ⟨ω, a, ?_, ?_, ?_⟩
  · rintro k ⟨i, hi⟩
    have hn : ip (u k) (u k) = 1 := (ip_as_inner _ _).trans
      (inner_self_eq_one_of_norm_eq_one (hH.eigenvectorBasis.orthonormal.1 k))
    exact gap_of_weight hg (hu k) hn hi
  · intro i j
    have h := FSumAux.re_ev_xx ψ i j
    rw [ev_pair hH.eigenvectorBasis (FSumAux.sx_hermitian i), Complex.re_sum] at h
    change (∑ k, (star (a i k) * a j k).re) = G ψ i j / 2 at h
    linarith
  · intro i j t
    let D (s : ℝ) := FSumAux.ev ψ (xcomm (2 * M) Jz Jp s i j)
    have hD (s : ℝ) : D s = ∑ k, response (ω k * s) (star (a i k) * a j k) := by
      let T := ManyBody.heisenbergEvolution (exchangeH (2 * M) Jz Jp) s (Sx i)
      have hT : T.IsHermitian := evolved_hermitian hH (FSumAux.sx_hermitian i) s
      have hc (k : Config (2 * M)) : ip (u k) (T *ᵥ ψ) = phase (ω k * s) * a i k :=
        ip_evolved hH (Sx i) (hu k) hg.eig s
      change FSumAux.ev ψ (T * Sx j - Sx j * T) = _
      rw [map_sub, ev_pair hH.eigenvectorBasis hT,
        ev_pair hH.eigenvectorBasis (FSumAux.sx_hermitian j), ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro k _
      change star (ip (u k) (T *ᵥ ψ)) * a j k - star (a j k) * ip (u k) (T *ᵥ ψ) = _
      simp only [hc, response, star_mul, star_phase, star_star]
      ring
    have hodd : I / 2 * (D t - D (-t)) =
        ((2 * ∑ k, Real.sin (ω k * t) * (star (a i k) * a j k).re : ℝ) : ℂ) := by
      simp only [hD, ← Finset.sum_sub_distrib, mul_neg, Finset.mul_sum, response_odd,
        Complex.ofReal_sum]
    have hnorm (s : ℝ) : ‖D s‖ ≤ ‖xcomm (2 * M) Jz Jp s i j‖ := norm_ip_mulVec_le _ hg.norm
    calc
      _ = ‖I / 2 * (D t - D (-t))‖ := by rw [hodd, Complex.norm_real, Real.norm_eq_abs]
      _ = ‖D t - D (-t)‖ / 2 := by rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_two]; ring
      _ ≤ _ := by linarith [norm_sub_le (D t) (D (-t)), hnorm t, hnorm (-t)]

end LSM
