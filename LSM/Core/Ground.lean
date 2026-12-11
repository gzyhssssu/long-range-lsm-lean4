import LSM.Core.Spin

/-!
# The unique ground vector as an amplitude function

`exists_groundData` turns the locked hypothesis `UniqueGapped L Jz Jp E₀ Δ` into a unit amplitude
`ψ` with `H ψ = E₀ ψ`, uniqueness of the eigenline, and the gap inequality
`Δ (‖φ‖² - |⟨ψ,φ⟩|²) ≤ ⟨φ,(H - E₀)φ⟩` for every amplitude `φ`.
-/

open Matrix Complex Finset
open scoped InnerProductSpace
open LSM.Spec

namespace LSM

variable {L : ℕ}

/-- Everything the T3.1 proofs use about the unique gapped ground line. -/
structure GroundData (L : ℕ) (Jz Jp : ℕ → ℝ) (E₀ Δ : ℝ) (ψ : Config L → ℂ) : Prop where
  pos : 0 < Δ
  norm : ip ψ ψ = 1
  eig : exchangeH L Jz Jp *ᵥ ψ = (E₀ : ℂ) • ψ
  uniq : ∀ φ : Config L → ℂ, exchangeH L Jz Jp *ᵥ φ = (E₀ : ℂ) • φ → ∃ c : ℂ, φ = c • ψ
  gap : ∀ φ : Config L → ℂ,
    Δ * ((ip φ φ).re - Complex.normSq (ip ψ φ)) ≤
      (ip φ (exchangeH L Jz Jp *ᵥ φ)).re - E₀ * (ip φ φ).re

private lemma ip_ofLp_eq_inner (x y : EuclideanSpace ℂ (Config L)) :
    ip x.ofLp y.ofLp = ⟪x, y⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

theorem exists_groundData {Jz Jp : ℕ → ℝ} {E₀ Δ : ℝ} (h : UniqueGapped L Jz Jp E₀ Δ) :
    ∃ ψ : Config L → ℂ, GroundData L Jz Jp E₀ Δ ψ := by
  classical
  obtain ⟨hΔ, hgap, hrank⟩ := h
  obtain ⟨v, hv, hv₀⟩ := (Submodule.ne_bot_iff _).mp hgap.1
  let Ω := (‖v‖ : ℂ)⁻¹ • v
  have hΩ : ‖Ω‖ = 1 := norm_smul_inv_norm (𝕜 := ℂ) hv₀
  have hmem : Ω ∈ ManyBody.groundSpace (exchangeH L Jz Jp) E₀ :=
    Submodule.smul_mem _ _ hv
  have hspan := eq_span_singleton_of_mem_of_finrank_eq_one hrank hmem (by
    intro hz
    simp [hz] at hΩ)
  refine ⟨Ω.ofLp, hΔ, ?_, ManyBody.mulVec_eq_of_groundSpace_eq_span hspan, ?_, ?_⟩
  · rw [ip_ofLp_eq_inner, inner_self_eq_norm_sq_to_K, hΩ]
    simp
  · intro φ hφ
    have hφmem := (ManyBody.mem_groundSpace_iff_mulVec (ψ := WithLp.toLp 2 φ)).mpr hφ
    rw [hspan] at hφmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hφmem
    exact ⟨c, congrArg WithLp.ofLp hc.symm⟩
  · intro φ
    have hnorm (u : EuclideanSpace ℂ (Config L)) : ‖u‖ ^ 2 = (ip u.ofLp u.ofLp).re :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) u).trans (congrArg Complex.re (ip_ofLp_eq_inner u u).symm)
    have hbound := Matrix.PosSemidef.gap_le (Ω := Ω)
      (hgap.posSemidef_sub_smul_one (exchangeH_isHermitian Jz Jp) hΩ hspan) (WithLp.toLp 2 φ)
    simpa only [hnorm, ← ip_ofLp_eq_inner, Matrix.ofLp_toLpLin, WithLp.ofLp_toLp,
      Complex.normSq_eq_norm_sq] using hbound

end LSM
