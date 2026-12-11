import LSM.Spec.Defs

/-!
# Locked targets for T3.1 (`shard3.tex`, Theorem `thm:T3.1`)

Each target is a `Prop`; the gate accepts a theorem whose type is exactly the constant. Ring size is `L = 2M`
with `M ≥ 2` (so `L ≥ 4`, even), `1 < α ≤ 2`, `C > 0`, and the profiles satisfy `InClass α C Jz Jp`.
-/

namespace LSM.Spec

/-- **T3.1(i).** At every size with a unique ground state, for arbitrary exchange signs,
`δ ≤ C (b_α/2)^{2/3} ζ(α)^{1/3} L^{1-2α/3}`. -/
def T31_i : Prop :=
  ∀ (M : ℕ) (α C : ℝ) (Jz Jp : ℕ → ℝ) (E₀ Δ : ℝ),
    2 ≤ M → 1 < α → α ≤ 2 → 0 < C → InClass α C Jz Jp → UniqueGapped (2 * M) Jz Jp E₀ Δ →
      Δ ≤ C * (bconst α / 2) ^ ((2 : ℝ) / 3) * zeta α ^ ((1 : ℝ) / 3) *
        ((2 * M : ℕ) : ℝ) ^ (1 - 2 * α / 3)

/-- **T3.1(i), corollary.** No family in the class has a UGUGS for `3/2 < α ≤ 2`. -/
def T31_i_noUGUGS : Prop :=
  ∀ (α C : ℝ) (Jz Jp : ℕ → ℝ),
    3 / 2 < α → α ≤ 2 → 0 < C → InClass α C Jz Jp → ¬ HasUGUGS Jz Jp

/-- **T3.1(ii).** No UGUGS at `α = 3/2` either. -/
def T31_ii_noUGUGS : Prop :=
  ∀ (C : ℝ) (Jz Jp : ℕ → ℝ), 0 < C → InClass (3 / 2) C Jz Jp → ¬ HasUGUGS Jz Jp

/-- **T3.1(ii), explicit size bound at `α = 3/2`.** For any `d₀ > 0`, a unique size with gap `≥ d₀` satisfies
`L ≤ max{4, (2G/d₀)^8, (2G √(𝒥/d₀)/d₀)^{4v²/d₀²}}`, with `𝒥 = C ζ(3/2)`, `G = b_{3/2} C/2`, `v = 4𝒥`. -/
def T31_ii_bound : Prop :=
  ∀ (M : ℕ) (C d₀ : ℝ) (Jz Jp : ℕ → ℝ) (E₀ : ℝ),
    2 ≤ M → 0 < C → InClass (3 / 2) C Jz Jp → UniqueGapped (2 * M) Jz Jp E₀ d₀ →
      ((2 * M : ℕ) : ℝ) ≤ max 4 (max ((2 * Gconst (3 / 2) C / d₀) ^ (8 : ℝ))
        ((2 * Gconst (3 / 2) C * Real.sqrt (Jcal (3 / 2) C / d₀) / d₀) ^
          (4 * (4 * Jcal (3 / 2) C) ^ 2 / d₀ ^ 2)))

/-- **T3.1(ii), ceiling below 3/2.** For `1 < α < 3/2`, a UGUGS with lower gap bound `d₀` forces
`d₀ ≤ v √((3/2 - α)/(α - 1))`, `v = 4 C ζ(α)`. -/
def T31_ii_ceiling : Prop :=
  ∀ (α C d₀ : ℝ) (Jz Jp : ℕ → ℝ),
    1 < α → α < 3 / 2 → 0 < C → InClass α C Jz Jp → 0 < d₀ →
      (∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∃ E₀ : ℝ, UniqueGapped (2 * M) Jz Jp E₀ d₀) →
        d₀ ≤ 4 * C * zeta α * Real.sqrt ((3 / 2 - α) / (α - 1))

/-- **T3.1(iii).** If signs `η_i = ±1` with `η_i η_j J^⊥(d_L(i,j)) ≤ 0` on every bond exist at the given size,
then `δ ≤ C √(b_α ζ(α)) L^{(1-α)/2}`. -/
def T31_iii : Prop :=
  ∀ (M : ℕ) (α C : ℝ) (Jz Jp : ℕ → ℝ) (E₀ Δ : ℝ) (η : Fin (2 * M) → ℝ),
    2 ≤ M → 1 < α → α ≤ 2 → 0 < C → InClass α C Jz Jp →
      (∀ i, η i = 1 ∨ η i = -1) → (∀ i j, i ≠ j → η i * η j * Jp (ringDist i j) ≤ 0) →
        UniqueGapped (2 * M) Jz Jp E₀ Δ →
          Δ ≤ C * Real.sqrt (bconst α * zeta α) * ((2 * M : ℕ) : ℝ) ^ ((1 - α) / 2)

/-- **T3.1(iii), corollary.** If such sign gauges exist at arbitrarily large even sizes, there is no UGUGS. -/
def T31_iii_noUGUGS : Prop :=
  ∀ (α C : ℝ) (Jz Jp : ℕ → ℝ),
    1 < α → α ≤ 2 → 0 < C → InClass α C Jz Jp →
      (∀ N : ℕ, ∃ M : ℕ, N ≤ M ∧ 2 ≤ M ∧ ∃ η : Fin (2 * M) → ℝ,
        (∀ i, η i = 1 ∨ η i = -1) ∧ (∀ i j, i ≠ j → η i * η j * Jp (ringDist i j) ≤ 0)) →
        ¬ HasUGUGS Jz Jp

/-- **T3.1(iv).** At every size with a unique ground state, for arbitrary signs, `δ² ≤ L C ζ(α) B_F`. -/
def T31_iv : Prop :=
  ∀ (M : ℕ) (α C : ℝ) (Jz Jp : ℕ → ℝ) (E₀ Δ : ℝ),
    2 ≤ M → 1 < α → α ≤ 2 → 0 < C → InClass α C Jz Jp → UniqueGapped (2 * M) Jz Jp E₀ Δ →
      Δ ^ 2 ≤ ((2 * M : ℕ) : ℝ) * C * zeta α * BF (2 * M) Jp

/-- **T3.1(iv), regular tails.** If from some distance `R₀ ≥ 1` on `J^⊥` has one sign and nonincreasing
magnitude (arbitrary values at the finitely many distances below `R₀`), then `L B_F → 0` along even sizes. -/
def T31_iv_BF_tendsto : Prop :=
  ∀ (α C s : ℝ) (R₀ : ℕ) (Jz Jp u : ℕ → ℝ),
    1 < α → α ≤ 2 → 0 < C → InClass α C Jz Jp → 1 ≤ R₀ → (s = 1 ∨ s = -1) →
      (∀ r, R₀ ≤ r → Jp r = s * u r) → (∀ r, R₀ ≤ r → 0 ≤ u r ∧ u (r + 1) ≤ u r) →
        Filter.Tendsto (fun M : ℕ => ((2 * M : ℕ) : ℝ) * BF (2 * M) Jp) Filter.atTop (nhds 0)

/-- **T3.1(iv), corollary.** Such transverse tails, frustrated or not, exclude a UGUGS on `(1, 2]`
(no condition on `J^z` beyond the class). -/
def T31_iv_monotone_noUGUGS : Prop :=
  ∀ (α C s : ℝ) (R₀ : ℕ) (Jz Jp u : ℕ → ℝ),
    1 < α → α ≤ 2 → 0 < C → InClass α C Jz Jp → 1 ≤ R₀ → (s = 1 ∨ s = -1) →
      (∀ r, R₀ ≤ r → Jp r = s * u r) → (∀ r, R₀ ≤ r → 0 ≤ u r ∧ u (r + 1) ≤ u r) →
        ¬ HasUGUGS Jz Jp

end LSM.Spec
