import LSM.Spec.Defs

/-!
# Locked targets: the LSM question left open by T3.1

T3.1 (proved in `LSM.T31`) excludes a uniformly gapped unique ground state (UGUGS) for arbitrary exchange signs
when `3/2 ≤ α ≤ 2`, and on all of `1 < α ≤ 2` under sign conditions on `J^⊥`. What remains is arbitrary
(frustrated) signs with `1 < α < 3/2`. Either answer settles it.
-/

namespace LSM.Spec

/-- **Open question, LSM side.** For every `1 < α < 3/2` and arbitrary exchange signs, no UGUGS. -/
def Open_noUGUGS : Prop :=
  ∀ (α C : ℝ) (Jz Jp : ℕ → ℝ),
    1 < α → α < 3 / 2 → 0 < C → InClass α C Jz Jp → ¬ HasUGUGS Jz Jp

/-- **Open question, counterexample side.** Some exchange family with `1 < α < 3/2` has a UGUGS. -/
def Open_counterexample : Prop :=
  ∃ (α C : ℝ) (Jz Jp : ℕ → ℝ),
    1 < α ∧ α < 3 / 2 ∧ 0 < C ∧ InClass α C Jz Jp ∧ HasUGUGS Jz Jp

/-- **Partial progress.** The sign-independent threshold `3/2` of T3.1 is lowered to some `a < 3/2`. -/
def Open_threshold_below : Prop :=
  ∃ a : ℝ, a < 3 / 2 ∧ ∀ (α C : ℝ) (Jz Jp : ℕ → ℝ),
    a < α → α < 3 / 2 → 0 < C → InClass α C Jz Jp → ¬ HasUGUGS Jz Jp

end LSM.Spec
