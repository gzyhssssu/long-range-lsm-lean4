import LSM.Core.Ground
import LSM.Core.Analysis

/-!
# Symmetries of the unique ground line

* `GroundData.ndown_eq`: magnetization conservation and the global spin flip force the unique
  ground vector into the sector with exactly `M` down spins (`L = 2M`).
* `GroundData.norm_comp_rotate`: translation invariance of `H` makes `|ψ|` translation invariant.
* `GroundData.kk_re_eq_G`: in the zero-magnetization sector `⟨K_ij⟩ = G_ij` for `i ≠ j`.
-/

open Matrix Complex Finset
open LSM.Spec

namespace LSM

variable {L : ℕ}

private lemma ndown_sum (σ : Config L) : ndown σ = ∑ k, (σ k).val := by
  rw [ndown, card_filter]
  exact sum_congr rfl fun k _ => (show ∀ a : Fin 2, (if a = 1 then 1 else 0) = a.val by decide) _

private lemma val_flip (a : Fin 2) : (a + 1).val + a.val = 1 := by
  exact (show ∀ a : Fin 2, (a + 1).val + a.val = 1 by decide) a

private lemma ndown_flip (i : Fin L) (σ : Config L) :
    ndown (flipAt i σ) + 2 * (σ i).val = ndown σ + 1 := by
  rw [ndown_sum, ndown_sum,
    ← sum_erase_add univ (fun k => (flipAt i σ k).val) (mem_univ i),
    ← sum_erase_add univ (fun k => (σ k).val) (mem_univ i), flipAt_apply_self]
  have : (∑ k ∈ univ.erase i, (flipAt i σ k).val) = ∑ k ∈ univ.erase i, (σ k).val :=
    sum_congr rfl fun k hk => by rw [flipAt_apply_of_ne (mem_erase.mp hk).1]
  rw [this]
  have := val_flip (σ i)
  omega

private lemma ndown_flip_pair {i j : Fin L} (hij : i ≠ j) (σ : Config L) :
    ndown (flipAt i (flipAt j σ)) + 2 * (σ i).val + 2 * (σ j).val = ndown σ + 2 := by
  have hi := ndown_flip i (flipAt j σ)
  rw [flipAt_apply_of_ne hij] at hi
  have hj := ndown_flip j σ
  omega

/-- The Hamiltonian preserves down-spin count on each nonzero hopping term. -/
private lemma ground_fixed_count {Jz Jp : ℕ → ℝ} {E₀ Δ : ℝ} {ψ : Config L → ℂ}
    (hg : GroundData L Jz Jp E₀ Δ ψ) : ∃ c : ℂ, ∀ σ, ψ σ ≠ 0 → (ndown σ : ℂ) = c := by
  let φ := fun σ : Config L => (ndown σ : ℂ) * ψ σ
  have hc : exchangeH L Jz Jp *ᵥ φ =
      fun σ => (ndown σ : ℂ) * ((exchangeH L Jz Jp *ᵥ ψ) σ) := by
    funext σ
    simp only [φ, exchangeH_mulVec, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · simp only [hij, ite_true]
      by_cases heq : σ i = σ j
      · simp only [hop, heq, ite_true, mul_zero, zero_mul, add_zero]
        ring
      · have hval := (show ∀ a b : Fin 2, a ≠ b → a.val + b.val = 1 by decide) _ _ heq
        have hpair := ndown_flip_pair hij.ne σ
        have hn : ndown (flipAt i (flipAt j σ)) = ndown σ := by omega
        rw [hn]; ring
    · simp [hij]
  have hφ : exchangeH L Jz Jp *ᵥ φ = (E₀ : ℂ) • φ := by
    rw [hc, hg.eig]
    funext σ
    simp only [φ, Pi.smul_apply, smul_eq_mul]; ring
  obtain ⟨c, heq⟩ := hg.uniq φ hφ
  exact ⟨c, fun σ hσ => mul_right_cancel₀ hσ (congrFun heq σ)⟩

/-- A configuration permutation commuting with `H` preserves ground-state magnitudes:
its scalar action on the ground line has unit norm. -/
private lemma norm_comp_perm {Jz Jp : ℕ → ℝ} {E₀ Δ : ℝ} {ψ : Config L → ℂ}
    (hg : GroundData L Jz Jp E₀ Δ ψ) (e : Equiv.Perm (Config L))
    (hcomm : exchangeH L Jz Jp *ᵥ (ψ ∘ e) = (exchangeH L Jz Jp *ᵥ ψ) ∘ e) (σ : Config L) :
    ‖ψ (e σ)‖ = ‖ψ σ‖ := by
  obtain ⟨c, hc⟩ := hg.uniq (ψ ∘ e) (by rw [hcomm, hg.eig]; rfl)
  have he : ip (ψ ∘ e) (ψ ∘ e) = ip ψ ψ := Equiv.sum_comp e (fun τ => star (ψ τ) * ψ τ)
  have hsc : ip (c • ψ) (c • ψ) = (star c * c) * ip ψ ψ := by
    simp only [ip, Pi.smul_apply, smul_eq_mul, star_mul, mul_sum]
    exact sum_congr rfl fun τ _ => by ring
  rw [hc, hsc, hg.norm, mul_one] at he
  have hn := congrArg norm he
  simp only [norm_mul, norm_star, norm_one] at hn
  have hn' : ‖c‖ = 1 := by nlinarith [norm_nonneg c]
  change ‖(ψ ∘ e) σ‖ = _
  rw [hc, Pi.smul_apply, smul_eq_mul, norm_mul, hn', one_mul]

private def flipAll (σ : Config L) : Config L := fun k => σ k + 1

private lemma flipAll_involutive : Function.Involutive (@flipAll L) := by
  intro σ
  funext k
  exact (show ∀ a : Fin 2, a + 1 + 1 = a by decide) _

private lemma flipAll_count (σ : Config L) : ndown (flipAll σ) + ndown σ = L := by
  simp only [ndown_sum, flipAll, ← sum_add_distrib, val_flip, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]

private lemma flipAll_flipAt (i : Fin L) (σ : Config L) :
    flipAll (flipAt i σ) = flipAt i (flipAll σ) := by
  funext k
  by_cases h : k = i
  · subst k; simp [flipAll, flipAt_apply_self]
  · simp [flipAll, flipAt_apply_of_ne h]

private lemma flipAll_comm (Jz Jp : ℕ → ℝ) (ψ : Config L → ℂ) :
    exchangeH L Jz Jp *ᵥ (ψ ∘ flipAll) = (exchangeH L Jz Jp *ᵥ ψ) ∘ flipAll := by
  have hz (a : Fin 2) : zv (a + 1) = -zv a := by
    fin_cases a <;> norm_num [zv]
  funext σ
  simp only [exchangeH_mulVec, Function.comp_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [flipAll_flipAt, flipAll, hz, neg_mul_neg, hop, add_left_inj]

theorem GroundData.ndown_eq {M : ℕ} {Jz Jp : ℕ → ℝ} {E₀ Δ : ℝ} {ψ : Config (2 * M) → ℂ}
    (hg : GroundData (2 * M) Jz Jp E₀ Δ ψ) {σ : Config (2 * M)} (hσ : ψ σ ≠ 0) :
    ndown σ = M := by
  have hn := norm_comp_perm hg (flipAll_involutive.toPerm flipAll) (flipAll_comm Jz Jp ψ) σ
  have hf : ψ (flipAll σ) ≠ 0 := fun he => hσ (norm_eq_zero.mp (by simpa [he] using hn.symm))
  obtain ⟨c, hc⟩ := ground_fixed_count hg
  have he : ndown (flipAll σ) = ndown σ := by
    exact_mod_cast (hc _ hf).trans (hc _ hσ).symm
  have := flipAll_count σ
  omega

/-- Symmetrize the ordered bond sum before reindexing by a site permutation. -/
private lemma sum_lt_eq_half (F : Fin L → Fin L → ℂ) (hF : ∀ i j, F i j = F j i) :
    (∑ i, ∑ j, if i < j then F i j else 0) = (∑ i, ∑ j, if i ≠ j then F i j else 0) / 2 := by
  rw [eq_div_iff (two_ne_zero' ℂ), mul_two]
  conv_lhs => rhs; rw [sum_comm]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.ne, h.not_gt]
  · simp
  · simp [h, h.ne', h.not_gt, hF j i]

private noncomputable def bondTerm (Jz Jp : ℕ → ℝ) (ψ : Config L → ℂ) (σ : Config L)
    (i j : Fin L) : ℂ :=
  (Jz (ringDist i j) : ℂ) * (zv (σ i) * zv (σ j)) * ψ σ +
    (Jp (ringDist i j) : ℂ) * hop (σ i) (σ j) * ψ (flipAt i (flipAt j σ))

private lemma bondTerm_symm (Jz Jp : ℕ → ℝ) (ψ : Config L → ℂ) (σ : Config L) (i j : Fin L) :
    bondTerm Jz Jp ψ σ i j = bondTerm Jz Jp ψ σ j i := by
  rw [bondTerm, bondTerm, ringDist_comm i j, mul_comm (zv (σ i)) (zv (σ j)), flipAt_comm i j]
  simp [hop, eq_comm]

private def permuteSites (e : Equiv.Perm (Fin L)) : Equiv.Perm (Config L) :=
  e.symm.arrowCongr (Equiv.refl _)

private lemma permuteSites_apply (e : Equiv.Perm (Fin L)) (σ : Config L) (i : Fin L) :
    permuteSites e σ i = σ (e i) := rfl

private lemma flipAt_permuteSites (e : Equiv.Perm (Fin L)) (i : Fin L) (σ : Config L) :
    flipAt i (permuteSites e σ) = permuteSites e (flipAt (e i) σ) := by
  funext k
  by_cases hk : k = i
  · subst k; simp only [permuteSites_apply, flipAt_apply_self]
  · simp only [permuteSites_apply, flipAt_apply_of_ne hk, flipAt_apply_of_ne (e.injective.ne hk)]

private lemma permuteSites_comm (e : Equiv.Perm (Fin L))
    (hd : ∀ i j, ringDist (e i) (e j) = ringDist i j) (Jz Jp : ℕ → ℝ) (ψ : Config L → ℂ) :
    exchangeH L Jz Jp *ᵥ (ψ ∘ permuteSites e) = (exchangeH L Jz Jp *ᵥ ψ) ∘ permuteSites e := by
  funext σ
  simp only [exchangeH_mulVec, Function.comp_apply]
  let F := bondTerm Jz Jp (ψ ∘ permuteSites e) σ
  let F' := bondTerm Jz Jp ψ (permuteSites e σ)
  change (∑ i, ∑ j, if i < j then F i j else 0) = (∑ i, ∑ j, if i < j then F' i j else 0)
  rw [sum_lt_eq_half F (bondTerm_symm Jz Jp _ _), sum_lt_eq_half F' (bondTerm_symm Jz Jp _ _)]
  congr 1
  symm
  exact Fintype.sum_equiv e _ _ fun i => Fintype.sum_equiv e _ _ fun j => by
    simp only [ne_eq, Equiv.apply_eq_iff_eq, F, F', bondTerm, hd, Function.comp_apply,
      flipAt_permuteSites, permuteSites_apply]

theorem GroundData.norm_comp_rotate {L : ℕ} {Jz Jp : ℕ → ℝ} {E₀ Δ : ℝ} {ψ : Config L → ℂ}
    (hg : GroundData L Jz Jp E₀ Δ ψ) (σ : Config L) :
    ‖ψ (σ ∘ finRotate L)‖ = ‖ψ σ‖ := by
  exact norm_comp_perm hg (permuteSites (finRotate L))
    (permuteSites_comm (finRotate L) ringDist_finRotate Jz Jp ψ) σ

theorem GroundData.kk_re_eq_G {M : ℕ} {Jz Jp : ℕ → ℝ} {E₀ Δ : ℝ} {ψ : Config (2 * M) → ℂ}
    (hg : GroundData (2 * M) Jz Jp E₀ Δ ψ) {i j : Fin (2 * M)} (hij : i ≠ j) :
    (kk ψ i j).re = G ψ i j := by
  classical
  let f := fun σ : Config (2 * M) => star (ψ σ) * ψ (flipAt i (flipAt j σ))
  have hzero (σ : Config (2 * M)) (hs : σ i = σ j) : f σ = 0 := by
    by_cases h₁ : ψ σ = 0
    · simp [f, h₁]
    by_cases h₂ : ψ (flipAt i (flipAt j σ)) = 0
    · simp [f, h₂]
    have hn := ndown_flip_pair hij σ
    rw [hg.ndown_eq h₁, hg.ndown_eq h₂, hs] at hn
    omega
  have he : kk ψ i j = (1 / 2 : ℂ) * ∑ σ, f σ := by
    rw [kk, mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    change hop (σ i) (σ j) * f σ = _
    by_cases heq : σ i = σ j
    · simp [hzero σ heq]
    · simp [hop, heq]
  rw [he]
  change ((1 / 2 : ℂ) * ∑ σ, f σ).re = (∑ σ, f σ).re / 2
  norm_num [Complex.mul_re]
  ring

end LSM
