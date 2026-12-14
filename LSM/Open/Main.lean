import LSM.Open.Bond
import LSM.Open.Sum
import LSM.Spec.Open

/-!
# Open problem: no UGUGS for any `1 < α < 3/2`, arbitrary exchange signs

At a unique size with gap `Δ`, `J = C ζ(α)`:

1. twist (`GroundData.twist_le`, `twist_split`): `Δ ≤ X_c + X_s`, `X_q = ½⟨[Q_q,[H,Q_q]]⟩`;
2. moments (`GroundData.turn_le_sq`): `Δ X_q ≤ ‖[H,Q_q]ψ‖² = ‖(1-P) curr(κ^q) ψ‖²`;
3. bilinear variance (`GroundData.var_curr_le`): `Δ ‖(1-P) curr κ ψ‖² ≤ 12 J (1 + 4J/Δ) ∑ κ²`;
4. sums (`kap_sq_sum_le`): `∑ (κ^c)² + (κ^s)² ≤ 8π² C² ζ(α) L^{1-α}`.

Hence `Δ⁴/(Δ + 4J) ≤ 96 π² C³ ζ(α)² L^{1-α} → 0`.
-/

open Matrix Complex Finset
open LSM.Spec

namespace LSM

open OpenAux FSumAux

variable {M : ℕ} {α C : ℝ} {Jz Jp : ℕ → ℝ} {E₀ Δ : ℝ} {ψ : Config (2 * M) → ℂ}

/-- Variance of a current: `Δ ‖(1-P) curr κ ψ‖² ≤ 12 J (1 + 4J/Δ) ∑ κ²`. -/
theorem GroundData.var_curr_le (hα : 1 < α) (hC : 0 < C) (hJ : InClass α C Jz Jp)
    (hg : GroundData (2 * M) Jz Jp E₀ Δ ψ) (hM : 1 ≤ M) (κ : Fin (2 * M) → Fin (2 * M) → ℝ)
    (hκ : ∀ i, κ i i = 0) :
    Δ * vn (dev ψ (curr κ)) ^ 2 ≤
      12 * (C * zeta α) * (1 + 4 * (C * zeta α) / Δ) * ∑ i, ∑ j, κ i j ^ 2 := by
  have hΔ := hg.pos
  have hL : 2 ≤ 2 * M := by omega
  set J := C * zeta α with hJdef
  set K := 6 * J * (1 + 4 * J / Δ) with hK
  have h1 := vn_dev_curr_sq_le ψ hL κ hκ
  have h2 : ∀ ε : Fin (2 * M) → Bool, Δ * vn (dev ψ (curr (cut κ ε))) ^ 2 ≤
      (1 / 2) * (K * ∑ i, ∑ j, cut κ ε i j ^ 2) := by
    intro ε
    have a := hg.dev_sq_le_turn (curr_hermitian _ (cut_self κ ε))
    have b := hg.turn_curr_cut_le hα hC hJ κ ε
    linarith
  have h3 := sum_cut_sq κ hκ
  have hpow : (2 : ℝ) ^ (2 * M) = 4 * 2 ^ (2 * M - 2) := by
    rw [show 2 * M = (2 * M - 2) + 2 by omega, pow_add]
    simp only [show 2 * M - 2 + 2 - 2 = 2 * M - 2 by omega]
    ring
  calc Δ * vn (dev ψ (curr κ)) ^ 2
      ≤ Δ * (16 / 2 ^ (2 * M) * ∑ ε : Fin (2 * M) → Bool, vn (dev ψ (curr (cut κ ε))) ^ 2) :=
        mul_le_mul_of_nonneg_left h1 hΔ.le
    _ = 16 / 2 ^ (2 * M) * ∑ ε : Fin (2 * M) → Bool, Δ * vn (dev ψ (curr (cut κ ε))) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun ε _ => by ring
    _ ≤ 16 / 2 ^ (2 * M) * ∑ ε : Fin (2 * M) → Bool, (1 / 2) * (K * ∑ i, ∑ j, cut κ ε i j ^ 2) := by
        gcongr ?_ * ?_
        exact Finset.sum_le_sum fun ε _ => h2 ε
    _ = 8 * K / 2 ^ (2 * M) * ∑ ε : Fin (2 * M) → Bool, ∑ i, ∑ j, cut κ ε i j ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun ε _ => by ring
    _ = 8 * K / 2 ^ (2 * M) * (2 ^ (2 * M - 2) * ∑ i, ∑ j, κ i j ^ 2) := by rw [h3]
    _ = 12 * J * (1 + 4 * J / Δ) * ∑ i, ∑ j, κ i j ^ 2 := by
        rw [hpow, hK]
        field_simp
        ring

/-- One twist channel: `Δ² X_q ≤ 12 J (1 + 4J/Δ) ∑ κ_q²`. -/
theorem GroundData.channel_le (hα : 1 < α) (hC : 0 < C) (hJ : InClass α C Jz Jp)
    (hg : GroundData (2 * M) Jz Jp E₀ Δ ψ) (hM : 1 ≤ M) (q : Fin (2 * M) → ℝ) :
    Δ * (Δ * ((1 / 2) * (ev ψ (turn (zwave q) (turn (zwave q) (exchangeH (2 * M) Jz Jp)))).re)) ≤
      12 * (C * zeta α) * (1 + 4 * (C * zeta α) / Δ) * ∑ i, ∑ j, kap Jp q i j ^ 2 := by
  have e := turn_zwave_exchangeH (L := 2 * M) Jz Jp q
  have hz : ev ψ (curr (kap Jp q)) = 0 := by rw [← e]; exact hg.ev_turn_H _
  have hv : vn (turn (zwave q) (exchangeH (2 * M) Jz Jp) *ᵥ ψ) = vn (dev ψ (curr (kap Jp q))) := by
    rw [e, dev_of_ev_eq_zero hz]
  have a := hg.turn_le_sq (zwave_hermitian q)
  rw [hv] at a
  have b := hg.var_curr_le hα hC hJ hM (kap Jp q) (kap_self Jp q)
  calc _ ≤ Δ * vn (dev ψ (curr (kap Jp q))) ^ 2 := mul_le_mul_of_nonneg_left a hg.pos.le
    _ ≤ _ := b

theorem open_gap_bound (hM : 2 ≤ M) (hα : 1 < α) (hα2 : α ≤ 2) (hC : 0 < C)
    (hJ : InClass α C Jz Jp) (hU : UniqueGapped (2 * M) Jz Jp E₀ Δ) :
    Δ ^ 4 / (Δ + 4 * (C * zeta α)) ≤
      96 * Real.pi ^ 2 * C ^ 3 * zeta α ^ 2 * ((2 * M : ℕ) : ℝ) ^ (1 - α) := by
  obtain ⟨ψ, hg⟩ := exists_groundData hU
  have hΔ := hg.pos
  have hM1 : 1 ≤ M := by omega
  have hz := zeta_pos hα
  set J := C * zeta α with hJdef
  have hJpos : 0 < J := mul_pos hC hz
  set Lr : ℝ := ((2 * M : ℕ) : ℝ) with hLr
  have hLpos : 0 < Lr := by rw [hLr]; exact_mod_cast (show 0 < 2 * M by omega)
  set c := cosq (2 * M) with hcdef
  set s := sinq (2 * M) with hsdef
  set Xc := (1 / 2) * (ev ψ (turn (zwave c) (turn (zwave c) (exchangeH (2 * M) Jz Jp)))).re
    with hXc
  set Xs := (1 / 2) * (ev ψ (turn (zwave s) (turn (zwave s) (exchangeH (2 * M) Jz Jp)))).re
    with hXs
  have h1 : Δ ≤ Xc + Xs := by
    have ht := hg.twist_le hM
    rw [twist_split Jp (G ψ) (G_symm ψ)] at ht
    have e : -(1 / 2) * ∑ i : Fin (2 * M), ∑ j : Fin (2 * M), (if i < j then
        Jp (ringDist i j) * ((c i - c j) ^ 2 + (s i - s j) ^ 2) * G ψ i j else 0) = Xc + Xs := by
      have key : (∑ i : Fin (2 * M), ∑ j : Fin (2 * M), (if i < j then
          Jp (ringDist i j) * ((c i - c j) ^ 2 + (s i - s j) ^ 2) * G ψ i j else 0)) =
          (∑ i : Fin (2 * M), ∑ j : Fin (2 * M),
            if i < j then Jp (ringDist i j) * (c i - c j) ^ 2 * G ψ i j else 0) +
          ∑ i : Fin (2 * M), ∑ j : Fin (2 * M),
            if i < j then Jp (ringDist i j) * (s i - s j) ^ 2 * G ψ i j else 0 := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      rw [hXc, hXs, hg.re_ev_turn2_zwave c, hg.re_ev_turn2_zwave s, key]
      ring
    linarith
  set K := 12 * J * (1 + 4 * J / Δ) with hK
  have hK0 : 0 ≤ K := by positivity
  have hcc := hg.channel_le hα hC hJ hM1 c
  have hss := hg.channel_le hα hC hJ hM1 s
  have hsum := kap_sq_sum_le hα hα2 hC hJ hM1
  have hsplit : ∑ i : Fin (2 * M), ∑ j : Fin (2 * M), (kap Jp c i j ^ 2 + kap Jp s i j ^ 2) =
      (∑ i, ∑ j, kap Jp c i j ^ 2) + ∑ i, ∑ j, kap Jp s i j ^ 2 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_add_distrib
  have h3 : Δ ^ 3 ≤ K * (8 * Real.pi ^ 2 * C ^ 2 * zeta α * Lr ^ (1 - α)) := by
    calc Δ ^ 3 = Δ * (Δ * Δ) := by ring
      _ ≤ Δ * (Δ * (Xc + Xs)) := by gcongr
      _ = Δ * (Δ * Xc) + Δ * (Δ * Xs) := by ring
      _ ≤ K * (∑ i, ∑ j, kap Jp c i j ^ 2) + K * ∑ i, ∑ j, kap Jp s i j ^ 2 := add_le_add hcc hss
      _ = K * ∑ i : Fin (2 * M), ∑ j : Fin (2 * M), (kap Jp c i j ^ 2 + kap Jp s i j ^ 2) := by
        rw [hsplit]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum hK0
  rw [div_le_iff₀ (by positivity)]
  have e2 : K * (8 * Real.pi ^ 2 * C ^ 2 * zeta α * Lr ^ (1 - α)) =
      (96 * Real.pi ^ 2 * C ^ 3 * zeta α ^ 2 * Lr ^ (1 - α)) * (Δ + 4 * J) / Δ := by
    rw [hK, hJdef]
    field_simp
    ring
  rw [e2, le_div_iff₀ hΔ] at h3
  calc Δ ^ 4 = Δ ^ 3 * Δ := by ring
    _ ≤ _ := h3

theorem open_noUGUGS : LSM.Spec.Open_noUGUGS := by
  intro α C Jz Jp hα hα2 hC hJ
  have hz := zeta_pos hα
  have hy : 0 < α - 1 := by linarith
  refine not_hasUGUGS_of_bound (fun _ => True)
    (fun N => ⟨max N 2, le_max_left _ _, le_max_right _ _, trivial⟩)
    (fun Δ => Δ ^ 4 / (Δ + 4 * (C * zeta α))) (fun Δ hΔ => by positivity) _
    (tendsto_const_mul_two_mul_rpow_neg (96 * Real.pi ^ 2 * C ^ 3 * zeta α ^ 2) hy) ?_
  intro M E₀ Δ hM _ hU
  have h := open_gap_bound hM hα (by linarith) hC hJ hU
  rw [show (1 : ℝ) - α = -(α - 1) by ring] at h
  exact h

/-- The partial target is a corollary (any `a ∈ [1, 3/2)` works). -/
theorem open_threshold_below : LSM.Spec.Open_threshold_below :=
  ⟨1, by norm_num, fun α C Jz Jp h1 h2 hC hJ => open_noUGUGS α C Jz Jp h1 h2 hC hJ⟩

/-- Consequently the counterexample side of the question is false. -/
theorem not_open_counterexample : ¬ LSM.Spec.Open_counterexample := by
  rintro ⟨α, C, Jz, Jp, h1, h2, hC, hJ, hU⟩
  exact open_noUGUGS α C Jz Jp h1 h2 hC hJ hU

end LSM
