import PrimonConvexity.PauliBounds

/-!
# Exactly two zeros in inverse temperature

The signs near the zeros use the first 1250 primes for the narrowest
bounds. At the last prime the inverse-cube remainder is below 0.000010.
-/

noncomputable section

open Set

namespace PrimonConvexity

open Bounds

private theorem upper_negative {b : ℕ} (hb : 27 / 7 ≤ Bounds.read b)
    (hc : negGrid fermionBend b b 1 1250 11 = true) :
    series (bend (-1)) (Bounds.read b) < 0 := by
  have hβ : 1 ≤ Bounds.read b := by linarith
  have hs := negGrid_sound encloses_fermion (by decide) (by decide) hc hβ le_rfl le_rfl
  have hp : prime 1249 = 10177 :=
    (candidate_eq (by decide)).trans (by decide +kernel)
  have h := fermion_series_upper (k := 1249) hb (fun _ hi => tail_energy hβ (by omega))
  rw [hp] at h
  have h₀ : 2000 / (2 * ((10177 : ℕ) : ℝ) ^ 2) < Bounds.read 11 := by
    norm_num [Bounds.read]
  exact h.trans_lt (by linarith only [h₀, hs])

private theorem lower_positive {b k : ℕ} (hb : 1 < Bounds.read b) (hk : 61 ≤ k) (hk' : k ≤ 1250)
    (hc : sumGrid fermionBend b b 1 k 0 = true) :
    0 < series (bend (-1)) (Bounds.read b) := by
  apply pauli_positive_of_prefix hb hk
  simpa only [read_zero] using sumGrid_sound encloses_fermion (by decide) hk' hc hb.le le_rfl le_rfl

private theorem first_left : 0 < series (bend (-1)) 3.882640 := by
  have h := lower_positive (b := 3882640) (k := 1250) (by norm_num [Bounds.read])
    (by decide) (by decide) (by decide +kernel)
  norm_num [Bounds.read] at h ⊢
  exact h

private theorem first_right : series (bend (-1)) 3.882665 < 0 := by
  have h := upper_negative (b := 3882665) (by norm_num [Bounds.read]) (by decide +kernel)
  norm_num [Bounds.read] at h ⊢
  exact h

private theorem second_left : series (bend (-1)) 5.269500 < 0 := by
  have h := upper_negative (b := 5269500) (by norm_num [Bounds.read]) (by decide +kernel)
  norm_num [Bounds.read] at h ⊢
  exact h

private theorem second_right : 0 < series (bend (-1)) 5.269536 := by
  have h := lower_positive (b := 5269536) (k := 100) (by norm_num [Bounds.read])
    (by decide) (by decide) (by decide +kernel)
  norm_num [Bounds.read] at h ⊢
  exact h

private theorem cont {a b : ℝ} (ha : 1 < a) :
    ContinuousOn (series (bend (-1))) (Icc a b) :=
  fun _ h => (series_bend_deriv (by norm_num) (ha.trans_le h.1)).continuousAt.continuousWithinAt

private theorem antitone_first :
    StrictAntiOn (series (bend (-1))) (Icc (15 / 4) 4) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (cont (by norm_num))
  intro b hb
  have h : b ∈ Icc (15 / 4 : ℝ) 4 := interior_subset hb
  have he : 1 < b := by linarith [h.1]
  rw [(series_bend_deriv (by norm_num : (-1 : ℝ) ≤ 1) he).deriv]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (zero_lt_one.trans he)) (pauli_drift_negative h)

private theorem monotone_second :
    StrictMonoOn (series (bend (-1))) (Icc (51 / 10) (27 / 5)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (cont (by norm_num))
  intro b hb
  have h : b ∈ Icc (51 / 10 : ℝ) (27 / 5) := interior_subset hb
  have he : 1 < b := by linarith [h.1]
  rw [(series_bend_deriv (by norm_num : (-1 : ℝ) ≤ 1) he).deriv]
  exact mul_pos (inv_pos.mpr (zero_lt_one.trans he)) (pauli_drift_positive h)

/-- The normalized curvature has exactly this sign pattern on `β > 1`. -/
theorem pauli_inverse_window :
    ∃ u ∈ Ioo (3.882640 : ℝ) 3.882665, ∃ v ∈ Ioo (5.269500 : ℝ) 5.269536,
      series (bend (-1)) u = 0 ∧ series (bend (-1)) v = 0 ∧
      (∀ b ∈ Ioo u v, series (bend (-1)) b < 0) ∧
      ∀ b : ℝ, 1 < b → b < u ∨ v < b → 0 < series (bend (-1)) b := by
  obtain ⟨u, hu, he⟩ := intermediate_value_Ioo' (by norm_num : (3.882640 : ℝ) ≤ 3.882665)
    (cont (by norm_num)) (show (0 : ℝ) ∈ Ioo _ _ from ⟨first_right, first_left⟩)
  obtain ⟨v, hv, hf⟩ := intermediate_value_Ioo (by norm_num : (5.269500 : ℝ) ≤ 5.269536)
    (cont (by norm_num)) (show (0 : ℝ) ∈ Ioo _ _ from ⟨second_left, second_right⟩)
  have hu' : u ∈ Icc (15 / 4) 4 := by constructor <;> linarith [hu.1, hu.2]
  have hv' : v ∈ Icc (51 / 10) (27 / 5) := by constructor <;> linarith [hv.1, hv.2]
  refine ⟨u, hu, v, hv, he, hf, ?_, ?_⟩
  · intro b hb
    rcases le_total b 4 with hl | hl
    · exact he ▸ antitone_first hu' ⟨hu'.1.trans hb.1.le, hl⟩ hb.1
    rcases le_total b (51 / 10) with hr | hr
    · exact pauli_central_negative ⟨hl, hr⟩
    · exact hf ▸ monotone_second ⟨hr, hb.2.le.trans hv'.2⟩ hv' hb.2
  · intro b h hb
    rcases hb with hb | hb
    · rcases le_total b (15 / 4) with hl | hl
      · exact pauli_hot_positive h hl
      · exact he ▸ antitone_first ⟨hl, hb.le.trans hu'.2⟩ hu' hb
    · rcases le_total (27 / 5) b with hr | hr
      · exact pauli_cold_positive hr
      · exact hf ▸ monotone_second hv' ⟨hv'.1.trans hb.le, hr⟩ hb

end PrimonConvexity
