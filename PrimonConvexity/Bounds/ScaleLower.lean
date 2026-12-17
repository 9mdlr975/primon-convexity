import PrimonConvexity.Bounds.BosonDrift
import PrimonConvexity.CubicTail
import PrimonConvexity.BosonTail

/-!
# A negative witness and the decreasing ray

At β = 4.255603 the full sum is below 0.701060. It exceeds this
level throughout [5.9,10.18328]. Thus some iterate of every dilation
between one and 2.39291 increases the normalized curvature.
-/

noncomputable section
open Set

namespace PrimonConvexity.Bounds

private theorem cold_drift {β : ℝ} (hl : 8.1 ≤ β) : series (drift 1) β < 0 := by
  have hb : 1 < β := by linarith
  have htail : ∀ i, 3 ≤ i → drift 1 (β * energy i) ≤ 0 := by
    intro i hi
    apply (boson_drift_neg _).le
    exact_mod_cast tailTest_sound (t := 7) (l := 8100000) (by decide +kernel)
      (by norm_num [read] at hl ⊢; exact hl) hi
  apply lt_of_le_of_lt (series_le_prefix (drift_decays le_rfl) hb htail)
  rcases le_total β 11 with hu | hu
  · have cert : negGrid bosonDrift 8100000 11000000 370 3 0 = true := by decide +kernel
    simpa only [read_zero, neg_zero] using negGrid_sound encloses_bosonDrift (by decide)
      (by decide) cert hb.le (by norm_num [read] at hl ⊢; exact hl) (by norm_num [read]; exact hu)
  · exact Finset.sum_neg (fun i _ => boson_drift_neg (by nlinarith [energy_lower i]))
      (Finset.nonempty_range_iff.mpr (by decide))

theorem normalized_decreasing : StrictAntiOn (series (bend 1)) (Ici 8.1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
    (fun x hx => (series_bend_deriv le_rfl (by
      have h : 8.1 ≤ x := hx
      linarith)).continuousAt.continuousWithinAt)
  intro x hx
  have h : 8.1 ≤ x := interior_subset hx
  rw [(series_bend_deriv (a := 1) le_rfl (by linarith : 1 < x)).deriv]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (by linarith)) (cold_drift h)

private theorem witness : series (bend 1) 4.255603 < 0.701060 := by
  have hc : grid (fun B => (aggregate bosonBend B 1250).opposite)
      4255603 4255603 1 0 701056 = true := by decide +kernel
  have hs := grid_sound (by decide) hc (by norm_num [read] : read 4255603 ≤ 4.255603)
    (by norm_num [read]) (fun _ h => (aggregate_sound encloses_boson h (by norm_num)
      (by decide)).opposite)
  have ht (i : ℕ) (hi : 1249 < i) :
      bend 1 (4.255603 * energy i) ≤ 800 / (prime i : ℝ) ^ 3 := by
    have he : 6 ≤ 4.255603 * energy i := by
      have hh := tail_energy (β := 1) le_rfl (i := i) (by omega)
      linarith
    have h := power_weight_cubic (n := 4) (β := 4.255603) (d := 14) (C := 8000 / 11)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) i
    have hu := (bend_le_envelope he)
    have hd := pow_le_pow_left₀ (by linarith : 0 ≤ 4.255603 * energy i - 3)
      (by linarith : 4.255603 * energy i - 3 ≤ 4.255603 * energy i) 2
    have hq := q_pos (4.255603 * energy i)
    rw [envelope] at hu
    refine hu.trans ?_
    calc
      _ ≤ 11 * ((4.255603 * energy i) ^ 2 * (4.255603 * energy i) ^ 2 *
          q (4.255603 * energy i)) / 10 := by gcongr
      _ ≤ _ := by linear_combination 11 / 10 * h
  have h := series_upper_cubic (bend_decays le_rfl) (by norm_num) (by norm_num) ht
  have hp : prime 1249 = 10177 := (candidate_eq (by decide)).trans (by decide +kernel)
  rw [hp] at h
  norm_num [read] at hs h ⊢
  linarith

theorem above_witness {β : ℝ} (hl : 5.9 ≤ β) (hr : β ≤ 10.18328) :
    series (bend 1) 4.255603 < series (bend 1) β := by
  apply witness.trans
  have low {b : ℝ} (hb : 5.9 ≤ b) {k : ℕ} (hk : 5 ≤ k)
      (h : read 701060 < prefixSum (bend 1) k b) : 0.701060 < series (bend 1) b := by
    rw [show (0.701060 : ℝ) = read 701060 by norm_num [read]]
    apply h.trans_le (prefix_le_series (bend_decays le_rfl) (by linarith) _)
    intro i hi
    apply (boson_bend_pos _).le
    exact_mod_cast tailTest_sound (t := 5) (k := 5) (l := 5900000) (by decide +kernel)
      (by norm_num [read] at hb ⊢; exact hb) (hk.trans hi)
  rcases le_total β 8.1 with hu | hu
  · have hc : sumGrid bosonBend 5900000 8100000 240 5 701060 = true := by decide +kernel
    exact low hl le_rfl (sumGrid_sound encloses_boson (by decide) (by decide) hc (by linarith)
      (by norm_num [read] at hl ⊢; exact hl) (by norm_num [read] at hu ⊢; exact hu))
  · have hc : sumGrid bosonBend 10183280 10183280 1 12 701060 = true := by decide +kernel
    refine lt_of_lt_of_le ?_ (normalized_decreasing.antitoneOn hu (hu.trans hr) hr)
    exact low (by norm_num) (by decide : 5 ≤ 12) (sumGrid_sound encloses_boson
      (by decide) (by decide) hc (by norm_num) (by norm_num [read]) (by norm_num [read]))

end PrimonConvexity.Bounds
