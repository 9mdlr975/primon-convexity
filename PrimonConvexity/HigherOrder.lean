import PrimonConvexity.Envelope
import PrimonConvexity.Limits
import PrimonConvexity.Scaling

/-!
# Uniform strict convexity above order two

The comparison of normalized curvatures is valid for every real scale
at least three. The same 110-term certificate works for all those scales.
-/

noncomputable section

open Finset Set

namespace PrimonConvexity

open Bounds

private theorem higher_cover :
    cover higherOrder 5 110 7500000 1000000
      [⟨1050000, 1, 110⟩, ⟨1150000, 2, 100⟩, ⟨1300000, 2, 90⟩, ⟨1500000, 2, 70⟩,
       ⟨1750000, 2, 61⟩, ⟨2000000, 2, 45⟩, ⟨2250000, 3, 28⟩, ⟨2500000, 3, 24⟩,
       ⟨2750000, 4, 18⟩, ⟨3000000, 5, 18⟩, ⟨3250000, 7, 16⟩, ⟨3500000, 10, 14⟩,
       ⟨3750000, 11, 14⟩, ⟨4000000, 10, 14⟩, ⟨4250000, 9, 12⟩, ⟨4500000, 7, 9⟩,
       ⟨5000000, 10, 7⟩, ⟨5500000, 5, 4⟩, ⟨6500000, 5, 3⟩, ⟨7500000, 1, 2⟩] = true := by
  decide +kernel

theorem higher_prefix_pos {β : ℝ} (hβ : 1 ≤ β) : 0 < prefixSum floorBend 110 β := by
  rcases le_total β (15 / 2) with hu | hu
  · exact cover_sound encloses_higher (fun h => floorBend_pos (by simpa using h))
      higher_cover hβ (by norm_num [Bounds.read]; exact hβ) (by norm_num [Bounds.read]; linarith)
  · exact prefixSum_pos (by decide) (fun i => floorBend_pos (cold_energy hu i))

/-- A strict comparison valid even for nonintegral scale factors. -/
theorem normalized_curvature_comparison {s β : ℝ} (hs : 3 ≤ s) (hβ : 1 < β) :
    series (bend 1) (s * β) < series (bend 1) β := by
  have hβ' : 1 < s * β := by nlinarith
  have h := bend_decays (a := 1) le_rfl
  have hf (i : ℕ) :
      floorBend (β * energy i) ≤ bend 1 (β * energy i) - bend 1 (s * β * energy i) := by
    have he := le_mul_of_one_le_left (energy_pos i).le hβ.le
    apply floorBend_le (by linarith [energy_lower i])
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hs ((energy_pos i).le.trans he)
  rw [← sub_pos, series, series, ← (h.summable hβ).tsum_sub (h.summable hβ')]
  refine (higher_prefix_pos hβ.le).trans_le (le_trans
    (sum_le_sum (s := range 110) (fun i _ => hf i)) ?_)
  apply ((h.summable hβ).sub (h.summable hβ')).sum_le_tsum
  intro i hi
  rw [Finset.mem_range] at hi
  exact (floorBend_pos (tail_energy hβ.le (by omega : 61 ≤ i))).le.trans (hf i)

/-- Every integral order at least three has positive physical curvature. -/
theorem higher_order_deriv2_pos {m : ℕ} (hm : 3 ≤ m) {T : ℝ} (hT : T ∈ Ioo (0 : ℝ) 1) :
    0 < deriv (deriv (Cm m)) T := by
  rw [curvature_eq_difference (by omega : 2 ≤ m) hT]
  exact mul_pos (pow_pos (inv_pos.mpr hT.1) _) (sub_pos.mpr
    (normalized_curvature_comparison (by exact_mod_cast hm) ((one_lt_inv₀ hT.1).mpr hT.2)))

theorem higher_order_strictConvex {m : ℕ} (hm : 3 ≤ m) :
    StrictConvexOn ℝ (Ioo 0 1) (Cm m) :=
  strictConvexOn_of_deriv2_pos' (convex_Ioo _ _)
    (fun _ ht => (hasDerivAt_Cm (by omega : 2 ≤ m) ht).continuousAt.continuousWithinAt)
    (fun _ ht => higher_order_deriv2_pos hm ht)

end PrimonConvexity
