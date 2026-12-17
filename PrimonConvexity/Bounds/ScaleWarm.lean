import PrimonConvexity.Envelope
import PrimonConvexity.Limits

/-! # Uniform comparison for all scales above 2.39 on the warm side -/

noncomputable section

open Finset Real

namespace PrimonConvexity.Bounds

private def warm (x : ℝ) := bend 1 x - envelope (max 6 (2.39 * x))

private def warmBox (B : Box) :=
  (bosonBend B).plus ⟨Box.const 0,
    envelopeBox ((Box.const 6).bigger ((Box.mk (tick 2390000) (tick 2390000)).mul B))⟩

private theorem warm_sound : Encloses warmBox warm := by
  intro x B h hx
  have hv : (Box.mk (tick 2390000) (tick 2390000)).Holds 2.39 := by
    norm_num [Box.Holds, val_tick, read]
  have k := envelopeBox_sound ((Box.const_holds 6).bigger (hv.mul h))
  have t := (bosonBend_sound h hx).plus (Span.diff (Box.const_holds 0) k)
  simpa only [warmBox, warm, Nat.cast_zero, Nat.cast_ofNat, zero_add, sub_eq_add_neg] using t

private theorem warm_pos {x : ℝ} (hx : 6 ≤ x) : 0 < warm x := by
  have hp : 0 < x := by linarith
  have hq := q_pos x
  have he := q_bound_nat (n := 8) (by norm_num; linarith : ((8 : ℕ) : ℝ) ≤ 1.39 * x)
  have e : q (2.39 * x) = q x * q (1.39 * x) := by
    unfold q
    rw [← exp_add]
    congr 1
    ring
  have hs : (2.39 * x - 3) ^ 2 ≤ (2.39 * x) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  rw [warm, sub_pos, max_eq_right (by linarith : 6 ≤ 2.39 * x)]
  refine lt_of_lt_of_le ?_ (boson_bend_lower (by linarith : 5 ≤ x))
  have hq' := q_pos (1.39 * x)
  rw [envelope, e]
  calc
    _ ≤ 11 * ((2.39 * x) ^ 2 * (2.39 * x) ^ 2 * (q x * q (1.39 * x))) / 10 := by gcongr
    _ = x ^ 4 * q x * (11 / 10 * 2.39 ^ 4 * q (1.39 * x)) := by ring
    _ < x ^ 4 * q x * (1 / 25) := mul_lt_mul_of_pos_left (by linarith only [he]) (by positivity)
    _ = _ := by ring

private theorem certified : cover warmBox 6 140 3400000 1000000
    [⟨1050000, 1, 140⟩, ⟨1150000, 2, 135⟩, ⟨1300000, 2, 115⟩, ⟨1500000, 2, 90⟩,
     ⟨1750000, 3, 68⟩, ⟨2000000, 3, 50⟩, ⟨2250000, 3, 40⟩, ⟨2500000, 3, 35⟩,
     ⟨2750000, 4, 35⟩, ⟨3000000, 6, 35⟩, ⟨3200000, 8, 35⟩, ⟨3300000, 6, 40⟩,
     ⟨3400000, 10, 45⟩] = true := by decide +kernel

theorem scale_warm {s β : ℝ} (hs : 2.39 ≤ s) (hβ : 1 < β) (hr : β ≤ 3.4) :
    series (bend 1) (s * β) < series (bend 1) β := by
  have hβ' : 1 < s * β := by nlinarith
  have h := bend_decays (a := 1) le_rfl
  have hf (i : ℕ) :
      warm (β * energy i) ≤ bend 1 (β * energy i) - bend 1 (s * β * energy i) := by
    have he := le_mul_of_one_le_left (energy_pos i).le hβ.le
    rw [mul_assoc]
    exact sub_le_sub_left (bend_le_scaled_envelope (by linarith [energy_lower i])
      (mul_le_mul_of_nonneg_right hs ((energy_pos i).le.trans he))) _
  have hw := cover_sound warm_sound (fun h => warm_pos (by simpa using h))
    certified hβ.le (by norm_num [read]; exact hβ.le) (by norm_num [read] at hr ⊢; exact hr)
  rw [← sub_pos, series, series, ← (h.summable hβ).tsum_sub (h.summable hβ')]
  refine hw.trans_le (le_trans (sum_le_sum (s := range 140) (fun i _ => hf i)) ?_)
  apply ((h.summable hβ).sub (h.summable hβ')).sum_le_tsum
  intro i hi
  have he := tailTest_sound (k := 140) (t := 6) (l := 1000000) (by decide +kernel)
    (by norm_num [read]; exact hβ.le : read 1000000 ≤ β) (by simpa using hi : 140 ≤ i)
  exact (warm_pos (by simpa using he : 6 ≤ β * energy i)).le.trans (hf i)

end PrimonConvexity.Bounds
