import PrimonConvexity.SingleMode

/-!
# Positive tails

Once the dimensionless energy reaches five the curvature of either mode is
positive. For the fermionic slope we only need the simpler cutoff three.
These sufficient cutoffs need not be sharp to determine the exact prime rank.
-/

noncomputable section

open Real Finset

namespace PrimonConvexity

theorem q_bound_nat {x : ℝ} {n : ℕ} (hx : (n : ℝ) ≤ x) :
    q x ≤ 1 / (27 / 10 : ℝ) ^ n := by
  rw [q, exp_neg, ← one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  calc
    _ ≤ exp 1 ^ n := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
    _ ≤ exp x := by rw [← exp_nat_mul, mul_one]; exact exp_le_exp.mpr hx

theorem q_le_cent {x : ℝ} (hx : 5 ≤ x) : q x ≤ 1 / 100 :=
  (q_bound_nat (n := 5) (by simpa using hx : ((5 : ℕ) : ℝ) ≤ x)).trans (by norm_num)

theorem fermion_slope_pos {x : ℝ} (hx : 3 ≤ x) : 0 < slope (-1) x := by
  have hq : q x ≤ 1 / 10 :=
    (q_bound_nat (n := 3) (by simpa using hx : ((3 : ℕ) : ℝ) ≤ x)).trans (by norm_num)
  have hp : 0 < x := by linarith
  have hd := den_pos (by norm_num : (-1 : ℝ) ≤ 1) hp
  have hq' := q_pos x
  unfold slope
  refine mul_pos (by positivity) ?_
  linarith [mul_le_mul_of_nonneg_right hq (by linarith : 0 ≤ x + 2)]

theorem quadratic_lower {x : ℝ} (hx : 5 ≤ x) :
    x ^ 2 / 25 ≤ x ^ 2 - 6 * x + 6 := by
  nlinarith [sq_nonneg (x - 5)]

theorem boson_numerator_lower {x : ℝ} (hx : 5 ≤ x) :
    x ^ 2 / 25 ≤ x ^ 2 - 6 * x + 6 + q x * (4 * x ^ 2 - 12) +
      q x ^ 2 * (x ^ 2 + 6 * x + 6) := by
  have hq := q_pos x
  have hp : 0 < x := by linarith
  have hr : 0 ≤ 4 * x ^ 2 - 12 := by nlinarith
  exact (quadratic_lower hx).trans <| le_add_of_le_of_nonneg
    (le_add_of_nonneg_right (mul_nonneg hq.le hr)) (by positivity)

theorem boson_bend_lower {x : ℝ} (hx : 5 ≤ x) : x ^ 4 * q x / 25 ≤ bend 1 x := by
  have hp : 0 < x := by linarith
  have hq := q_pos x
  have hd := den_pos (by norm_num : (1 : ℝ) ≤ 1) hp
  have hd1 : den 1 x ≤ 1 := sub_le_self _ (by positivity)
  have hf : x ^ 2 * q x ≤ x ^ 2 * q x / den 1 x ^ 4 :=
    le_div_self (by positivity) (by positivity) (pow_le_one₀ hd.le hd1)
  rw [bend, one_mul]
  calc
    _ = x ^ 2 * q x * (x ^ 2 / 25) := by ring
    _ ≤ _ := mul_le_mul hf (boson_numerator_lower hx) (by positivity) (by positivity)

theorem boson_bend_pos {x : ℝ} (hx : 5 ≤ x) : 0 < bend 1 x := by
  have hp : 0 < x := by linarith
  have hq := q_pos x
  exact lt_of_lt_of_le (by positivity) (boson_bend_lower hx)

theorem fermion_bend_pos {x : ℝ} (hx : 5 ≤ x) : 0 < bend (-1) x := by
  have hp : 0 < x := by linarith
  have hd := den_pos (by norm_num : (-1 : ℝ) ≤ 1) hp
  have hq := q_pos x
  have hr := mul_le_mul_of_nonneg_right (q_le_cent hx) (by positivity : 0 ≤ x ^ 2)
  unfold bend
  refine mul_pos (by positivity) (add_pos_of_pos_of_nonneg ?_ (by positivity))
  linarith [quadratic_lower hx]

theorem prefixSum_mono {f : ℝ → ℝ} {β : ℝ} {k m : ℕ} (hkm : k ≤ m)
    (ht : ∀ i, k ≤ i → 0 ≤ f (β * energy i)) :
    prefixSum f k β ≤ prefixSum f m β :=
  sum_le_sum_of_subset_of_nonneg (range_mono hkm)
    (fun i _ hi => ht i (le_of_not_gt (mt mem_range.mpr hi)))

theorem prefixSum_pos {f : ℝ → ℝ} {β : ℝ} {k : ℕ} (hk : 0 < k)
    (h : ∀ i, 0 < f (β * energy i)) : 0 < prefixSum f k β :=
  sum_pos (fun i _ => h i) (nonempty_range_iff.mpr hk.ne')

theorem cold_energy {β : ℝ} (hβ : 15 / 2 ≤ β) (i : ℕ) : 5 ≤ β * energy i := by
  nlinarith [energy_lower i]

end PrimonConvexity
