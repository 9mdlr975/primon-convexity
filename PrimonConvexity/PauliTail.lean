import PrimonConvexity.CubicTail

/-!
# Analytic Pauli tails

For `x ≥ 12`, `x d/dx` of the normalized Pauli curvature is negative and
has magnitude at most `2 x^5 exp(-x)`. We also use the simpler upper bound
`x^4 exp(-x)` for the normalized curvature itself.
-/

noncomputable section

open Real Finset

namespace PrimonConvexity

theorem fermion_bend_upper {x : ℝ} (hx : 5 ≤ x) :
    bend (-1) x ≤ x ^ 4 * q x := by
  have hp : 0 < x := by linarith
  have hq := q_pos x
  have hu := mul_le_mul_of_nonneg_right (q_le_cent hx)
    (show 0 ≤ x ^ 2 + 6 * x + 6 by positivity)
  have h1 : q x * (x ^ 2 + 6 * x + 6) ≤ 4 * x ^ 2 - 12 := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left h1 hq.le
  have h3 : x ^ 2 - 6 * x + 6 + -1 * q x * (4 * x ^ 2 - 12) +
      (-1 * q x) ^ 2 * (x ^ 2 + 6 * x + 6) ≤ x ^ 2 := by linarith
  have hd : 1 ≤ den (-1) x := by unfold den; linarith
  have hd' := zero_lt_one.trans_le hd
  have h4 : x ^ 2 * q x / den (-1) x ^ 4 ≤ x ^ 2 * q x :=
    div_le_self (by positivity) (one_le_pow₀ hd)
  rw [bend]
  exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans
    ((mul_le_mul_of_nonneg_right h4 (sq_nonneg x)).trans_eq (by ring))

private def driftPoly (x : ℝ) : ℝ :=
  -x ^ 3 + 10 * x ^ 2 - 24 * x + 12 +
  q x * (11 * x ^ 3 - 30 * x ^ 2 - 24 * x + 36) -
  q x ^ 2 * (11 * x ^ 3 + 30 * x ^ 2 - 24 * x - 36) +
  q x ^ 3 * (x ^ 3 + 10 * x ^ 2 + 24 * x + 12)

private theorem poly_bounds {x : ℝ} (hx : 12 ≤ x) :
    -(2 * x ^ 3) ≤ driftPoly x ∧ driftPoly x ≤ 0 := by
  have hp : 0 < x := by linarith
  have hq := q_pos x
  have hq1 := q_le_cent (by linarith : 5 ≤ x)
  have hq2 := pow_le_pow_left₀ hq.le hq1 2
  have hq3 := pow_le_pow_left₀ hq.le hq1 3
  have hs : 12 * x ≤ x ^ 2 := by nlinarith
  have hc : 12 * x ^ 2 ≤ x ^ 3 := by nlinarith [mul_le_mul_of_nonneg_right hx (sq_nonneg x)]
  have hup : 0 ≤ 11 * x ^ 3 - 30 * x ^ 2 - 24 * x + 36 := by linarith
  have hvp : 0 ≤ 11 * x ^ 3 + 30 * x ^ 2 - 24 * x - 36 := by linarith
  have hu := mul_le_mul hq1 (show 11 * x ^ 3 - 30 * x ^ 2 - 24 * x + 36 ≤ 12 * x ^ 3
    by linarith) hup (by norm_num)
  have hv := mul_le_mul hq2 (show 11 * x ^ 3 + 30 * x ^ 2 - 24 * x - 36 ≤ 15 * x ^ 3
    by linarith) hvp (by positivity)
  have hw := mul_le_mul hq3 (show x ^ 3 + 10 * x ^ 2 + 24 * x + 12 ≤ 3 * x ^ 3
    by linarith) (by positivity) (by positivity)
  have hw0 : 0 ≤ q x ^ 3 * (x ^ 3 + 10 * x ^ 2 + 24 * x + 12) := by positivity
  unfold driftPoly
  constructor
  · linarith only [hx, hs, hc, hv, mul_nonneg hq.le hup, hw0]
  · linarith only [hx, hs, hc, hu, hw, mul_nonneg (sq_nonneg (q x)) hvp]

theorem fermion_drift_bounds {x : ℝ} (hx : 12 ≤ x) :
    -(2 * x ^ 5 * q x) ≤ drift (-1) x ∧ drift (-1) x ≤ 0 := by
  have hp : 0 < x := by linarith
  have hq := q_pos x
  have hd : 1 ≤ den (-1) x := by unfold den; linarith
  have hd' := zero_lt_one.trans_le hd
  have hf : x ^ 2 * q x / den (-1) x ^ 5 ≤ x ^ 2 * q x :=
    div_le_self (by positivity) (one_le_pow₀ hd)
  have hf0 : 0 ≤ x ^ 2 * q x / den (-1) x ^ 5 := by positivity
  have e : drift (-1) x = x ^ 2 * q x / den (-1) x ^ 5 * driftPoly x := by
    unfold drift driftPoly
    ring
  rw [e]
  obtain ⟨hl, hu⟩ := poly_bounds hx
  refine ⟨?_, mul_nonpos_of_nonneg_of_nonpos hf0 hu⟩
  calc
    _ = x ^ 2 * q x * -(2 * x ^ 3) := by ring
    _ ≤ _ := (mul_le_mul_of_nonpos_right hf (neg_nonpos.mpr (by positivity))).trans
      (mul_le_mul_of_nonneg_left hl hf0)

/-- Add the worst possible contribution beyond the last computed prime. -/
theorem fermion_series_upper {k : ℕ} {β : ℝ} (hβ : 27 / 7 ≤ β)
    (ht : ∀ i, k < i → 5 ≤ β * energy i) :
    series (bend (-1)) β ≤ prefixSum (bend (-1)) (k + 1) β + 2000 / (2 * (prime k : ℝ) ^ 2) := by
  refine series_upper_cubic (bend_decays (by norm_num)) (by linarith) (by norm_num) ?_
  intro i hi
  exact (fermion_bend_upper (ht i hi)).trans
    (power_weight_cubic (d := 18) (by norm_num) (by linarith) (by norm_num; linarith)
      (by norm_num) i)

theorem fermion_drift_lower {k : ℕ} {β : ℝ} (hβ : 5 ≤ β)
    (ht : ∀ i, k < i → 12 ≤ β * energy i) :
    prefixSum (drift (-1)) (k + 1) β - 5000 / (2 * (prime k : ℝ) ^ 2) ≤
      series (drift (-1)) β := by
  have h (i : ℕ) (hi : k < i) : -drift (-1) (β * energy i) ≤ 5000 / (prime i : ℝ) ^ 3 := by
    have hp := (fermion_drift_bounds (ht i hi)).1
    have hu := power_weight_cubic (n := 5) (β := β) (d := 25 / 2) (C := 2500)
      (by norm_num) (by linarith) (by norm_num; linarith) (by norm_num) i
    linear_combination hp + 2 * hu
  have hh := series_upper_cubic (drift_decays (a := -1) (by norm_num)).neg
    (by linarith : 1 < β) (by norm_num : (0 : ℝ) ≤ 5000) h
  simp only [series, prefixSum, tsum_neg, sum_neg_distrib] at hh
  unfold prefixSum series
  linarith only [hh]

end PrimonConvexity
