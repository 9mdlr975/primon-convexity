import PrimonConvexity.Limits

/-!
# Quantitative remainder estimates

A telescoping inverse-square estimate bounds a series with inverse-cube
terms. Spacing by at least one suffices. Tangent lines to the exponential
absorb the logarithmic factors in the curvature and its derivative.
-/

noncomputable section

open Finset Real Filter

namespace PrimonConvexity

private theorem cubic_step {a b : ℝ} (ha : 0 < a) (h : a + 1 ≤ b) :
    1 / b ^ 3 + 1 / (2 * b ^ 2) ≤ 1 / (2 * a ^ 2) := by
  have hb : 0 < b := by linarith
  have h1 : 2 * a ≤ b ^ 2 - a ^ 2 := by nlinarith
  have h2 := mul_le_mul h1 (show a ≤ b by linarith) ha.le (by linarith)
  field_simp
  linarith

theorem series_upper_cubic {f : ℝ → ℝ} {β C : ℝ} {k : ℕ}
    (hf : Decays f) (hβ : 1 < β) (hC : 0 ≤ C)
    (ht : ∀ i, k < i → f (β * energy i) ≤ C / (prime i : ℝ) ^ 3) :
    series f β ≤ prefixSum f (k + 1) β + C / (2 * (prime k : ℝ) ^ 2) := by
  have bound (n : ℕ) (hn : k ≤ n) :
      prefixSum f (n + 1) β + C / (2 * (prime n : ℝ) ^ 2) ≤
        prefixSum f (k + 1) β + C / (2 * (prime k : ℝ) ^ 2) := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have h : (prime n : ℝ) + 1 ≤ prime (n + 1) := by
        exact_mod_cast Nat.succ_le_of_lt (prime_strictMono (Nat.lt_succ_self n))
      have h' := mul_le_mul_of_nonneg_left (cubic_step (prime_pos n) h) hC
      rw [mul_add, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, mul_one] at h'
      have he : prefixSum f (n + 1 + 1) β =
          prefixSum f (n + 1) β + f (β * energy (n + 1)) := sum_range_succ _ _
      rw [he]
      linarith only [ih, h', ht (n + 1) (by omega)]
  apply le_of_tendsto (tendsto_prefix hf hβ)
  filter_upwards [eventually_ge_atTop (k + 1)] with n hn
  cases n with
  | zero => omega
  | succ n =>
    exact (le_add_of_nonneg_right (by positivity)).trans (bound n (by omega))

private theorem linear_exp_bound {x d : ℝ} (hx : 0 ≤ x) (hd : 0 < d) :
    x ≤ (d / (27 / 10)) * exp (x / d) := by
  have h := add_one_le_exp (x / d - 1)
  rw [exp_sub, sub_add_cancel] at h
  have h1 := (le_div_iff₀ (exp_pos 1)).mp h
  have h2 := mul_le_mul_of_nonneg_left (by linarith [exp_one_gt_d9] : 27 / 10 ≤ exp 1)
    (div_nonneg hx hd.le)
  field_simp at h1 h2 ⊢
  nlinarith

theorem power_weight_cubic {β d C : ℝ} {n : ℕ} (hd : 0 < d) (hβ : 0 < β)
    (he : 3 ≤ (1 - n / d) * β) (hc : (d / (27 / 10)) ^ n ≤ C) (i : ℕ) :
    (β * energy i) ^ n * q (β * energy i) ≤ C / (prime i : ℝ) ^ 3 := by
  have hx := mul_pos hβ (energy_pos i)
  have hL := energy_pos i
  have h1 := pow_le_pow_left₀ hx.le (linear_exp_bound hx.le hd) n
  rw [mul_pow (d / (27 / 10)), ← exp_nat_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left he hL.le
  have e : exp (-(3 * energy i)) = ((prime i : ℝ) ^ 3)⁻¹ := by
    rw [exp_neg, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, exp_nat_mul, energy, exp_log (prime_pos _)]
  have hC : 0 ≤ C := (by positivity : 0 ≤ (d / (27 / 10)) ^ n).trans hc
  calc
    _ ≤ (d / (27 / 10)) ^ n * exp (n * (β * energy i / d)) * q (β * energy i) :=
        mul_le_mul_of_nonneg_right h1 (q_pos _).le
    _ ≤ C * exp (-(3 * energy i)) := by
      rw [mul_assoc, q, ← exp_add]
      apply mul_le_mul hc _ (exp_pos _).le hC
      apply exp_le_exp.mpr
      linear_combination h2
    _ = _ := by rw [e, div_eq_mul_inv]

end PrimonConvexity
