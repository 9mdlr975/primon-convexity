import PrimonConvexity.Bounds.Arithmetic

/-!
# Certified exponential and logarithm enclosures

Range reduction uses `exp x = exp (x / 64) ^ 64`. On the unit interval the
degree-nine Taylor polynomial has a nonnegative remainder bounded by twice
the tenth term. The lower polynomial remains valid on the entire positive ray.
We bracket a logarithm by testing the exponential at both endpoints.
-/

noncomputable section

open Real Finset

namespace PrimonConvexity.Bounds

private def radix : ℕ := 64 * scale
private def divisor : ℕ := 3628800 * radix ^ 10

private def numerator (n : ℕ) : ℕ :=
  divisor + 3628800 * n * radix ^ 9 + 1814400 * n ^ 2 * radix ^ 8 +
  604800 * n ^ 3 * radix ^ 7 + 151200 * n ^ 4 * radix ^ 6 +
  30240 * n ^ 5 * radix ^ 5 + 5040 * n ^ 6 * radix ^ 4 +
  720 * n ^ 7 * radix ^ 3 + 90 * n ^ 8 * radix ^ 2 + 10 * n ^ 9 * radix

private def lower (n : ℕ) : ℕ := numerator n * scale / divisor
private def upper (n : ℕ) : ℕ := (numerator n + 2 * n ^ 10) * scale / divisor + 1

private theorem radix_pos : 0 < (radix : ℝ) := by norm_num [radix, scale]

private theorem lower_pos (n : ℕ) : 0 < val (lower n) := by
  have hd : 0 < divisor := by decide
  have h : divisor ≤ numerator n := by unfold numerator; omega
  have hs : 1 ≤ scale := by decide
  have hn : 0 < lower n :=
    Nat.div_pos (h.trans (Nat.le_mul_of_pos_right _ hs)) hd
  simpa using val_strictMono hn

private theorem reduced (n : ℕ) : val n / 64 = (n : ℝ) / radix := by
  simp only [val, radix, Nat.cast_mul, Nat.cast_ofNat]
  ring

private theorem poly_eq (n : ℕ) :
    (numerator n : ℝ) / divisor =
      ∑ m ∈ range 10, (val n / 64) ^ m / (m.factorial : ℝ) := by
  rw [reduced]
  have hr := radix_pos
  unfold numerator divisor
  norm_num [sum_range_succ, Nat.factorial]
  field_simp
  ring

private theorem error_eq (n : ℕ) :
    ((2 * n ^ 10 : ℕ) : ℝ) / divisor = 2 * (val n / 64) ^ 10 / 3628800 := by
  rw [reduced]
  simp only [divisor, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_pow]
  ring

private theorem rescale (a b : ℕ) :
    ((a * scale : ℕ) : ℝ) / b / scale = (a : ℝ) / b := by
  rw [Nat.cast_mul, div_right_comm, mul_div_cancel_right₀ _ scale_pos.ne']

private theorem lower_le (n : ℕ) : val (lower n) ≤ exp (val n / 64) := by
  refine (val_down _ _).trans ?_
  rw [rescale, poly_eq]
  exact sum_le_exp_of_nonneg (div_nonneg (val_nonneg n) (by norm_num)) _

private theorem le_upper {n : ℕ} (hn : n ≤ radix) : exp (val n / 64) ≤ val (upper n) := by
  have hn' : val n / 64 ≤ 1 := by
    rw [reduced, div_le_iff₀ radix_pos, one_mul]
    exact_mod_cast hn
  have ht := exp_bound' (div_nonneg (val_nonneg n) (by norm_num)) hn' (show 0 < 10 by decide)
  refine le_trans ht (le_trans ?_ (val_up _ _))
  rw [rescale, Nat.cast_add, add_div, poly_eq, error_eq]
  apply add_le_add le_rfl
  norm_num [Nat.factorial]
  linarith [show 0 ≤ (val n / 64) ^ 10 by positivity]

def qLo (n : ℕ) : ℕ :=
  if n ≤ radix then scale ^ 65 / (upper n) ^ 64 else 0

def qHi (n : ℕ) : ℕ := scale ^ 65 / (lower n) ^ 64 + 1

private theorem power_eq (a : ℕ) :
    ((scale ^ 65 : ℕ) : ℝ) / ((a ^ 64 : ℕ) : ℝ) / scale = 1 / (val a) ^ 64 := by
  rw [Nat.cast_pow, Nat.cast_pow, div_right_comm, pow_succ,
    mul_div_cancel_right₀ _ scale_pos.ne']
  simp only [val, div_pow, one_div, inv_div]

private theorem q_eq (x : ℝ) : q x = 1 / exp (x / 64) ^ 64 := by
  rw [← exp_nat_mul, q, exp_neg, one_div]
  norm_num
  ring

theorem qLo_le (n : ℕ) : val (qLo n) ≤ q (val n) := by
  unfold qLo
  split
  next h =>
    refine (val_down _ _).trans ?_
    rw [power_eq, q_eq]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (exp_pos _).le (le_upper h) 64)
  next => simpa using (q_pos (val n)).le

theorem le_qHi (n : ℕ) : q (val n) ≤ val (qHi n) := by
  refine le_trans ?_ (val_up _ _)
  rw [power_eq, q_eq]
  exact one_div_le_one_div_of_le (pow_pos (lower_pos n) _)
    (pow_le_pow_left₀ (val_nonneg _) (lower_le n) 64)

def Box.weight (b : Box) : Box := ⟨qLo b.hi, qHi b.lo⟩

theorem Box.Holds.weight {b : Box} {x : ℝ} (h : b.Holds x) : b.weight.Holds (q x) :=
  ⟨(qLo_le _).trans (q_antitone h.2), (q_antitone h.1).trans (le_qHi _)⟩

/-- Test the two inequalities `p exp (-lo) ≥ 1 ≥ p exp (-hi)`. -/
def logTest (p : ℕ) (b : Box) : Bool :=
  decide (scale ≤ p * qLo b.lo) && decide (p * qHi b.hi ≤ scale)

theorem logTest_sound {p : ℕ} {b : Box} (hp : 0 < (p : ℝ)) (h : logTest p b = true) :
    b.Holds (log p) := by
  simp only [logTest, Bool.and_eq_true, decide_eq_true_eq] at h
  have e (n : ℕ) : val (p * n) = (p : ℝ) * val n := by simp [val, mul_div_assoc]
  have h₁ : 1 ≤ (p : ℝ) * val (qLo b.lo) := by
    simpa only [val_scale, e] using val_mono h.1
  have h₂ : (p : ℝ) * val (qHi b.hi) ≤ 1 := by
    simpa only [val_scale, e] using val_mono h.2
  have hl := h₁.trans (mul_le_mul_of_nonneg_left (qLo_le _) hp.le)
  have hu := (mul_le_mul_of_nonneg_left (le_qHi _) hp.le).trans h₂
  rw [q, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), one_mul] at hl
  rw [q, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), one_mul] at hu
  exact ⟨(le_log_iff_exp_le hp).mpr hl, (log_le_iff_le_exp hp).mpr hu⟩

end PrimonConvexity.Bounds
