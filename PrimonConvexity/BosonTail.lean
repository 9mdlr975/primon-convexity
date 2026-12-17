import PrimonConvexity.Limits
import PrimonConvexity.Envelope

/-!
# Uniform control of the cold bosonic tail

For inverse temperature `β ≥ s` and energy `y ≥ L`, the physical curvature
of a sufficiently cold mode is at most
`1.1 s⁶ L⁴ exp(-(s-2)L) / p²`. We bound the sum of the reciprocals of
the squares by a telescoping difference, including the case of an empty
computed prefix.
-/

noncomputable section

open Set Real Filter

namespace PrimonConvexity

private theorem power_weight_antitone (n : ℕ) :
    AntitoneOn (fun x : ℝ => x ^ (n + 1) * q x) (Ici ((n : ℝ) + 1)) := by
  have d (x : ℝ) : HasDerivAt (fun y => y ^ (n + 1) * q y)
      (x ^ n * q x * ((n : ℝ) + 1 - x)) x := by
    refine (((hasDerivAt_id' x).fun_pow (n + 1)).fun_mul (hasDerivAt_q x)).congr_deriv ?_
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ]
    ring
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun x _ => (d x).continuousAt.continuousWithinAt)
    (fun x _ => (d x).differentiableAt.differentiableWithinAt)
  intro x hx
  have h : (n : ℝ) + 1 ≤ x := interior_subset hx
  have hx0 : 0 ≤ x := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  rw [(d x).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) (q_pos x).le) (sub_nonpos.mpr h)

private theorem scale_decay {β s y : ℝ} (h : s ≤ β) (hy : 0 < y) (hs : 6 ≤ s * y) :
    β ^ 2 * ((β * y) ^ 4 * q (β * y)) ≤ s ^ 2 * ((s * y) ^ 4 * q (s * y)) := by
  have he := mul_le_mul_of_nonneg_right h hy.le
  have hh := power_weight_antitone 5
    (show s * y ∈ Ici ((5 : ℕ) + (1 : ℝ)) by norm_num; exact hs)
    (show β * y ∈ Ici ((5 : ℕ) + (1 : ℝ)) by norm_num; exact hs.trans he) he
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hy)).mp
  exact le_of_eq_of_le (by ring : _ = (β * y) ^ 6 * q (β * y)) (hh.trans_eq (by ring))

private theorem energy_decay {a y L : ℝ} (ha : 0 < a) (h : L ≤ y) (hv : 4 ≤ a * L) :
    y ^ 4 * q (a * y) ≤ L ^ 4 * q (a * L) := by
  have he := mul_le_mul_of_nonneg_left h ha.le
  have hh := power_weight_antitone 3
    (show a * L ∈ Ici ((3 : ℕ) + (1 : ℝ)) by norm_num; exact hv)
    (show a * y ∈ Ici ((3 : ℕ) + (1 : ℝ)) by norm_num; exact hv.trans he) he
  apply (mul_le_mul_iff_right₀ (pow_pos ha 4)).mp
  exact le_of_eq_of_le (by ring : _ = (a * y) ^ 4 * q (a * y)) (hh.trans_eq (by ring))

private theorem single_upper {x : ℝ} (hx : 6 ≤ x) : bend 1 x ≤ 11 / 10 * (x ^ 4 * q x) := by
  have h := pow_le_pow_left₀ (by linarith : 0 ≤ x - 3) (by linarith : x - 3 ≤ x) 2
  have hq := q_pos x
  refine (bend_le_envelope hx).trans ?_
  rw [envelope]
  calc
    _ ≤ 11 * (x ^ 2 * x ^ 2 * q x) / 10 := by gcongr
    _ = _ := by ring

private theorem split_weight (s : ℝ) (i : ℕ) :
    q (s * energy i) = q ((s - 2) * energy i) / (prime i : ℝ) ^ 2 := by
  have he : exp (2 * energy i) = (prime i : ℝ) ^ 2 := by
    rw [two_mul, exp_add, energy, exp_log (prime_pos _), sq]
  rw [← he, q, q, ← exp_sub]
  congr 1
  ring

private theorem physical_tail_mode {β s L C : ℝ} (hs : 2 < s) (hβ : s ≤ β)
    (hx : 6 ≤ s * L) (hx' : 4 ≤ (s - 2) * L)
    (hC : 11 / 10 * s ^ 6 * L ^ 4 * q ((s - 2) * L) ≤ C)
    (i : ℕ) (hi : L ≤ energy i) :
    β ^ 2 * bend 1 (β * energy i) ≤ C / (prime i : ℝ) ^ 2 := by
  let y := energy i
  have hy : 0 < y := energy_pos i
  have hs0 : 0 < s := by linarith
  have hv := hx.trans (mul_le_mul_of_nonneg_left hi hs0.le)
  have hw := hv.trans (mul_le_mul_of_nonneg_right hβ hy.le)
  have hE := energy_decay (sub_pos.mpr hs) hi hx'
  have hp := prime_pos i
  calc
    _ ≤ β ^ 2 * (11 / 10 * ((β * y) ^ 4 * q (β * y))) :=
      mul_le_mul_of_nonneg_left (single_upper hw) (sq_nonneg β)
    _ = 11 / 10 * (β ^ 2 * ((β * y) ^ 4 * q (β * y))) := by ring
    _ ≤ 11 / 10 * (s ^ 2 * ((s * y) ^ 4 * q (s * y))) :=
      mul_le_mul_of_nonneg_left (scale_decay hβ hy hv) (by norm_num)
    _ = 11 / 10 * s ^ 6 * (y ^ 4 * q ((s - 2) * y)) / (prime i : ℝ) ^ 2 := by
      unfold y
      rw [split_weight s i]
      ring
    _ ≤ C / (prime i : ℝ) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ 11 / 10 * s ^ 6)).trans
        (by rw [← mul_assoc]; exact hC)

private theorem quadratic_step {a b C : ℝ} (ha : 1 < a) (h : a + 1 ≤ b) (hc : 0 ≤ C) :
    C / a ^ 2 + C / (b - 1) ≤ C / (a - 1) := by
  have ha0 := zero_lt_one.trans ha
  have hh := div_le_div_of_nonneg_left hc ha0 (by linarith : a ≤ b - 1)
  refine (add_le_add le_rfl hh).trans ?_
  have hp : 0 < a - 1 := by linarith
  field_simp
  linarith

theorem boson_tail_bound {β s L C : ℝ} {k : ℕ} (hs : 2 < s) (hβ : s ≤ β)
    (hx : 6 ≤ s * L) (hx' : 4 ≤ (s - 2) * L) (hL : L ≤ energy k) (hc : 0 ≤ C)
    (hC : 11 / 10 * s ^ 6 * L ^ 4 * q ((s - 2) * L) ≤ C) :
    β ^ 2 * series (bend 1) β ≤
      β ^ 2 * prefixSum (bend 1) k β + C / ((prime k : ℝ) - 1) := by
  have hprime (i : ℕ) : 1 < (prime i : ℝ) := by
    exact_mod_cast (show 1 < prime i from prime_ge_two i)
  have bound (n : ℕ) (hn : k ≤ n) :
      β ^ 2 * prefixSum (bend 1) n β + C / ((prime n : ℝ) - 1) ≤
        β ^ 2 * prefixSum (bend 1) k β + C / ((prime k : ℝ) - 1) := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have h : (prime n : ℝ) + 1 ≤ prime (n + 1) := by
        exact_mod_cast Nat.succ_le_of_lt (prime_strictMono (Nat.lt_succ_self n))
      have ht := physical_tail_mode hs hβ hx hx' hC n (hL.trans (energy_mono hn))
      have he : prefixSum (bend 1) (n + 1) β = prefixSum (bend 1) n β +
          bend 1 (β * energy n) := Finset.sum_range_succ _ _
      rw [he, mul_add]
      linarith only [ht, ih, quadratic_step (hprime n) h hc]
  have hb : 1 < β := by linarith
  apply le_of_tendsto ((tendsto_prefix (bend_decays le_rfl) hb).const_mul (β ^ 2))
  filter_upwards [eventually_ge_atTop k] with n hn
  exact (le_add_of_nonneg_right (div_nonneg hc (sub_nonneg.mpr (hprime n).le))).trans (bound n hn)

end PrimonConvexity
