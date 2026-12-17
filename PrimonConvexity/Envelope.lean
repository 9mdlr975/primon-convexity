import Mathlib.Analysis.Convex.Deriv
import PrimonConvexity.Bounds.Bands

/-!
# A single envelope for every higher order

Write `B` for the normalized boson curvature. For `y ≥ 6` we have
`B(y) ≤ E(y) = 1.1 y² (y - 3)² exp(-y)`, and `E` is decreasing there.
On `[1.5,6]`, a short interval certificate shows `B(y) < 0.8 < E(6)`.
Thus `E(max 6 (3x))` works uniformly for every argument `y ≥ 3x ≥ 2`.
-/

noncomputable section

open Real Set

namespace PrimonConvexity

theorem hasDerivAt_envelope (x : ℝ) :
    HasDerivAt envelope (-(11 * x * (x - 3) * (x - 1) * (x - 6) * q x) / 10) x := by
  have h := hasDerivAt_id' x
  refine (((((h.fun_pow 2).fun_mul ((h.sub_const 3).fun_pow 2)).fun_mul
    (hasDerivAt_q x)).const_mul 11).div_const 10).congr_deriv ?_
  norm_num
  ring

theorem envelope_antitone : AntitoneOn envelope (Ici 6) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun x _ => (hasDerivAt_envelope x).continuousAt.continuousWithinAt)
    (fun x _ => (hasDerivAt_envelope x).differentiableAt.differentiableWithinAt)
  intro x hx
  have h : 6 ≤ x := interior_subset hx
  have h1 : 0 ≤ x - 1 := by linarith
  have h2 : 0 ≤ x - 3 := by linarith
  have h3 : 0 ≤ x - 6 := by linarith
  have hx0 : 0 < x := by linarith
  have hq := q_pos x
  rw [(hasDerivAt_envelope x).deriv, neg_div]
  exact neg_nonpos.mpr (by positivity)

private theorem envelope_six : 4 / 5 < envelope 6 := by
  have h : exp 6 < 410 := by
    calc
      _ = exp 1 ^ 6 := by rw [← exp_nat_mul]; norm_num
      _ ≤ (2.72 : ℝ) ^ 6 := pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _
      _ < _ := by norm_num
  rw [envelope, q, exp_neg]
  have hp := exp_pos 6
  field_simp
  linarith

private theorem bend_small {x : ℝ} (h1 : 1.5 ≤ x) (h2 : x ≤ 6) : bend 1 x < 4 / 5 := by
  have hc : Bounds.grid (fun B => (Bounds.bosonBend B).opposite)
      1500000 6000000 40 0 800000 = true := by decide +kernel
  have h := Bounds.grid_sound (by decide) hc
    (by norm_num [Bounds.read] at h1 ⊢; exact h1 : Bounds.read 1500000 ≤ x)
    (by norm_num [Bounds.read]; exact h2)
    (fun _ hb => (Bounds.bosonBend_sound hb (by linarith)).opposite)
  norm_num [Bounds.read] at h
  linarith

private theorem numerator_upper {x : ℝ} (hx : 6 ≤ x) :
    x ^ 2 - 6 * x + 6 + q x * (4 * x ^ 2 - 12) + q x ^ 2 * (x ^ 2 + 6 * x + 6) ≤
      11 / 10 * (x - 3) ^ 2 * (1 - q x) ^ 4 := by
  have hq : q x ≤ 1 / 300 :=
    (q_bound_nat (n := 6) (by simpa using hx : ((6 : ℕ) : ℝ) ≤ x)).trans (by norm_num)
  have hq0 := q_pos x
  have h1 : 4 * x ^ 2 - 12 ≤ 16 * (x - 3) ^ 2 := by nlinarith [sq_nonneg (x - 6)]
  have h2 : x ^ 2 + 6 * x + 6 ≤ 12 * (x - 3) ^ 2 := by nlinarith [sq_nonneg (x - 6)]
  have h3 := mul_le_mul hq h1 (by nlinarith) (by norm_num)
  have h4 := mul_le_mul (pow_le_pow_left₀ hq0.le hq 2) h2 (by nlinarith) (by positivity)
  have hd := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 299 / 300)
    (show 299 / 300 ≤ 1 - q x by linarith) 4
  have h5 := mul_le_mul_of_nonneg_left hd (sq_nonneg (x - 3))
  linarith only [h3, h4, h5, sq_nonneg (x - 3)]

theorem bend_le_envelope {x : ℝ} (hx : 6 ≤ x) : bend 1 x ≤ envelope x := by
  have hq := q_pos x
  have hd : 0 < 1 - q x := sub_pos.mpr (q_lt_one (by linarith))
  rw [bend, den, one_mul, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hd 4), envelope]
  refine (mul_le_mul_of_nonneg_left (numerator_upper hx) (by positivity : 0 ≤ x ^ 2 * q x)).trans_eq ?_
  ring

theorem bend_le_scaled_envelope {z y : ℝ} (hz : 1.5 ≤ z) (hy : z ≤ y) :
    bend 1 y ≤ envelope (max 6 z) := by
  rcases le_total y 6 with h | h
  · rw [max_eq_left (hy.trans h)]
    exact (bend_small (hz.trans hy) h).le.trans envelope_six.le
  · exact (bend_le_envelope h).trans
      (envelope_antitone (mem_Ici.mpr (le_max_left _ _)) (mem_Ici.mpr h) (max_le h hy))

/-- Uniform in the second argument, so integrality of the scale is unnecessary. -/
theorem floorBend_le {x y : ℝ} (hx : 2 / 3 ≤ x) (hy : 3 * x ≤ y) :
    floorBend x ≤ bend 1 x - bend 1 y :=
  sub_le_sub_left (bend_le_scaled_envelope (by linarith) hy) _

theorem floorBend_pos {x : ℝ} (hx : 5 ≤ x) : 0 < floorBend x := by
  have hp : 0 < x := by linarith
  have hq := q_pos x
  have h₂ := pow_le_pow_left₀ hq.le (q_le_cent hx) 2
  have h₃ : q (3 * x) = q x ^ 3 := by
    rw [q, q, ← exp_nat_mul]
    norm_num
  have hs : (3 * x - 3) ^ 2 ≤ (3 * x) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  rw [floorBend, sub_pos, max_eq_right (by linarith : 6 ≤ 3 * x)]
  refine lt_of_lt_of_le ?_ (boson_bend_lower hx)
  rw [envelope, h₃]
  calc
    _ ≤ 11 * ((3 * x) ^ 2 * (3 * x) ^ 2 * q x ^ 3) / 10 := by gcongr
    _ = (x ^ 4 * q x) * (891 / 10 * q x ^ 2) := by ring
    _ < (x ^ 4 * q x) * (1 / 25) :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    _ = _ := by ring

end PrimonConvexity
