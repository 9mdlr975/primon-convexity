import PrimonConvexity.Bounds.Bands
import Mathlib.Analysis.Convex.Deriv

/-! # Derivative certificates for normalized bosonic curvature -/

noncomputable section

namespace PrimonConvexity

theorem prefix_bend_deriv (k : ℕ) {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (prefixSum (bend 1) k) (β⁻¹ * prefixSum (drift 1) k β) β := by
  unfold prefixSum
  rw [Finset.mul_sum]
  exact HasDerivAt.fun_sum (fun i _ => hasDerivAt_bendFactor le_rfl (energy_pos i) hβ)

namespace Bounds

open Box

def bosonDrift (b : Box) : Span :=
  let r := b.weight
  let factor := ((b.pow 2).mul r).div (((const 1).cut r).pow 5)
  let u := b.times 24
  let v := (b.pow 2).times 10
  let w := b.pow 3
  let p := (((v.add (const 12)).add (r.mul ((v.times 3).add u))).add
    ((r.pow 2).mul (u.add (const 36))))
  let n := (((w.add u).add (r.mul ((w.times 11).add (const 36)))).add
    ((r.pow 2).mul ((w.times 11).add (v.times 3)))).add
    ((r.pow 3).mul (((w.add v).add u).add (const 12)))
  (Span.mk p n).mul factor

theorem encloses_bosonDrift : Encloses bosonDrift (drift 1) := by
  intro x b h hx
  have r := h.weight
  have hq : q x ≤ 3 / 5 := by
    rw [q, Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp x]
  have hd : val 1 ≤ (1 - q x) ^ 5 :=
    le_trans (by norm_num [val, scale] : val 1 ≤ (2 / 5 : ℝ) ^ 5)
      (pow_le_pow_left₀ (by norm_num) (by linarith : 2 / 5 ≤ 1 - q x) _)
  have f := ((h.pow 2).mul r).div (((const_holds 1).sub r (by norm_num; linarith)).pow 5)
    (by simpa using hd)
  have u := h.times 24
  have v := (h.pow 2).times 10
  have w := h.pow 3
  have p := ((v.add (const_holds 12)).add (r.mul ((v.times 3).add u))).add
    ((r.pow 2).mul (u.add (const_holds 36)))
  have n := (((w.add u).add (r.mul ((w.times 11).add (const_holds 36)))).add
    ((r.pow 2).mul ((w.times 11).add (v.times 3)))).add
    ((r.pow 3).mul (((w.add v).add u).add (const_holds 12)))
  convert! (Span.diff p n).mul f using 1
  simp only [Nat.cast_ofNat, Nat.cast_one, drift, den]
  ring

/-- At inverse temperatures slightly below one, check the lower bound on
the dimensionless energy directly. -/
theorem aggregate_wall {F : Box → Span} {f : ℝ → ℝ} (hf : Encloses F f)
    {B : Box} {β : ℝ} {k : ℕ} (h : B.Holds β) (hβ : 0.99 ≤ β) (hk : k ≤ 1250) :
    (aggregate F B k).Holds (prefixSum f k β) := by
  induction k with
  | zero =>
    simpa [prefixSum, aggregate] using Span.diff (Box.const_holds 0) (Box.const_holds 0)
  | succ k ih =>
    rw [aggregate, prefixSum, Finset.sum_range_succ]
    apply (ih (by omega)).plus
    apply hf (h.mul (row_sound hk).2)
    nlinarith [energy_lower k]

end Bounds

/-- Beyond seven the cubic and all three exponential corrections are negative. -/
theorem boson_drift_neg {x : ℝ} (hx : 7 ≤ x) : drift 1 x < 0 := by
  have hp : 0 < x := by linarith
  have hd := den_pos (a := 1) le_rfl hp
  have hq := q_pos x
  have hs : 7 * x ≤ x ^ 2 := by nlinarith
  have hc : 7 * x ^ 2 ≤ x ^ 3 := by nlinarith [mul_le_mul_of_nonneg_right hx (sq_nonneg x)]
  have h₀ : -x ^ 3 + 10 * x ^ 2 - 24 * x + 12 < 0 := by
    have h := mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg (x - 7))
    linarith [sq_nonneg (x - 7)]
  have h₁ : -11 * x ^ 3 + 30 * x ^ 2 + 24 * x - 36 < 0 := by linarith
  have h₂ : -11 * x ^ 3 - 30 * x ^ 2 + 24 * x + 36 < 0 := by linarith
  have h₃ : -x ^ 3 - 10 * x ^ 2 - 24 * x - 12 < 0 := by linarith
  rw [drift]
  exact mul_neg_of_pos_of_neg (by positivity)
    (add_neg (add_neg (add_neg h₀ (mul_neg_of_pos_of_neg (by positivity) h₁))
      (mul_neg_of_pos_of_neg (by positivity) h₂)) (mul_neg_of_pos_of_neg (by positivity) h₃))

theorem boson_bend_decreasing : StrictAntiOn (bend 1) (Set.Ici 7) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
    (fun x hx => (hasDerivAt_bend le_rfl (lt_of_lt_of_le (by norm_num) hx)).continuousAt.continuousWithinAt)
  intro x hx
  have he : 7 ≤ x := interior_subset hx
  have hp : 0 < x := by linarith
  rw [(hasDerivAt_bend le_rfl hp).deriv]
  exact div_neg_of_neg_of_pos (boson_drift_neg he) hp

end PrimonConvexity
