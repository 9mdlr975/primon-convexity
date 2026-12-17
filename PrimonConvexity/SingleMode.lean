import PrimonConvexity.Defs

/-!
# Differentiation of one mode

`slope` and `bend` use dimensionless energy. Extracting the strictly positive
powers of inverse temperature makes the later sign tests uniform.
-/

noncomputable section

open Real

namespace PrimonConvexity

def logMode (a x : ℝ) : ℝ := -a * log (den a x)
def occupation (a x : ℝ) : ℝ := -q x / den a x
def variance (a x : ℝ) : ℝ := q x / den a x ^ 2

/-- Logarithmic derivative in inverse temperature of the normalized
curvature, in the sense of the operator `x d/dx`. -/
def drift (a x : ℝ) : ℝ :=
  x ^ 2 * q x / den a x ^ 5 *
    (-x ^ 3 + 10 * x ^ 2 - 24 * x + 12 +
      a * q x * (-11 * x ^ 3 + 30 * x ^ 2 + 24 * x - 36) +
      (a * q x) ^ 2 * (-11 * x ^ 3 - 30 * x ^ 2 + 24 * x + 36) +
      (a * q x) ^ 3 * (-x ^ 3 - 10 * x ^ 2 - 24 * x - 12))

variable {a x : ℝ}

theorem hasDerivAt_q (x : ℝ) : HasDerivAt q (-q x) x := by
  unfold q
  simpa using (hasDerivAt_id' x).fun_neg.exp

theorem hasDerivAt_den (a x : ℝ) : HasDerivAt (den a) (a * q x) x := by
  unfold den
  simpa using ((hasDerivAt_q x).const_mul a).const_sub 1

theorem hasDerivAt_logMode (ha : a ≤ 1) (ha' : a ^ 2 = 1) (hx : 0 < x) :
    HasDerivAt (logMode a) (occupation a x) x := by
  refine (((hasDerivAt_den a x).log (den_pos ha hx).ne').const_mul (-a)).congr_deriv ?_
  unfold occupation
  linear_combination -q x / den a x * ha'

theorem hasDerivAt_occupation (ha : a ≤ 1) (hx : 0 < x) :
    HasDerivAt (occupation a) (variance a x) x := by
  refine ((hasDerivAt_q x).fun_neg.fun_div (hasDerivAt_den a x)
    (den_pos ha hx).ne').congr_deriv ?_
  unfold variance den
  ring

theorem hasDerivAt_mode (ha : a ≤ 1) (hx : 0 < x) :
    HasDerivAt (mode a) (-(slope a x) / x) x := by
  have hd := den_pos ha hx
  refine ((((hasDerivAt_id' x).fun_pow 2).fun_mul (hasDerivAt_q x)).fun_div
    ((hasDerivAt_den a x).fun_pow 2) (by positivity)).congr_deriv ?_
  unfold slope
  norm_num
  field_simp
  unfold den
  ring

theorem hasDerivAt_slope (ha : a ≤ 1) (hx : 0 < x) :
    HasDerivAt (slope a) (-(bend a x + slope a x) / x) x := by
  have hd := den_pos ha hx
  have h := hasDerivAt_id' x
  have r := hasDerivAt_q x
  refine ((((h.fun_pow 2).fun_mul r).fun_div ((hasDerivAt_den a x).fun_pow 3)
    (by positivity)).fun_mul ((h.sub_const 2).fun_add
    ((r.const_mul a).fun_mul (h.add_const 2)))).congr_deriv ?_
  unfold slope bend
  norm_num
  field_simp
  unfold den
  ring

theorem hasDerivAt_bend (ha : a ≤ 1) (hx : 0 < x) :
    HasDerivAt (bend a) (drift a x / x) x := by
  have hd := den_pos ha hx
  have h := hasDerivAt_id' x
  have r := hasDerivAt_q x
  have p := h.fun_pow 2
  have d := r.const_mul a
  have t := h.const_mul 6
  refine (((p.fun_mul r).fun_div ((hasDerivAt_den a x).fun_pow 4)
    (by positivity)).fun_mul ((((p.fun_sub t).add_const 6).fun_add
    (d.fun_mul ((p.const_mul 4).sub_const 12))).fun_add
    ((d.fun_pow 2).fun_mul ((p.fun_add t).add_const 6)))).congr_deriv ?_
  unfold drift
  norm_num
  field_simp
  unfold den
  ring

variable {T L β : ℝ}

theorem hasDerivAt_logFactor (ha : a ≤ 1) (ha' : a ^ 2 = 1) (hL : 0 < L) (hβ : 0 < β) :
    HasDerivAt (fun b => logMode a (b * L)) (occupation a (β * L) * L) β := by
  simpa [Function.comp_def] using
    (hasDerivAt_logMode ha ha' (mul_pos hβ hL)).comp β ((hasDerivAt_id' β).mul_const L)

theorem hasDerivAt_meanFactor (ha : a ≤ 1) (hL : 0 < L) (hβ : 0 < β) :
    HasDerivAt (fun b => occupation a (b * L) * L) (variance a (β * L) * L ^ 2) β := by
  simpa [Function.comp_def, sq, mul_assoc] using
    ((hasDerivAt_occupation ha (mul_pos hβ hL)).comp β
      ((hasDerivAt_id' β).mul_const L)).mul_const L

theorem mode_eq_variance (a β L : ℝ) :
    mode a (β * L) = β ^ 2 * (variance a (β * L) * L ^ 2) := by
  unfold mode variance
  ring

theorem hasDerivAt_capacityFactor (ha : a ≤ 1) (hL : 0 < L) (hT : 0 < T) :
    HasDerivAt (fun t => mode a (t⁻¹ * L)) (T⁻¹ * slope a (T⁻¹ * L)) T := by
  refine ((hasDerivAt_mode ha (mul_pos (inv_pos.mpr hT) hL)).comp T
    ((hasDerivAt_inv hT.ne').mul_const L)).congr_deriv ?_
  field_simp

theorem hasDerivAt_slopeFactor (ha : a ≤ 1) (hL : 0 < L) (hT : 0 < T) :
    HasDerivAt (fun t => t⁻¹ * slope a (t⁻¹ * L)) ((T⁻¹) ^ 2 * bend a (T⁻¹ * L)) T := by
  have h := hasDerivAt_inv hT.ne'
  refine (h.fun_mul ((hasDerivAt_slope ha (mul_pos (inv_pos.mpr hT) hL)).comp T
    (h.mul_const L))).congr_deriv ?_
  simp only [Function.comp_apply]
  field_simp
  ring

theorem hasDerivAt_bendFactor (ha : a ≤ 1) (hL : 0 < L) (hβ : 0 < β) :
    HasDerivAt (fun b => bend a (b * L)) (β⁻¹ * drift a (β * L)) β := by
  refine ((hasDerivAt_bend ha (mul_pos hβ hL)).comp β
    ((hasDerivAt_id' β).mul_const L)).congr_deriv ?_
  field_simp

end PrimonConvexity
