import PrimonConvexity.Limits
import PrimonConvexity.Scaling

/-! # Strict increase of the bosonic and finite-order capacities -/

noncomputable section
open Set Real

namespace PrimonConvexity

theorem boson_slope_pos {x : ℝ} (hx : 0 < x) : 0 < slope 1 x := by
  let p := fun y => y - 2 + q y * (y + 2)
  have d (y : ℝ) : HasDerivAt p (1 - q y * (y + 1)) y := by
    have h := hasDerivAt_id' y
    refine ((h.sub_const 2).fun_add ((hasDerivAt_q y).fun_mul (h.add_const 2))).congr_deriv ?_
    ring
  have hm : StrictMonoOn p (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
      (fun y _ => (d y).continuousAt.continuousWithinAt)
    rw [interior_Ici]
    intro y hy
    have hp : 0 < y := hy
    rw [(d y).deriv, sub_pos, q, exp_neg, inv_mul_lt_iff₀ (exp_pos _), mul_one]
    exact add_one_lt_exp hp.ne'
  have hp := hm (show (0 : ℝ) ∈ Ici 0 by simp) (mem_Ici.mpr hx.le) hx
  have h0 : p 0 = 0 := by norm_num [p, q]
  have hd := den_pos (a := 1) le_rfl hx
  have he := q_pos x
  rw [slope, one_mul]
  exact mul_pos (by positivity) (h0.symm.trans_lt hp)

theorem bosonic_finite_strictMono {k : ℕ} (hk : 1 ≤ k) : StrictMonoOn (CBFin k) (Ioc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    (fun _ ht => (hasDerivAt_CBFin k ht.1).continuousAt.continuousWithinAt)
  intro t ht
  have hp : 0 < t := (show t ∈ Ioc (0 : ℝ) 1 from interior_subset ht).1
  rw [(hasDerivAt_CBFin k hp).deriv]
  exact mul_pos (inv_pos.mpr hp) (prefixSum_pos hk
    (fun i => boson_slope_pos (mul_pos (inv_pos.mpr hp) (energy_pos i))))

theorem bosonic_limit_deriv_pos {T : ℝ} (ht : T ∈ Ioo (0 : ℝ) 1) : 0 < deriv CB T := by
  have hβ := (one_lt_inv₀ ht.1).mpr ht.2
  have hp (i : ℕ) := boson_slope_pos (mul_pos (inv_pos.mpr ht.1) (energy_pos i))
  rw [(hasDerivAt_CB ht).deriv]
  exact mul_pos (inv_pos.mpr ht.1) ((prefixSum_pos (k := 1) (by decide) hp).trans_le
    (prefix_le_series (slope_decays le_rfl) hβ (fun i _ => (hp i).le)))

theorem bosonic_limit_strictMono : StrictMonoOn CB (Ioo 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun _ ht => (hasDerivAt_CB ht).continuousAt.continuousWithinAt)
    (fun _ ht => bosonic_limit_deriv_pos (interior_subset ht))

theorem mfree_deriv_pos {m : ℕ} (hm : 2 ≤ m) {T : ℝ} (ht : T ∈ Ioo (0 : ℝ) 1) :
    0 < deriv (Cm m) T := by
  have he : 1 < (m : ℝ) := by linarith [order_ge_two hm]
  have hs := scaled_temperature hm ht
  have h := bosonic_limit_strictConvex.strictMonoOn_deriv
    (fun _ h => (hasDerivAt_CB h).differentiableAt) hs ht (div_lt_self ht.1 he)
  rw [(hasDerivAt_Cm hm ht).deriv, sub_pos]
  exact (div_lt_self (bosonic_limit_deriv_pos hs) he).trans h

theorem mfree_strictMono {m : ℕ} (hm : 2 ≤ m) : StrictMonoOn (Cm m) (Ioo 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun _ ht => (hasDerivAt_Cm hm ht).continuousAt.continuousWithinAt)
    (fun _ ht => mfree_deriv_pos hm (interior_subset ht))

end PrimonConvexity
