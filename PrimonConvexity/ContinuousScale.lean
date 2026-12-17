import PrimonConvexity.Bounds.ScaleLower
import PrimonConvexity.Bounds.ScaleUpper
import PrimonConvexity.Bounds.ScaleWarm
import PrimonConvexity.Scaling

/-!
# The sharp continuous scale

For β > 1 write B(β) for normalized bosonic curvature. The admissible
scales satisfy B(sβ) ≤ B(β) for every β. Below the certified lower endpoint
a power of s carries a fixed witness into a region of strictly higher B.
Above it, the warm comparison and the decreasing ray imply upward closure.
Continuity in s includes the infimum even at a possible tangency.
-/

noncomputable section
open Set Filter
open scoped Topology

namespace PrimonConvexity

/-- Real dilation of the infinite bosonic gas. -/
def Cs (s T : ℝ) := CB T - CB (T / s)

variable {s T β : ℝ}

private theorem scaled_mem (hs : 1 < s) (ht : T ∈ Ioo (0 : ℝ) 1) :
    T / s ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos ht.1 (zero_lt_one.trans hs), (div_lt_one (zero_lt_one.trans hs)).mpr (ht.2.trans hs)⟩

theorem hasDerivAt_Cs (hs : 1 < s) (ht : T ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (Cs s) (deriv CB T - deriv CB (T / s) / s) T := by
  have h := (hasDerivAt_CB (scaled_mem hs ht)).differentiableAt.hasDerivAt.comp T
    ((hasDerivAt_id' T).div_const s)
  exact ((hasDerivAt_CB ht).differentiableAt.hasDerivAt.fun_sub h).congr_deriv (by ring)

theorem hasDerivAt_deriv_Cs (hs : 1 < s) (ht : T ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv (Cs s))
      (T⁻¹ ^ 2 * (series (bend 1) T⁻¹ - series (bend 1) (s * T⁻¹))) T := by
  have h := ((hasDerivAt_deriv_CB (scaled_mem hs ht)).comp T
    ((hasDerivAt_id' T).div_const s)).div_const s
  refine (((hasDerivAt_deriv_CB ht).fun_sub h).congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [inv_div, div_eq_mul_inv s T]
    have := zero_lt_one.trans hs
    field_simp
  · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with t h using (hasDerivAt_Cs hs h).deriv

private def Admissible (s : ℝ) := ∀ β : ℝ, 1 < β → series (bend 1) (s * β) ≤ series (bend 1) β

private theorem excluded (hs : 1 < s) (hu : s ≤ 2.39291) : ¬ Admissible s := by
  intro h
  have iterate (n : ℕ) : series (bend 1) (s ^ n * 4.255603) ≤ series (bend 1) 4.255603 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact (h _ (by linarith [one_le_pow₀ hs.le (n := n)])).trans ih
  have step (n : ℕ) (hl : 1.4 ≤ s ^ n) (hr : s ^ n ≤ 2.39291) : False :=
    (Bounds.above_witness (β := s ^ n * 4.255603) (by linarith) (by linarith)).not_ge (iterate n)
  rcases le_total 1.4 s with he | he
  · exact step 1 (by simpa using he) (by simpa using hu)
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near (by norm_num : (1 : ℝ) ≤ 1.4) hs
  apply step (n + 1) hn'.le
  rw [pow_succ]
  exact (mul_le_mul hn he (zero_lt_one.trans hs).le (by norm_num)).trans (by norm_num)

private theorem upper_admissible : Admissible 2.392929 := by
  intro b hb
  rcases le_total b 3.4 with h | h
  · exact (Bounds.scale_warm (by norm_num) hb h).le
  rcases le_total b 8.1 with h' | h'
  · exact (Bounds.scale_upper_middle h h').le
  exact Bounds.normalized_decreasing.antitoneOn h' (show 8.1 ≤ 2.392929 * b by linarith)
    (by linarith)

private def scales := {s : ℝ | 2.39 ≤ s ∧ Admissible s}

/-- The least scale above one with nonnegative curvature everywhere. -/
def sStar : ℝ := sInf scales

private theorem least_scale : IsLeast scales sStar := by
  have hn : scales.Nonempty := ⟨2.392929, by norm_num, upper_admissible⟩
  have hb : BddBelow scales := ⟨2.39, fun _ h => h.1⟩
  have hl : 2.39 ≤ sStar := le_csInf hn (fun _ h => h.1)
  refine ⟨⟨hl, ?_⟩, fun _ h => csInf_le hb h⟩
  intro b h
  have hc : ContinuousAt (fun t => series (bend 1) (t * b)) sStar :=
    (series_bend_deriv le_rfl (by nlinarith : 1 < sStar * b)).continuousAt.comp (f := fun t => t * b)
      (continuousAt_id.mul continuousAt_const)
  exact ContinuousWithinAt.closure_le (csInf_mem_closure hn hb) hc.continuousWithinAt
    continuousWithinAt_const (fun _ ht => ht.2 b h)

theorem sStar_bracket : sStar ∈ Ioo 2.39291 2.39293 := by
  have h := least_scale
  exact ⟨lt_of_not_ge (fun hu => excluded (by linarith [h.1.1]) hu h.1.2),
    lt_of_le_of_lt (h.2 (show (2.392929 : ℝ) ∈ scales from ⟨by norm_num, upper_admissible⟩))
      (by norm_num)⟩

private theorem scale_strict (hs : sStar < s) (hb : 1 < β) :
    series (bend 1) (s * β) < series (bend 1) β := by
  have hl := sStar_bracket.1
  rcases le_total β 3.4 with h | h
  · exact Bounds.scale_warm (by linarith) hb h
  have h1 : 8.1 ≤ sStar * β := by nlinarith
  have h2 := mul_lt_mul_of_pos_right hs (zero_lt_one.trans hb)
  exact (Bounds.normalized_decreasing h1 (h1.trans h2.le) h2).trans_le (least_scale.1.2 β hb)

theorem scale_deriv2_pos (hs : sStar < s) (ht : T ∈ Ioo (0 : ℝ) 1) :
    0 < deriv (deriv (Cs s)) T := by
  rw [(hasDerivAt_deriv_Cs (by linarith [sStar_bracket.1] : 1 < s) ht).deriv]
  exact mul_pos (pow_pos (inv_pos.mpr ht.1) _) (sub_pos.mpr
    (scale_strict hs ((one_lt_inv₀ ht.1).mpr ht.2)))

theorem scale_strictConvex (hs : sStar < s) : StrictConvexOn ℝ (Ioo 0 1) (Cs s) :=
  strictConvexOn_of_deriv2_pos' (convex_Ioo _ _)
    (fun _ ht => (hasDerivAt_Cs (by linarith [sStar_bracket.1] : 1 < s) ht).continuousAt.continuousWithinAt)
    (fun _ ht => scale_deriv2_pos hs ht)

theorem scale_negative (hs : 1 < s) (hu : s < sStar) :
    ∃ T ∈ Ioo (0 : ℝ) 1, deriv (deriv (Cs s)) T < 0 := by
  have h : ¬ Admissible s := by
    intro ha
    rcases le_total s 2.39291 with he | he
    · exact excluded hs he ha
    exact hu.not_ge (least_scale.2 (show s ∈ scales from ⟨by linarith, ha⟩))
  unfold Admissible at h
  push Not at h
  obtain ⟨b, hb, he⟩ := h
  have hp := zero_lt_one.trans hb
  have ht : b⁻¹ ∈ Ioo (0 : ℝ) 1 := ⟨inv_pos.mpr hp, (inv_lt_one₀ hp).mpr hb⟩
  refine ⟨_, ht, ?_⟩
  rw [(hasDerivAt_deriv_Cs hs ht).deriv, inv_inv]
  exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr he)

theorem scale_convex_iff (hs : 1 < s) : ConvexOn ℝ (Ioo 0 1) (Cs s) ↔ sStar ≤ s := by
  constructor
  · intro h
    by_contra! hu
    obtain ⟨t, ht, hn⟩ := scale_negative hs hu
    have hm := h.monotoneOn_deriv (fun _ he => (hasDerivAt_Cs hs he).differentiableAt)
    apply hn.not_ge
    rw [← derivWithin_of_mem_nhds (Ioo_mem_nhds ht.1 ht.2)]
    exact hm.derivWithin_nonneg
  · intro he
    rcases he.eq_or_lt with he | he
    · subst s
      apply convexOn_of_deriv2_nonneg' (convex_Ioo _ _)
        (fun _ ht => (hasDerivAt_Cs hs ht).differentiableAt.differentiableWithinAt)
        (fun _ ht => (hasDerivAt_deriv_Cs hs ht).differentiableAt.differentiableWithinAt)
      intro t ht
      change 0 ≤ deriv (deriv (Cs sStar)) t
      rw [(hasDerivAt_deriv_Cs hs ht).deriv]
      exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (least_scale.1.2 _ ((one_lt_inv₀ ht.1).mpr ht.2)))
    · exact (scale_strictConvex he).convexOn

/-- The prime-product gas at each integral order inherits the real threshold. -/
theorem integer_scale_corollary {m : ℕ} (hm : 2 ≤ m) :
    (ConvexOn ℝ (Ioo 0 1) (Cm m) ↔ 3 ≤ m) ∧
    ((∃ T ∈ Ioo (0 : ℝ) 1, deriv (deriv (Cm m)) T < 0) ↔ m = 2) ∧
    (3 ≤ m → StrictConvexOn ℝ (Ioo 0 1) (Cm m) ∧
      ∀ T ∈ Ioo (0 : ℝ) 1, 0 < deriv (deriv (Cm m)) T) := by
  have hd : 1 < (m : ℝ) := by linarith [order_ge_two hm]
  have eq : EqOn (Cm m) (Cs m) (Ioo 0 1) := fun _ ht => capacity_scaling hm ht
  have eq' (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      deriv (deriv (Cm m)) t = deriv (deriv (Cs m)) t :=
    (eq.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2)).deriv.deriv_eq
  have hi (h : 3 ≤ m) : sStar < m := by
    have he : (3 : ℝ) ≤ m := by exact_mod_cast h
    linarith [sStar_bracket.2]
  have lo (h : m = 2) : (m : ℝ) < sStar := by
    rw [h]; norm_num; linarith [sStar_bracket.1]
  refine ⟨⟨fun h => ?_, fun h => ((scale_strictConvex (hi h)).convexOn).congr eq.symm⟩,
    ⟨?_, ?_⟩, fun h => ⟨(scale_strictConvex (hi h)).congr eq.symm, fun t ht => ?_⟩⟩
  · by_contra! hn
    exact (lo (by omega)).not_ge ((scale_convex_iff hd).mp (h.congr eq))
  · rintro ⟨t, ht, hn⟩
    rw [eq' t ht] at hn
    by_contra he
    exact hn.not_gt (scale_deriv2_pos (hi (by omega)) ht)
  · intro h
    obtain ⟨t, ht, hn⟩ := scale_negative hd (lo h)
    exact ⟨t, ht, by rwa [eq' t ht]⟩
  · rw [eq' t ht]
    exact scale_deriv2_pos (hi h) ht

end PrimonConvexity
