import PrimonConvexity.HigherOrder
import PrimonConvexity.PauliWindow

/-!
# The exact convexity dichotomy

Among the finite orders `m ≥ 2`, only order two has negative curvature on a nonempty
interval. All remaining orders have strictly positive curvature throughout.
-/

noncomputable section

open Set

namespace PrimonConvexity

/-- On the physical half-line this is the actual complex zeta quotient. -/
theorem ofReal_Zm {m : ℕ} (hm : 2 ≤ m) {β : ℝ} (hβ : 1 < β) :
    (Zm m β : ℂ) = riemannZeta (β : ℂ) / riemannZeta ((m : ℂ) * β) := by
  rw [Zm, Complex.ofReal_div, ofReal_ZB hβ, ofReal_ZB (scaled_beta hm hβ),
    Complex.ofReal_mul, Complex.ofReal_natCast]

/-- The zeta quotient permits exactly the occupation numbers `0, …, m - 1`
at every prime. -/
theorem Zm_hasProd {m : ℕ} (hm : 2 ≤ m) {β : ℝ} (hβ : 1 < β) :
    HasProd (fun i => ∑ j ∈ Finset.range m, ((prime i : ℝ) ^ (-β)) ^ j) (Zm m β) := by
  have hs := scaled_beta hm hβ
  have h := (ZB_hasProd hβ).div₀ (ZB_hasProd hs) (ZB_pos hs).ne'
  have e (i : ℕ) : (∑ j ∈ Finset.range m, ((prime i : ℝ) ^ (-β)) ^ j) =
      (1 - (prime i : ℝ) ^ (-β))⁻¹ / (1 - (prime i : ℝ) ^ (-(m * β)))⁻¹ := by
    have hp : (prime i : ℝ) ^ (-β) < 1 := by
      rw [← q_energy]
      exact q_lt_one (mul_pos (zero_lt_one.trans hβ) (energy_pos i))
    rw [show -(m * β) = -β * m by ring, Real.rpow_mul_natCast (prime_pos i).le,
      div_inv_eq_mul, inv_mul_eq_div]
    exact (eq_div_iff (sub_pos.mpr hp).ne').mpr (geom_sum_mul_neg _ _)
  simp_rw [e]
  exact h

theorem order_two_window {l r : ℝ} (h : CurvatureWindow CF l r) :
    CurvatureWindow (Cm 2) l r := by
  refine ⟨h.left_pos, h.ordered, h.right_lt, (pauli_curvature h.left_mem).trans h.left_zero,
    (pauli_curvature h.right_mem).trans h.right_zero, ?_, ?_⟩
  · intro T hT
    have ht : T ∈ Ioo (0 : ℝ) 1 := ⟨h.left_pos.trans hT.1, hT.2.trans h.right_lt⟩
    rw [pauli_curvature ht]
    exact h.negative T hT
  · intro T hT he
    rw [pauli_curvature hT]
    exact h.positive T hT he

theorem order_two_unique_window : ∃! p : ℝ × ℝ, CurvatureWindow (Cm 2) p.1 p.2 := by
  obtain ⟨l, _, r, _, h⟩ := pauli_window
  have w := order_two_window h
  exact ⟨(l, r), w, fun _ k => Prod.ext (k.unique w).1 (k.unique w).2⟩

/-- A simple, explicit closed interval strictly inside the concave window. -/
theorem fermionic_concavity {T : ℝ} (hT : T ∈ Icc (1 / 5 : ℝ) (1 / 4)) :
    deriv (deriv CF) T < 0 := by
  obtain ⟨l, hl, r, hr, h⟩ := pauli_window
  exact h.negative T ⟨by linarith [hl.2, hT.1], by linarith [hr.1, hT.2]⟩

theorem order_two_concavity {T : ℝ} (hT : T ∈ Icc (1 / 5 : ℝ) (1 / 4)) :
    deriv (deriv (Cm 2)) T < 0 := by
  rw [pauli_curvature (show T ∈ Ioo (0 : ℝ) 1 from
    ⟨by linarith [hT.1], by linarith [hT.2]⟩)]
  exact fermionic_concavity hT

private theorem convex_curvature {C : ℝ → ℝ} (hc : ConvexOn ℝ (Ioo 0 1) C)
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ C t) :
    0 ≤ deriv (deriv C) (1 / 5) := by
  rw [← derivWithin_of_mem_nhds (show Ioo (0 : ℝ) 1 ∈ nhds (1 / 5) from
    Ioo_mem_nhds (by norm_num) (by norm_num))]
  exact (hc.monotoneOn_deriv hd).derivWithin_nonneg

theorem fermionic_not_convex : ¬ ConvexOn ℝ (Ioo 0 1) CF := by
  intro h
  exact (fermionic_concavity (T := 1 / 5) (by norm_num)).not_ge
    (convex_curvature h (fun _ ht => (hasDerivAt_CF ht).differentiableAt))

theorem order_two_not_convex : ¬ ConvexOn ℝ (Ioo 0 1) (Cm 2) := by
  intro h
  exact (order_two_concavity (T := 1 / 5) (by norm_num)).not_ge
    (convex_curvature h (fun _ ht => (hasDerivAt_Cm le_rfl ht).differentiableAt))

variable {m : ℕ}

/-- An order has negative curvature somewhere exactly when it is the Pauli order. -/
theorem mfree_negative_iff (hm : 2 ≤ m) :
    (∃ T ∈ Ioo (0 : ℝ) 1, deriv (deriv (Cm m)) T < 0) ↔ m = 2 := by
  constructor
  · rintro ⟨T, hT, h⟩
    by_contra hn
    exact h.not_gt (higher_order_deriv2_pos (by omega : 3 ≤ m) hT)
  · rintro rfl
    exact ⟨1 / 5, by norm_num, order_two_concavity (by norm_num)⟩

theorem mfree_curvature_iff (hm : 2 ≤ m) :
    (∀ T ∈ Ioo (0 : ℝ) 1, 0 < deriv (deriv (Cm m)) T) ↔ 3 ≤ m := by
  refine ⟨fun hp => ?_, fun h _ ht => higher_order_deriv2_pos h ht⟩
  by_contra! h
  obtain ⟨T, ht, hn⟩ := (mfree_negative_iff hm).mpr (by omega)
  exact hn.not_gt (hp T ht)

theorem mfree_convex_iff (hm : 2 ≤ m) :
    ConvexOn ℝ (Ioo 0 1) (Cm m) ↔ 3 ≤ m := by
  refine ⟨fun h => ?_, fun h => (higher_order_strictConvex h).convexOn⟩
  by_contra! hn
  have he : m = 2 := by omega
  exact order_two_not_convex (he ▸ h)

theorem mfree_strictConvex_iff (hm : 2 ≤ m) :
    StrictConvexOn ℝ (Ioo 0 1) (Cm m) ↔ 3 ≤ m :=
  ⟨fun h => (mfree_convex_iff hm).mp h.convexOn, higher_order_strictConvex⟩

end PrimonConvexity
