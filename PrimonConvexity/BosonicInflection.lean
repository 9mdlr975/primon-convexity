import Mathlib.Analysis.Calculus.DerivativeTest
import PrimonConvexity.Bounds.Inflections
import PrimonConvexity.BosonicCutoff

/-!
# Finite bosonic inflections through the wall

Positive derivative at each zero forces a single upward crossing in β.
In temperature this reverses to a single change from convex to concave.
The finite products are regular across one, so the same proof includes
the first supercritical prefix on a slightly extended interval.
-/

noncomputable section
open Set Filter SignType
open scoped Topology

namespace PrimonConvexity

private theorem after_crossing {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ∀ x ∈ Icc a b, ContinuousAt f x)
    (hd : ∀ x ∈ Icc a b, f x = 0 → 0 < deriv f x) (ha : 0 ≤ f a) : 0 < f b := by
  let S := {x | 0 ≤ f x}
  have hs : IsClosed (S ∩ Icc a b) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_le continuousOn_const
      (fun x hx => (hc x hx).continuousWithinAt)
  have sub : Icc a b ⊆ S := by
    apply hs.Icc_subset_of_forall_mem_nhdsWithin ha
    rintro x ⟨hx, hl, hr⟩
    have h : x ∈ Icc a b := ⟨hl, hr.le⟩
    rcases (show 0 ≤ f x from hx).eq_or_lt with he | he
    · have he' := eventually_nhdsWithin_sign_eq_of_deriv_pos (hd x h he.symm) he.symm
      filter_upwards [nhdsWithin_le_nhds he', self_mem_nhdsWithin] with y hy (hxy : x < y)
      exact (sign_eq_one_iff.mp (hy.trans (sign_pos (sub_pos.mpr hxy)))).le
    · filter_upwards [nhdsWithin_le_nhds ((hc x h).eventually (lt_mem_nhds he))] with y hy
      exact (show 0 < f y from hy).le
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  refine (show 0 ≤ f b from sub hb).lt_of_ne ?_
  intro he
  have hh := eventually_nhdsWithin_sign_eq_of_deriv_pos (hd b hb he.symm) he.symm
  obtain ⟨z, hz, he'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hab)).and
    (nhdsWithin_le_nhds hh)).exists
  exact (sign_eq_neg_one_iff.mp (he'.trans (sign_neg (sub_neg.mpr hz.2)))).not_ge
    (sub ⟨hz.1.le, hz.2.le⟩)

variable {k : ℕ} {a b : ℝ}

private theorem bend_after (hk : 1 ≤ k) (hu : k ≤ 61) (ha : 0.999 ≤ a) (hab : a < b)
    (hp : 0 ≤ prefixSum (bend 1) k a) : 0 < prefixSum (bend 1) k b := by
  apply after_crossing hab _ _ hp
  · exact fun x hx => (prefix_bend_deriv k (by linarith [hx.1] : 0 < x)).continuousAt
  · intro x hx hz
    have he := ha.trans hx.1
    have h : 0 < x := by linarith
    rw [(prefix_bend_deriv k h).deriv]
    exact mul_pos (inv_pos.mpr h) (Bounds.drift_at_zero hk hu he hz)

/-- Sign pattern on the full range through 1.001. -/
structure BosonInflection (k : ℕ) (t : ℝ) : Prop where
  mem : t ∈ Ioo (0 : ℝ) 1.001
  zero : deriv (deriv (CBFin k)) t = 0
  cold : ∀ T ∈ Ioo 0 t, 0 < deriv (deriv (CBFin k)) T
  hot : ∀ T ∈ Ioc t 1.001, deriv (deriv (CBFin k)) T < 0

theorem BosonInflection.unique {u v : ℝ} (h : BosonInflection k u) (g : BosonInflection k v) :
    u = v := by
  rcases lt_trichotomy u v with he | he | he
  · exact ((g.cold _ ⟨h.mem.1, he⟩).ne' h.zero).elim
  · exact he
  · exact ((h.cold _ ⟨g.mem.1, he⟩).ne' g.zero).elim

private theorem locate_inflection (hk : 1 ≤ k) (hu : k ≤ 61)
    (ha : 0.999 ≤ a) (ht : a⁻¹ ≤ 1.001) (hab : a ≤ b)
    (hl : prefixSum (bend 1) k a < 0) (hr : 0 < prefixSum (bend 1) k b) :
    ∃ t ∈ Ioo b⁻¹ a⁻¹, BosonInflection k t := by
  have h₀ : 0 < a := by linarith
  obtain ⟨c, hc, he⟩ := intermediate_value_Ioo hab
    (fun x hx => (prefix_bend_deriv k (h₀.trans_le hx.1)).continuousAt.continuousWithinAt)
    (show (0 : ℝ) ∈ Ioo _ _ from ⟨hl, hr⟩)
  have cp := h₀.trans hc.1
  have hca := (inv_lt_inv₀ cp h₀).mpr hc.1
  refine ⟨c⁻¹, ⟨(inv_lt_inv₀ (cp.trans hc.2) cp).mpr hc.2, hca⟩,
    ⟨inv_pos.mpr cp, hca.trans_le ht⟩, ?_, ?_, ?_⟩
  · rw [(hasDerivAt_deriv_CBFin k (inv_pos.mpr cp)).deriv, inv_inv, he, mul_zero]
  · intro T hT
    rw [(hasDerivAt_deriv_CBFin k hT.1).deriv]
    exact mul_pos (pow_pos (inv_pos.mpr hT.1) _) (bend_after hk hu (ha.trans hc.1.le)
      ((lt_inv_comm₀ cp hT.1).mpr hT.2) he.ge)
  · intro T hT
    have hp := (inv_pos.mpr cp).trans hT.1
    rw [(hasDerivAt_deriv_CBFin k hp).deriv]
    apply mul_neg_of_pos_of_neg (by positivity)
    by_contra! hn
    have hb : 0.999 ≤ T⁻¹ := (le_inv_comm₀ (by norm_num) hp).mpr (hT.2.trans (by norm_num))
    exact (bend_after hk hu hb ((inv_lt_comm₀ hp cp).mpr hT.1) hn).ne' he

theorem subcritical_inflection (hk : 1 ≤ k) (hu : k ≤ 60) :
    ∃! t : ℝ, t ∈ Ioo (0 : ℝ) 1 ∧ BosonInflection k t := by
  have hl := bosonic_wall_negative hk hu
  rw [(hasDerivAt_deriv_CBFin k zero_lt_one).deriv, inv_one, one_pow, one_mul] at hl
  obtain ⟨t, ht, h⟩ := locate_inflection hk (by omega) (by norm_num) (by norm_num)
    (by norm_num : (1 : ℝ) ≤ 15 / 2) hl (prefixSum_pos hk
      (fun i => boson_bend_pos (cold_energy le_rfl i)))
  exact ⟨t, ⟨⟨h.mem.1, by simpa using ht.2⟩, h⟩, fun _ h' => h'.2.unique h⟩

/-- The excess over one at rank 61 rounds to 0.078 percent. -/
theorem bosonic_wall_crossing :
    (∃ t ∈ Ioo (0.996368 : ℝ) 0.996370, BosonInflection 60 t) ∧
    (∃ t ∈ Ioo (1.000775 : ℝ) 1.000777, BosonInflection 61 t) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := Bounds.margin_signs
  obtain ⟨s, hs, h⟩ := locate_inflection (by decide) (by decide) (by norm_num)
    (by norm_num) (by norm_num) h₁ h₂
  obtain ⟨t, ht, g⟩ := locate_inflection (by decide) (by decide) (by norm_num)
    (by norm_num) (by norm_num) h₃ h₄
  exact ⟨⟨s, Ioo_subset_Ioo (by norm_num) (by norm_num) hs, h⟩,
    ⟨t, Ioo_subset_Ioo (by norm_num) (by norm_num) ht, g⟩⟩

end PrimonConvexity
