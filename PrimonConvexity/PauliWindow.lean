import PrimonConvexity.PauliZeros
import PrimonConvexity.Scaling

/-!
# The unique Pauli concavity window

A curvature window records both zeros and strict signs on the three
complementary intervals. Its endpoints are unique. Strict chord inequalities
hold up to each inflection point on the corresponding side.
-/

noncomputable section

open Set

namespace PrimonConvexity

structure CurvatureWindow (C : ℝ → ℝ) (l r : ℝ) : Prop where
  left_pos : 0 < l
  ordered : l < r
  right_lt : r < 1
  left_zero : deriv (deriv C) l = 0
  right_zero : deriv (deriv C) r = 0
  negative : ∀ T ∈ Ioo l r, deriv (deriv C) T < 0
  positive : ∀ T ∈ Ioo 0 1, T < l ∨ r < T → 0 < deriv (deriv C) T

namespace CurvatureWindow

variable {C : ℝ → ℝ} {l r T : ℝ}

theorem left_mem (h : CurvatureWindow C l r) : l ∈ Ioo (0 : ℝ) 1 :=
  ⟨h.left_pos, h.ordered.trans h.right_lt⟩

theorem right_mem (h : CurvatureWindow C l r) : r ∈ Ioo (0 : ℝ) 1 :=
  ⟨h.left_pos.trans h.ordered, h.right_lt⟩

theorem neg_iff (h : CurvatureWindow C l r) (hT : T ∈ Ioo (0 : ℝ) 1) :
    deriv (deriv C) T < 0 ↔ T ∈ Ioo l r := by
  refine ⟨fun hn => ?_, h.negative T⟩
  rcases lt_trichotomy T l with ht | rfl | ht
  · exact (hn.not_gt (h.positive T hT (Or.inl ht))).elim
  · exact (hn.ne h.left_zero).elim
  rcases lt_trichotomy T r with hu | rfl | hu
  · exact ⟨ht, hu⟩
  · exact (hn.ne h.right_zero).elim
  · exact (hn.not_gt (h.positive T hT (Or.inr hu))).elim

theorem pos_iff (h : CurvatureWindow C l r) (hT : T ∈ Ioo (0 : ℝ) 1) :
    0 < deriv (deriv C) T ↔ T < l ∨ r < T := by
  refine ⟨fun hp => ?_, h.positive T hT⟩
  rcases lt_trichotomy T l with ht | rfl | ht
  · exact Or.inl ht
  · exact (hp.ne' h.left_zero).elim
  rcases lt_trichotomy T r with hu | rfl | hu
  · exact (hp.not_gt (h.negative T ⟨ht, hu⟩)).elim
  · exact (hp.ne' h.right_zero).elim
  · exact Or.inr hu

theorem zero_iff (h : CurvatureWindow C l r) (hT : T ∈ Ioo (0 : ℝ) 1) :
    deriv (deriv C) T = 0 ↔ T = l ∨ T = r := by
  constructor
  · intro he
    rcases lt_trichotomy T l with ht | ht | ht
    · exact ((h.positive T hT (Or.inl ht)).ne' he).elim
    · exact Or.inl ht
    rcases lt_trichotomy T r with hu | hu | hu
    · exact ((h.negative T ⟨ht, hu⟩).ne he).elim
    · exact Or.inr hu
    · exact ((h.positive T hT (Or.inr hu)).ne' he).elim
  · rintro (rfl | rfl)
    · exact h.left_zero
    · exact h.right_zero

theorem unique (h : CurvatureWindow C l r) {a b : ℝ} (k : CurvatureWindow C a b) :
    l = a ∧ r = b := by
  rcases (k.zero_iff h.left_mem).mp h.left_zero with e | e <;>
    rcases (k.zero_iff h.right_mem).mp h.right_zero with f | f <;>
      constructor <;> linarith [h.ordered, k.ordered]

theorem shape (h : CurvatureWindow C l r) (hc : ContinuousOn C (Ioo 0 1)) :
    StrictConvexOn ℝ (Ioc 0 l) C ∧ StrictConcaveOn ℝ (Icc l r) C ∧
      StrictConvexOn ℝ (Ico r 1) C := by
  have hl : Ioc 0 l ⊆ Ioo (0 : ℝ) 1 := fun _ hx => ⟨hx.1, hx.2.trans_lt h.left_mem.2⟩
  have hr : Ico r 1 ⊆ Ioo (0 : ℝ) 1 := fun _ hx => ⟨h.right_mem.1.trans_le hx.1, hx.2⟩
  refine ⟨strictConvexOn_of_deriv2_pos (convex_Ioc _ _) (hc.mono hl) ?_,
    strictConcaveOn_of_deriv2_neg (convex_Icc _ _)
      (hc.mono (Icc_subset_Ioo h.left_pos h.right_lt)) ?_,
    strictConvexOn_of_deriv2_pos (convex_Ico _ _) (hc.mono hr) ?_⟩
  · rw [interior_Ioc]
    exact fun t ht => h.positive t (hl ⟨ht.1, ht.2.le⟩) (Or.inl ht.2)
  · rw [interior_Icc]
    exact h.negative
  · rw [interior_Ico]
    exact fun t ht => h.positive t (hr ⟨ht.1.le, ht.2⟩) (Or.inr ht.1)

end CurvatureWindow

private theorem inverse_endpoints {u v : ℝ} (hu : u ∈ Ioo (3.882640 : ℝ) 3.882665)
    (hv : v ∈ Ioo (5.269500 : ℝ) 5.269536) :
    v⁻¹ ∈ Ioo (0.189770 : ℝ) 0.189772 ∧ u⁻¹ ∈ Ioo (0.257555 : ℝ) 0.257557 := by
  have hp : 0 < u := by linarith [hu.1]
  have hq : 0 < v := by linarith [hv.1]
  refine ⟨⟨(lt_inv_comm₀ (by norm_num) hq).mpr ?_, (inv_lt_comm₀ hq (by norm_num)).mpr ?_⟩,
    ⟨(lt_inv_comm₀ (by norm_num) hp).mpr ?_, (inv_lt_comm₀ hp (by norm_num)).mpr ?_⟩⟩ <;>
    norm_num <;> linarith [hu.1, hu.2, hv.1, hv.2]

/-- The two inflection temperatures and the full sign partition for Pauli statistics. -/
theorem pauli_window :
    ∃ l ∈ Ioo (0.189770 : ℝ) 0.189772, ∃ r ∈ Ioo (0.257555 : ℝ) 0.257557,
      CurvatureWindow CF l r := by
  obtain ⟨u, hu, v, hv, he, hf, hneg, hpos⟩ := pauli_inverse_window
  obtain ⟨hl, hr⟩ := inverse_endpoints hu hv
  have hup : 1 < u := by linarith [hu.1]
  have hvp : 1 < v := by linarith [hv.1]
  have hu0 := zero_lt_one.trans hup
  have hv0 := zero_lt_one.trans hvp
  have hs : v⁻¹ < u⁻¹ := (inv_lt_inv₀ hv0 hu0).mpr (by linarith [hu.2, hv.1])
  have hl' : v⁻¹ ∈ Ioo (0 : ℝ) 1 := ⟨inv_pos.mpr hv0, (inv_lt_one₀ hv0).mpr hvp⟩
  have hr' : u⁻¹ ∈ Ioo (0 : ℝ) 1 := ⟨inv_pos.mpr hu0, (inv_lt_one₀ hu0).mpr hup⟩
  refine ⟨v⁻¹, hl, u⁻¹, hr, hl'.1, hs, hr'.2, ?_, ?_, ?_, ?_⟩
  · rw [(hasDerivAt_deriv_CF hl').deriv, inv_inv, hf, mul_zero]
  · rw [(hasDerivAt_deriv_CF hr').deriv, inv_inv, he, mul_zero]
  · intro t ht
    have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨hl'.1.trans ht.1, ht.2.trans hr'.2⟩
    rw [(hasDerivAt_deriv_CF ht').deriv]
    exact mul_neg_of_pos_of_neg (pow_pos (inv_pos.mpr ht'.1) _) (hneg t⁻¹
      ⟨(lt_inv_comm₀ hu0 ht'.1).mpr ht.2, (inv_lt_comm₀ ht'.1 hv0).mpr ht.1⟩)
  · intro t ht h
    rw [(hasDerivAt_deriv_CF ht).deriv]
    apply mul_pos (pow_pos (inv_pos.mpr ht.1) _)
    apply hpos t⁻¹ ((one_lt_inv₀ ht.1).mpr ht.2)
    exact h.elim (fun h => Or.inr ((lt_inv_comm₀ hv0 ht.1).mpr h))
      (fun h => Or.inl ((inv_lt_comm₀ ht.1 hu0).mpr h))

theorem pauli_unique_window : ∃! p : ℝ × ℝ, CurvatureWindow CF p.1 p.2 := by
  obtain ⟨l, _, r, _, h⟩ := pauli_window
  exact ⟨(l, r), h, fun _ k => Prod.ext (k.unique h).1 (k.unique h).2⟩

theorem pauli_strict_shape :
    ∃ l r : ℝ, CurvatureWindow CF l r ∧ StrictConvexOn ℝ (Ioc 0 l) CF ∧
      StrictConcaveOn ℝ (Icc l r) CF ∧ StrictConvexOn ℝ (Ico r 1) CF := by
  obtain ⟨l, _, r, _, h⟩ := pauli_window
  exact ⟨l, r, h, h.shape (fun _ ht => (hasDerivAt_CF ht).continuousAt.continuousWithinAt)⟩

end PrimonConvexity
