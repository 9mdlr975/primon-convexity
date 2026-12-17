import PrimonConvexity.Bounds.BosonLower
import PrimonConvexity.Bounds.BosonUpper
import PrimonConvexity.Scaling

/-!
# Quantitative bosonic curvature bounds

Both extrema on the half-open intervals are attained. In the temperature
overlap the bounds imply a strict uniform lower bound for all orders at
least three, independently of the mode-by-mode comparison.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace PrimonConvexity

theorem continuousOn_bosonic_curvature :
    ContinuousOn (deriv (deriv CB)) (Ioo 0 1) := by
  intro T hT
  have hi := continuousAt_inv₀ hT.1.ne'
  have hb := (series_bend_deriv (a := 1) le_rfl ((one_lt_inv₀ hT.1).mpr hT.2)).continuousAt
  apply ContinuousAt.continuousWithinAt
  apply ((hi.pow 2).mul (hb.comp hi)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hT.1 hT.2] with t ht using (hasDerivAt_deriv_CB ht).deriv

theorem bosonic_curvature_upper {T : ℝ} (hT : T ∈ Ioc (0 : ℝ) (1 / 3)) :
    deriv (deriv CB) T < 73 := by
  have ht : T ∈ Ioo (0 : ℝ) 1 := ⟨hT.1, by linarith [hT.2]⟩
  rw [(hasDerivAt_deriv_CB ht).deriv]
  exact Bounds.curvature_upper ((le_inv_comm₀ (by norm_num) hT.1).mpr (by simpa [one_div] using hT.2))

theorem bosonic_curvature_lower {T : ℝ} (hT : T ∈ Ico (0.15 : ℝ) 1) :
    12.6 < deriv (deriv CB) T := by
  have ht : T ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hT.1], hT.2⟩
  rw [(hasDerivAt_deriv_CB ht).deriv]
  exact Bounds.curvature_lower ((one_lt_inv₀ ht.1).mpr ht.2)
    ((inv_le_iff_one_le_mul₀ ht.1).mpr (by linarith [hT.1]))

theorem bosonic_curvature_max :
    ∃ c ∈ Ioc (0 : ℝ) (1 / 3), IsMaxOn (deriv (deriv CB)) (Ioc 0 (1 / 3)) c ∧
      deriv (deriv CB) c ∈ Ioo 72 73 := by
  have hs : Icc (1 / 25 : ℝ) (1 / 3) ⊆ Ioo (0 : ℝ) 1 :=
    Icc_subset_Ioo (by norm_num) (by norm_num)
  have hx : (1 / 10 : ℝ) ∈ Icc (1 / 25 : ℝ) (1 / 3) := by norm_num
  obtain ⟨c, hc, h⟩ := isCompact_Icc.exists_isMaxOn ⟨_, hx⟩
    (continuousOn_bosonic_curvature.mono hs)
  have hm := isMaxOn_iff.mp h
  have hw : 72 < deriv (deriv CB) (1 / 10) := by
    rw [(hasDerivAt_deriv_CB (hs hx)).deriv, one_div, inv_inv]
    exact Bounds.tenth_bound
  have he := hw.trans_le (hm _ hx)
  have hc' : c ∈ Ioc (0 : ℝ) (1 / 3) := ⟨(hs hc).1, hc.2⟩
  refine ⟨c, hc', isMaxOn_iff.mpr ?_, he, bosonic_curvature_upper hc'⟩
  intro t ht
  rcases le_total (1 / 25) t with hlow | hlow
  · exact hm t ⟨hlow, ht.2⟩
  have hb : 25 ≤ t⁻¹ := (le_inv_comm₀ (by norm_num) ht.1).mpr (by simpa [one_div] using hlow)
  rw [(hasDerivAt_deriv_CB (show t ∈ Ioo (0 : ℝ) 1 from ⟨ht.1, by linarith⟩)).deriv]
  exact (Bounds.very_cold_bound hb).trans (by linarith)

theorem bosonic_curvature_min :
    ∃ c ∈ Ico (0.15 : ℝ) 1, IsMinOn (deriv (deriv CB)) (Ico 0.15 1) c ∧
      deriv (deriv CB) c ∈ Ioo 12.6 14 := by
  have hs : Icc (0.15 : ℝ) (10 / 11) ⊆ Ioo (0 : ℝ) 1 :=
    Icc_subset_Ioo (by norm_num) (by norm_num)
  have hx : (1 / 4 : ℝ) ∈ Icc (0.15 : ℝ) (10 / 11) := by norm_num
  obtain ⟨c, hc, h⟩ := isCompact_Icc.exists_isMinOn ⟨_, hx⟩
    (continuousOn_bosonic_curvature.mono hs)
  have hm := isMinOn_iff.mp h
  have hw : deriv (deriv CB) (1 / 4) < 14 := by
    rw [(hasDerivAt_deriv_CB (hs hx)).deriv, one_div, inv_inv]
    exact Bounds.quarter_bound
  have he := (hm _ hx).trans_lt hw
  have hc' : c ∈ Ico (0.15 : ℝ) 1 := ⟨hc.1, (hs hc).2⟩
  refine ⟨c, hc', isMinOn_iff.mpr ?_, bosonic_curvature_lower hc', he⟩
  intro t ht
  rcases le_total t (10 / 11) with hhigh | hhigh
  · exact hm t ⟨ht.1, hhigh⟩
  have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, ht.2⟩
  have hb : t⁻¹ ≤ 11 / 10 := (inv_le_iff_one_le_mul₀ ht'.1).mpr (by linarith)
  rw [(hasDerivAt_deriv_CB ht').deriv]
  exact he.le.trans (Bounds.curvature_near_pole ((one_lt_inv₀ ht'.1).mpr ht'.2) hb).le

/-- Quantitative gap `12.6 - 73/9 = 202/45` on the warm interval. -/
theorem higher_order_uniform_lower {m : ℕ} (hm : 3 ≤ m) {T : ℝ} (hT : T ∈ Ico (0.15 : ℝ) 1) :
    202 / 45 < deriv (deriv (Cm m)) T := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < (m : ℝ) := by linarith
  have ht : T ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hT.1], hT.2⟩
  have hc : T / m ∈ Ioc (0 : ℝ) (1 / 3) :=
    ⟨div_pos ht.1 hp, (div_le_iff₀ hp).mpr (by linarith [ht.2])⟩
  have h1 : ((m : ℝ) ^ 2)⁻¹ ≤ 1 / 9 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have h2 := mul_lt_mul_of_pos_left (bosonic_curvature_upper hc)
    (by positivity : 0 < ((m : ℝ) ^ 2)⁻¹)
  rw [curvature_scaling (by omega : 2 ≤ m) ht]
  linarith only [bosonic_curvature_lower hT, h1, h2]

end PrimonConvexity
