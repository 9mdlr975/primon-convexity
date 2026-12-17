import Mathlib.Analysis.Convex.Deriv
import PrimonConvexity.Bounds.Bands
import PrimonConvexity.Finite

/-! # Sharp finite fermionic monotonicity threshold -/

noncomputable section

open Set

namespace PrimonConvexity

open Bounds

theorem ninth_prime : prime 8 = 23 :=
  (row_sound (i := 8) (by decide)).1.trans (by decide +kernel)

theorem tenth_prime : prime 9 = 29 :=
  (row_sound (i := 9) (by decide)).1.trans (by decide +kernel)

private theorem anchor :
    cover fermionSlope 3 10 4500000 1000000
      [⟨1050000, 2, 10⟩, ⟨1200000, 2, 10⟩, ⟨1500000, 2, 10⟩, ⟨2000000, 2, 8⟩,
       ⟨2500000, 2, 5⟩, ⟨3000000, 1, 5⟩, ⟨4000000, 3, 2⟩, ⟨4500000, 1, 2⟩] = true := by
  decide +kernel

private theorem small : wallTest fermionSlope 9 = true := by decide +kernel

theorem fermion_slope_tail {β : ℝ} (hβ : 1 ≤ β) {i : ℕ} (hi : 10 ≤ i) :
    0 < slope (-1) (β * energy i) := by
  apply fermion_slope_pos
  exact_mod_cast tailTest_sound (t := 3) (l := 1000000) (by decide +kernel)
    (by norm_num [Bounds.read]; exact hβ) hi

theorem fermion_prefix_pos {k : ℕ} (hk : 10 ≤ k) {β : ℝ} (hβ : 1 ≤ β) :
    0 < prefixSum (slope (-1)) k β := by
  rcases le_total β (9 / 2) with hu | hu
  · have he := cover_sound encloses_slope (fun h => fermion_slope_pos (by simpa using h))
      anchor hβ (by norm_num [Bounds.read]; exact hβ) (by norm_num [Bounds.read]; linarith)
    exact he.trans_le (prefixSum_mono hk (fun _ hi => (fermion_slope_tail hβ hi).le))
  · exact prefixSum_pos (by omega) (fun i => fermion_slope_pos (by nlinarith [energy_lower i]))

/-- One common interval of decrease for every subcritical nonempty prefix. -/
theorem fermionic_decrease_near_one {k : ℕ} (hk : 1 ≤ k) (hu : k ≤ 9)
    {T : ℝ} (hT : T ∈ Icc (1000 / 1001) 1) : deriv (CFFin k) T < 0 := by
  have hp : 0 < T := lt_of_lt_of_le (by norm_num) hT.1
  rw [(hasDerivAt_CFFin k hp).deriv]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr hp) (wallTest_sound encloses_slope
    (by decide) small hk hu ((one_le_inv₀ hp).mpr hT.2)
    ((inv_le_iff_one_le_mul₀ hp).mpr (by linarith [hT.1])))

theorem fermionic_wall_negative {k : ℕ} (hk : 1 ≤ k) (hu : k ≤ 9) :
    deriv (CFFin k) 1 < 0 := fermionic_decrease_near_one hk hu (by norm_num)

theorem fermionic_wall_bounds :
    deriv (CFFin 9) 1 ∈ Ioo (-0.159494) (-0.159493) ∧
    deriv (CFFin 10) 1 ∈ Ioo 0.258040 0.258041 := by
  have h := wallRange_sound encloses_slope (by decide)
    (by decide +kernel : wallRange fermionSlope 9 159493 159494 true = true)
  have h' := wallRange_sound encloses_slope (by decide)
    (by decide +kernel : wallRange fermionSlope 10 258040 258041 false = true)
  rw [(hasDerivAt_CFFin 9 zero_lt_one).deriv, (hasDerivAt_CFFin 10 zero_lt_one).deriv]
  norm_num [Bounds.read] at h h' ⊢
  exact ⟨⟨by linarith, by linarith⟩, by constructor <;> linarith⟩

theorem fermionic_deriv_pos {k : ℕ} (hk : 10 ≤ k) {T : ℝ} (hT : T ∈ Ioc 0 1) :
    0 < deriv (CFFin k) T := by
  rw [(hasDerivAt_CFFin k hT.1).deriv]
  exact mul_pos (inv_pos.mpr hT.1) (fermion_prefix_pos hk ((one_le_inv₀ hT.1).mpr hT.2))

/-- Sharp cutoff in the pointwise derivative formulation, including the empty product. -/
theorem fermionic_cutoff (k : ℕ) :
    (∀ T ∈ Ioc (0 : ℝ) 1, 0 < deriv (CFFin k) T) ↔ 10 ≤ k := by
  refine ⟨fun h => ?_, fun hk _ hT => fermionic_deriv_pos hk hT⟩
  have he := h 1 (by norm_num)
  by_contra! hk
  by_cases h0 : k = 0
  · subst k
    rw [(hasDerivAt_CFFin 0 zero_lt_one).deriv] at he
    simp [prefixSum] at he
  exact (fermionic_wall_negative (by omega : 1 ≤ k) (by omega)).not_gt he

theorem monotone_deriv_one_nonneg {f : ℝ → ℝ} (hm : MonotoneOn f (Ioc 0 1))
    (hd : DifferentiableAt ℝ f 1) : 0 ≤ deriv f 1 := by
  rw [← hd.derivWithin (uniqueDiffOn_Ioc 0 1 1 (by norm_num))]
  exact hm.derivWithin_nonneg

/-- The same cutoff for genuine strict order monotonicity. -/
theorem fermionic_strictMono_iff (k : ℕ) :
    StrictMonoOn (CFFin k) (Ioc 0 1) ↔ 10 ≤ k := by
  constructor
  · intro hm
    by_contra! hk
    by_cases h0 : k = 0
    · subst k
      have h := hm (show (1 / 2 : ℝ) ∈ Ioc 0 1 by norm_num) (show (1 : ℝ) ∈ Ioc 0 1 by norm_num)
        (by norm_num)
      rw [CFFin_eq 0 (by norm_num), CFFin_eq 0 zero_lt_one] at h
      simp [prefixSum] at h
    exact (fermionic_wall_negative (by omega : 1 ≤ k) (by omega)).not_ge
      (monotone_deriv_one_nonneg hm.monotoneOn (hasDerivAt_CFFin k zero_lt_one).differentiableAt)
  · intro hk
    exact strictMonoOn_of_deriv_pos (convex_Ioc _ _)
      (fun _ ht => (hasDerivAt_CFFin k ht.1).continuousAt.continuousWithinAt)
      (fun _ ht => fermionic_deriv_pos hk (interior_subset ht))

end PrimonConvexity
