import PrimonConvexity.FermionicCutoff

/-! # Sharp finite bosonic convexity threshold -/

noncomputable section

open Set

namespace PrimonConvexity

open Bounds

theorem sixtieth_prime : prime 59 = 281 :=
  (row_sound (i := 59) (by decide)).1.trans (by decide +kernel)

theorem sixty_first_prime : prime 60 = 283 :=
  (row_sound (i := 60) (by decide)).1.trans (by decide +kernel)

private theorem anchor :
    cover bosonBend 5 61 7500000 1000000
      [⟨1001000, 3, 61⟩, ⟨1003000, 3, 61⟩, ⟨1007000, 3, 61⟩, ⟨1015000, 3, 61⟩,
       ⟨1030000, 2, 61⟩, ⟨1060000, 2, 61⟩, ⟨1120000, 2, 61⟩, ⟨1250000, 3, 61⟩,
       ⟨1500000, 3, 55⟩, ⟨2000000, 5, 36⟩, ⟨2500000, 5, 18⟩, ⟨3000000, 4, 16⟩,
       ⟨3500000, 6, 9⟩, ⟨4000000, 5, 9⟩, ⟨4500000, 4, 8⟩, ⟨5000000, 4, 5⟩,
       ⟨6000000, 5, 4⟩, ⟨7500000, 4, 2⟩] = true := by
  decide +kernel

private theorem small : wallTest bosonBend 60 = true := by decide +kernel

theorem tail_energy {β : ℝ} (hβ : 1 ≤ β) {i : ℕ} (hi : 61 ≤ i) : 5 ≤ β * energy i := by
  exact_mod_cast tailTest_sound (t := 5) (l := 1000000) (by decide +kernel)
    (by norm_num [Bounds.read]; exact hβ) hi

theorem boson_prefix_pos {k : ℕ} (hk : 61 ≤ k) {β : ℝ} (hβ : 1 ≤ β) :
    0 < prefixSum (bend 1) k β := by
  rcases le_total β (15 / 2) with hu | hu
  · have he := cover_sound encloses_boson (fun h => boson_bend_pos (by simpa using h))
      anchor hβ (by norm_num [Bounds.read]; exact hβ) (by norm_num [Bounds.read]; linarith)
    exact he.trans_le (prefixSum_mono hk (fun _ hi => (boson_bend_pos (tail_energy hβ hi)).le))
  · exact prefixSum_pos (by omega) (fun i => boson_bend_pos (cold_energy hu i))

/-- A uniform concave interval all the way up to the Hagedorn wall. -/
theorem bosonic_concave_near_one {k : ℕ} (hk : 1 ≤ k) (hu : k ≤ 60)
    {T : ℝ} (hT : T ∈ Icc (1000 / 1001) 1) : deriv (deriv (CBFin k)) T < 0 := by
  have hp : 0 < T := lt_of_lt_of_le (by norm_num) hT.1
  rw [(hasDerivAt_deriv_CBFin k hp).deriv]
  exact mul_neg_of_pos_of_neg (by positivity) (wallTest_sound encloses_boson
    (by decide) small hk hu ((one_le_inv₀ hp).mpr hT.2)
    ((inv_le_iff_one_le_mul₀ hp).mpr (by linarith [hT.1])))

theorem bosonic_wall_negative {k : ℕ} (hk : 1 ≤ k) (hu : k ≤ 60) :
    deriv (deriv (CBFin k)) 1 < 0 := bosonic_concave_near_one hk hu (by norm_num)

theorem bosonic_wall_bounds :
    deriv (deriv (CBFin 60)) 1 ∈ Ioo (-0.413821) (-0.413820) ∧
    deriv (deriv (CBFin 61)) 1 ∈ Ioo 0.089608 0.089609 := by
  have h := wallRange_sound encloses_boson (by decide)
    (by decide +kernel : wallRange bosonBend 60 413820 413821 true = true)
  have h' := wallRange_sound encloses_boson (by decide)
    (by decide +kernel : wallRange bosonBend 61 89608 89609 false = true)
  rw [(hasDerivAt_deriv_CBFin 60 zero_lt_one).deriv, (hasDerivAt_deriv_CBFin 61 zero_lt_one).deriv]
  norm_num [Bounds.read] at h h' ⊢
  exact ⟨⟨by linarith, by linarith⟩, by constructor <;> linarith⟩

theorem bosonic_deriv2_pos {k : ℕ} (hk : 61 ≤ k) {T : ℝ} (hT : T ∈ Ioc 0 1) :
    0 < deriv (deriv (CBFin k)) T := by
  rw [(hasDerivAt_deriv_CBFin k hT.1).deriv]
  exact mul_pos (pow_pos (inv_pos.mpr hT.1) _) (boson_prefix_pos hk ((one_le_inv₀ hT.1).mpr hT.2))

/-- Sharp cutoff in the pointwise curvature formulation, including the empty product. -/
theorem bosonic_cutoff (k : ℕ) :
    (∀ T ∈ Ioc (0 : ℝ) 1, 0 < deriv (deriv (CBFin k)) T) ↔ 61 ≤ k := by
  refine ⟨fun h => ?_, fun hk _ hT => bosonic_deriv2_pos hk hT⟩
  have he := h 1 (by norm_num)
  by_contra! hk
  by_cases h0 : k = 0
  · subst k
    rw [(hasDerivAt_deriv_CBFin 0 zero_lt_one).deriv] at he
    simp [prefixSum] at he
  exact (bosonic_wall_negative (by omega : 1 ≤ k) (by omega)).not_gt he

theorem bosonic_not_convex {k : ℕ} (hk : 1 ≤ k) (hu : k ≤ 60) :
    ¬ ConvexOn ℝ (Ioc 0 1) (CBFin k) := by
  intro h
  have hm := h.monotoneOn_deriv (fun _ ht => (hasDerivAt_CBFin k ht.1).differentiableAt)
  exact (bosonic_wall_negative hk hu).not_ge (monotone_deriv_one_nonneg hm
    (hasDerivAt_deriv_CBFin k zero_lt_one).differentiableAt)

/-- The same cutoff for strict convexity in the chord definition. -/
theorem bosonic_strictConvex_iff (k : ℕ) :
    StrictConvexOn ℝ (Ioc 0 1) (CBFin k) ↔ 61 ≤ k := by
  constructor
  · intro hc
    by_contra! hk
    by_cases h0 : k = 0
    · subst k
      have hm := hc.strictMonoOn_deriv (fun _ ht => (hasDerivAt_CBFin 0 ht.1).differentiableAt)
      have h := hm (show (1 / 2 : ℝ) ∈ Ioc 0 1 by norm_num) (show (1 : ℝ) ∈ Ioc 0 1 by norm_num)
        (by norm_num)
      rw [(hasDerivAt_CBFin 0 (by norm_num)).deriv, (hasDerivAt_CBFin 0 zero_lt_one).deriv] at h
      simp [prefixSum] at h
    exact bosonic_not_convex (by omega : 1 ≤ k) (by omega) hc.convexOn
  · intro hk
    exact strictConvexOn_of_deriv2_pos' (convex_Ioc _ _)
      (fun _ ht => (hasDerivAt_CBFin k ht.1).continuousAt.continuousWithinAt)
      (fun _ ht => bosonic_deriv2_pos hk ht)

end PrimonConvexity
