import PrimonConvexity.BosonicInflection
import PrimonConvexity.ContinuousScale
import PrimonConvexity.FiniteOrders
import PrimonConvexity.GeneralSpectrum
import PrimonConvexity.LogZeta
import PrimonConvexity.Monotonicity
import PrimonConvexity.Parastatistics
import PrimonConvexity.Schottky

/-!
# Exact convexity dichotomy and sharp finite-prime thresholds

The prime ranks and physical intervals below use the following conventions. Here
`prime i` denotes the prime of rank `i+1`. The finite products include the
wall at one. The infinite gases are considered below the wall.
-/

noncomputable section

open Set

namespace PrimonConvexity

/-- There is exactly one transition scale. Convexity includes the transition
itself. Above it every second derivative is strictly positive. -/
theorem sharp_continuous_threshold :
    ∃! a : ℝ, a ∈ Ioo 2.39291 2.39293 ∧
      (∀ s : ℝ, 1 < s → (ConvexOn ℝ (Ioo 0 1) (Cs s) ↔ a ≤ s)) ∧
      (∀ s ∈ Ioo 1 a, ¬ ConvexOn ℝ (Ioo 0 1) (Cs s) ∧
        ∃ T ∈ Ioo (0 : ℝ) 1, deriv (deriv (Cs s)) T < 0) ∧
      ConvexOn ℝ (Ioo 0 1) (Cs a) ∧
      (∀ s : ℝ, a < s → StrictConvexOn ℝ (Ioo 0 1) (Cs s) ∧
        ∀ T ∈ Ioo (0 : ℝ) 1, 0 < deriv (deriv (Cs s)) T) := by
  have hp : 1 < sStar := by linarith [sStar_bracket.1]
  have h := (scale_convex_iff hp).mpr le_rfl
  refine ⟨sStar, ⟨sStar_bracket, fun _ => scale_convex_iff,
    fun _ hs => ⟨fun he => hs.2.not_ge ((scale_convex_iff hs.1).mp he),
      scale_negative hs.1 hs.2⟩, h, fun _ hs => ⟨scale_strictConvex hs,
      fun _ => scale_deriv2_pos hs⟩⟩, ?_⟩
  rintro a ⟨ha, he, _, hc, _⟩
  exact le_antisymm ((he _ hp).mp h) ((scale_convex_iff (by linarith [ha.1] : 1 < a)).mp hc)

/-- The global physical curvature assertion is equivalent to a differential
inequality for the real logarithm of the Riemann zeta function. -/
theorem log_zeta_iff :
    (∀ T ∈ Ioo (0 : ℝ) 1, 0 < deriv (deriv CB) T) ↔
    (∀ β : ℝ, 1 < β →
      0 < 6 * β ^ 2 * deriv (deriv logZeta) β +
        6 * β ^ 3 * deriv (deriv (deriv logZeta)) β +
        β ^ 4 * deriv (deriv (deriv (deriv logZeta))) β) := by
  constructor
  · intro h β hb
    have hp := zero_lt_one.trans hb
    exact (logZeta_pointwise_iff hb).mp (h _ ⟨inv_pos.mpr hp, (inv_lt_one₀ hp).mpr hb⟩)
  · intro h T ht
    have hb := (one_lt_inv₀ ht.1).mpr ht.2
    simpa only [inv_inv] using (logZeta_pointwise_iff hb).mpr (h _ hb)

/-- Fourth-order inequality on the real zeta half-line, stated without
thermodynamic definitions. -/
theorem log_zeta_differential_inequality (β : ℝ) (hb : 1 < β) :
    let L := fun b : ℝ => Real.log (riemannZeta (b : ℂ)).re
    0 < 6 * β ^ 2 * deriv (deriv L) β +
        6 * β ^ 3 * deriv (deriv (deriv L)) β +
        β ^ 4 * deriv (deriv (deriv (deriv L))) β :=
  log_zeta_iff.mp (fun _ ht => bosonic_limit_deriv2_pos ht) β hb

/-- Strict increase for every nonempty finite bosonic prefix, the infinite
zeta gas and all integral orders at least two. -/
theorem capacity_monotonicity :
    (∀ k, 1 ≤ k → StrictMonoOn (CBFin k) (Ioc 0 1)) ∧
    StrictMonoOn CB (Ioo 0 1) ∧
    (∀ m, 2 ≤ m → StrictMonoOn (Cm m) (Ioo 0 1)) :=
  ⟨fun _ => bosonic_finite_strictMono, bosonic_limit_strictMono, fun _ => mfree_strictMono⟩

/-- Fermions. The tenth prime is necessary and sufficient. -/
theorem sharp_fermionic_threshold :
    prime 8 = 23 ∧ prime 9 = 29 ∧
    (∀ k, (∀ T ∈ Ioc (0 : ℝ) 1, 0 < deriv (CFFin k) T) ↔ 10 ≤ k) ∧
    (∀ k, StrictMonoOn (CFFin k) (Ioc 0 1) ↔ 10 ≤ k) ∧
    (∀ k, 1 ≤ k → k ≤ 9 → deriv (CFFin k) 1 < 0 ∧
      (∃! c : ℝ, c ∈ Ioo (0 : ℝ) 1 ∧ deriv (CFFin k) c = 0) ∧
      ∃ c ∈ Ioo (0 : ℝ) 1,
        c⁻¹ ∈ Ioo ((peakIndex k : ℝ) / 1000000) (((peakIndex k : ℝ) + 1) / 1000000) ∧
        deriv (CFFin k) c = 0 ∧
        (∀ T ∈ Ioo 0 c, 0 < deriv (CFFin k) T) ∧
        (∀ T ∈ Ioc c 1, deriv (CFFin k) T < 0) ∧
        ∀ T ∈ Ioc 0 1, T ≠ c → CFFin k T < CFFin k c) ∧
    (∀ T ∈ Ioo (0 : ℝ) 1, 0 < deriv CF T) ∧ StrictMonoOn CF (Ioo 0 1) := by
  refine ⟨ninth_prime, tenth_prime, fermionic_cutoff, fermionic_strictMono_iff, ?_,
    fun _ h => fermionic_limit_deriv_pos h, fermionic_limit_strictMono⟩
  intro k h h'
  refine ⟨fermionic_wall_negative h h', ?_, schottky_peak h h'⟩
  obtain ⟨c, hc, _, he, hl, hr, _⟩ := schottky_peak h h'
  refine ⟨c, ⟨hc, he⟩, ?_⟩
  rintro t ⟨ht, hz⟩
  rcases lt_trichotomy t c with htc | htc | htc
  · exact ((hl t ⟨ht.1, htc⟩).ne' hz).elim
  · exact htc
  · exact ((hr t ⟨htc, ht.2.le⟩).ne hz).elim

/-- Bosons. The sixty-first prime is necessary and sufficient. -/
theorem sharp_bosonic_threshold :
    prime 59 = 281 ∧ prime 60 = 283 ∧
    (∀ k, (∀ T ∈ Ioc (0 : ℝ) 1, 0 < deriv (deriv (CBFin k)) T) ↔ 61 ≤ k) ∧
    (∀ k, StrictConvexOn ℝ (Ioc 0 1) (CBFin k) ↔ 61 ≤ k) ∧
    (∀ k, 1 ≤ k → k ≤ 60 → ¬ ConvexOn ℝ (Ioc 0 1) (CBFin k) ∧
      (∀ T ∈ Icc (1000 / 1001 : ℝ) 1, deriv (deriv (CBFin k)) T < 0) ∧
      ∃! t : ℝ, t ∈ Ioo (0 : ℝ) 1 ∧ BosonInflection k t) ∧
    (∃ t ∈ Ioo (0.996368 : ℝ) 0.996370, BosonInflection 60 t) ∧
    (∃ t ∈ Ioo (1.000775 : ℝ) 1.000777, BosonInflection 61 t) ∧
    (∀ T ∈ Ioo (0 : ℝ) 1, 0 < deriv (deriv CB) T) ∧ StrictConvexOn ℝ (Ioo 0 1) CB :=
  ⟨sixtieth_prime, sixty_first_prime, bosonic_cutoff, bosonic_strictConvex_iff,
    fun _ h h' => ⟨bosonic_not_convex h h', fun _ ht => bosonic_concave_near_one h h' ht,
      subcritical_inflection h h'⟩, bosonic_wall_crossing.1, bosonic_wall_crossing.2,
    fun _ h => bosonic_limit_deriv2_pos h, bosonic_limit_strictConvex⟩

/-- Sharp finite cutoffs for three occupation caps, including their terminal
primes. Each cutoff controls both positive curvature and strict convexity. -/
theorem finite_mfree_thresholds :
    prime 65 = 317 ∧ prime 62 = 307 ∧
    FiniteOrderCutoff 3 66 ∧ FiniteOrderCutoff 4 63 ∧ FiniteOrderCutoff 5 63 :=
  ⟨(Bounds.candidate_eq (by decide)).trans (by decide +kernel),
    (Bounds.candidate_eq (by decide)).trans (by decide +kernel),
    finite_order_cutoff (by decide) (by decide) (by decide) Bounds.third,
    finite_order_cutoff (by decide) (by decide) (by decide) Bounds.fourth,
    finite_order_cutoff (by decide) (by decide) (by decide) Bounds.fifth⟩

/-- The Pauli gas is the unique finite order that breaks convexity. The
endpoints below are certified brackets for the two inflection temperatures. -/
theorem exact_convexity_dichotomy :
    (∀ (m : ℕ), 2 ≤ m → ∀ T ∈ Ioo (0 : ℝ) 1,
      Cm m T = CB T - CB (T / m) ∧
      deriv (deriv (Cm m)) T =
        deriv (deriv CB) T - ((m : ℝ) ^ 2)⁻¹ * deriv (deriv CB) (T / m)) ∧
    (∀ T ∈ Ioo (0 : ℝ) 1, Cm 2 T = CF T) ∧
    (∃ l ∈ Ioo (0.189770 : ℝ) 0.189772, ∃ r ∈ Ioo (0.257555 : ℝ) 0.257557,
      CurvatureWindow CF l r ∧ CurvatureWindow (Cm 2) l r) ∧
    (∃! p : ℝ × ℝ, CurvatureWindow (Cm 2) p.1 p.2) ∧
    (∀ m, 2 ≤ m → ((∃ T ∈ Ioo (0 : ℝ) 1, deriv (deriv (Cm m)) T < 0) ↔ m = 2)) ∧
    (∀ m, 2 ≤ m → (ConvexOn ℝ (Ioo 0 1) (Cm m) ↔ 3 ≤ m)) ∧
    (∀ m, 3 ≤ m → StrictConvexOn ℝ (Ioo 0 1) (Cm m) ∧
      ∀ T ∈ Ioo (0 : ℝ) 1, 0 < deriv (deriv (Cm m)) T) ∧
    StrictConvexOn ℝ (Ioo 0 1) CB := by
  refine ⟨fun _ hm _ ht => ⟨capacity_scaling hm ht, curvature_scaling hm ht⟩,
    fun _ ht => pauli_capacity ht, ?_, order_two_unique_window,
    fun _ hm => (integer_scale_corollary hm).2.1, fun _ hm => (integer_scale_corollary hm).1,
    fun m hm => (integer_scale_corollary (by omega : 2 ≤ m)).2.2 hm,
    bosonic_limit_strictConvex⟩
  obtain ⟨l, hl, r, hr, h⟩ := pauli_window
  exact ⟨l, hl, r, hr, h, order_two_window h⟩

end PrimonConvexity
