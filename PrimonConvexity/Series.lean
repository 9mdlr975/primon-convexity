import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.PSeries
import PrimonConvexity.Growth

/-!
# Termwise differentiation on the physical half-line

For any fixed `s > 1` we majorize the differentiated summands, uniformly
on `β ≥ s`, by a constant multiple of `p^(-(s+1)/2)`. The strict gap
between the two exponents absorbs powers of the logarithm.
-/

noncomputable section

open Real Set Filter
open scoped Topology

namespace PrimonConvexity

/-- Sum over all primes at inverse temperature `β`. -/
def series (f : ℝ → ℝ) (β : ℝ) : ℝ := ∑' i, f (β * energy i)

theorem summable_weight {s : ℝ} (hs : 1 < s) : Summable fun i => q (s * energy i) := by
  refine ((Real.summable_nat_rpow_inv.mpr hs).comp_injective prime_strictMono.injective).congr ?_
  intro i
  rw [q_energy, Real.rpow_neg (prime_pos _).le]
  rfl

theorem summable_logMode (a : ℝ) {β : ℝ} (hβ : 1 < β) :
    Summable fun i => logMode a (β * energy i) := by
  simpa only [logMode, den, neg_mul, sub_eq_add_neg] using
    (Real.summable_log_one_add_of_summable ((summable_weight hβ).mul_left (-a))).mul_left (-a)

/-- A summable upper bound on every ray bounded away from the pole. -/
def Dominated (G : ℕ → ℝ → ℝ) : Prop :=
  ∀ s : ℝ, 1 < s → ∃ u : ℕ → ℝ, Summable u ∧ ∀ i β, s ≤ β → ‖G i β‖ ≤ u i

variable {f g : ℝ → ℝ} {β : ℝ}

theorem Dominated.summable {G : ℕ → ℝ → ℝ} (hG : Dominated G) (hβ : 1 < β) :
    Summable fun i => G i β := by
  obtain ⟨_, hu, h⟩ := hG _ hβ
  exact hu.of_norm_bounded (fun i => h i β le_rfl)

theorem Decays.dominated (hf : Decays f) : Dominated (fun i b => f (b * energy i)) := by
  intro s hs
  let r := (s + 1) / 2
  have hr : 1 < r := by unfold r; linarith
  have hs0 : 0 < s := by linarith
  have hr0 : 0 < r := by linarith
  let δ := 1 - r / s
  have hδ : 0 < δ := sub_pos.mpr ((div_lt_one hs0).mpr (by unfold r; linarith))
  obtain ⟨g, hg, he⟩ := hf
  obtain ⟨C, hC, h⟩ := hg δ hδ
  refine ⟨_, (summable_weight hr).mul_left C, fun i b hb => ?_⟩
  have hl := energy_pos i
  have hx : 2 / 3 ≤ b * energy i := by
    nlinarith [energy_lower i, le_mul_of_one_le_left hl.le (hs.le.trans hb)]
  have hq : r * energy i ≤ r / s * (b * energy i) := by
    calc
      _ = r / s * (s * energy i) := by field_simp
      _ ≤ _ := by gcongr
  simp only [Real.norm_eq_abs, he, abs_mul, abs_of_pos (q_pos _)]
  calc
    _ ≤ q (b * energy i) * (C * exp (δ * (b * energy i))) :=
      mul_le_mul_of_nonneg_left (h _ hx) (q_pos _).le
    _ = C * q (r / s * (b * energy i)) := by
      rw [mul_left_comm, q, q, ← exp_add]
      unfold δ
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left (q_antitone hq) hC

theorem Decays.summable (hf : Decays f) (hβ : 1 < β) :
    Summable fun i => f (β * energy i) := hf.dominated.summable hβ

theorem Decays.with_energy (hf : Decays f) (n : ℕ) :
    Dominated (fun i b => f (b * energy i) * energy i ^ n) := by
  intro s hs
  obtain ⟨u, hu, h⟩ := (hf.mul (Slow.coordinate.pow n)).dominated s hs
  refine ⟨u, hu, fun i b hb => le_trans ?_ (h i b hb)⟩
  have hi := energy_pos i
  have hl := le_mul_of_one_le_left hi.le (hs.le.trans hb)
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hi, abs_of_pos (hi.trans_le hl)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hi.le hl _) (abs_nonneg _)

theorem Decays.with_inverse (hf : Decays f) :
    Dominated (fun i b => b⁻¹ * f (b * energy i)) := by
  intro s hs
  obtain ⟨u, hu, h⟩ := hf.dominated s hs
  refine ⟨u, hu, fun i b hb => le_trans ?_ (h i b hb)⟩
  have h1 := hs.le.trans hb
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le h1))]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h1)

theorem dominated_deriv {F G : ℕ → ℝ → ℝ} (hg : Dominated G)
    (hd : ∀ i b, 1 < b → HasDerivAt (F i) (G i b) b)
    (hs : Summable fun i => F i β) (hβ : 1 < β) :
    HasDerivAt (fun b => ∑' i, F i b) (∑' i, G i β) β := by
  obtain ⟨s, hs1, hsβ⟩ := exists_between hβ
  obtain ⟨u, hu, h⟩ := hg s hs1
  exact hasDerivAt_tsum_of_isPreconnected (g := F) (g' := G) (t := Ioi s) hu
    isOpen_Ioi isPreconnected_Ioi (fun i b hb => hd i b (hs1.trans hb))
    (fun i b hb => h i b (le_of_lt hb)) hsβ hs hsβ

theorem series_deriv (hf : Decays f) (hg : Decays g)
    (hd : ∀ x, 0 < x → HasDerivAt f (g x / x) x) (hβ : 1 < β) :
    HasDerivAt (series f) (β⁻¹ * series g β) β := by
  unfold series
  rw [← tsum_mul_left]
  apply dominated_deriv (F := fun i b => f (b * energy i)) hg.with_inverse _ (hf.summable hβ) hβ
  intro i b hb
  have h := zero_lt_one.trans hb
  have hl := energy_pos i
  refine ((hd _ (mul_pos h hl)).comp b ((hasDerivAt_id' b).mul_const (energy i))).congr_deriv ?_
  field_simp

variable {a : ℝ}

theorem series_mode_deriv (ha : a ≤ 1) (hβ : 1 < β) :
    HasDerivAt (series (mode a)) (β⁻¹ * -series (slope a) β) β := by
  simpa only [series, tsum_neg] using series_deriv (mode_decays ha)
    (slope_decays ha).neg (fun _ => hasDerivAt_mode ha) hβ

theorem series_slope_deriv (ha : a ≤ 1) (hβ : 1 < β) :
    HasDerivAt (series (slope a)) (β⁻¹ * -(series (bend a) β + series (slope a) β)) β := by
  simpa only [series, tsum_neg, ((bend_decays ha).summable hβ).tsum_add
    ((slope_decays ha).summable hβ)] using series_deriv (slope_decays ha)
    ((bend_decays ha).add (slope_decays ha)).neg (fun _ => hasDerivAt_slope ha) hβ

theorem series_bend_deriv (ha : a ≤ 1) (hβ : 1 < β) :
    HasDerivAt (series (bend a)) (β⁻¹ * series (drift a) β) β :=
  series_deriv (bend_decays ha) (drift_decays ha) (fun _ => hasDerivAt_bend ha) hβ

end PrimonConvexity
