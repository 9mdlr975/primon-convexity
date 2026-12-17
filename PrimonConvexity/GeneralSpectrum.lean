import Mathlib.Analysis.Convex.Deriv
import PrimonConvexity.ModeZeros

/-!
# A finite test for arbitrary discrete bosonic spectra

Modes need no ordering or arithmetic structure. Repeated energies encode
multiplicity. The finite theorem differentiates the capacity directly.
For an infinite spectrum, the caller supplies the convergence and
termwise differentiation specific to that spectrum.
-/

noncomputable section
open Set Finset Filter
open scoped Topology

namespace PrimonConvexity

variable {ι : Type*} {E : ι → ℝ} {P S : Finset ι} {c R T : ℝ}

/-- Physical capacity on a finite set of modes. -/
def spectrumCapacity (E : ι → ℝ) (S : Finset ι) (T : ℝ) :=
  ∑ i ∈ S, mode 1 (T⁻¹ * E i)

def spectrumBend (E : ι → ℝ) (S : Finset ι) (T : ℝ) :=
  ∑ i ∈ S, bend 1 (T⁻¹ * E i)

theorem spectrum_deriv (hE : ∀ i ∈ S, 0 < E i) (hT : 0 < T) :
    HasDerivAt (spectrumCapacity E S) (∑ i ∈ S, T⁻¹ * slope 1 (T⁻¹ * E i)) T :=
  HasDerivAt.fun_sum (fun i hi => hasDerivAt_capacityFactor le_rfl (hE i hi) hT)

theorem spectrum_curvature (hE : ∀ i ∈ S, 0 < E i) (hT : 0 < T) :
    deriv (deriv (spectrumCapacity E S)) T = T⁻¹ ^ 2 * spectrumBend E S T := by
  have hd : HasDerivAt (fun t : ℝ => ∑ i ∈ S, t⁻¹ * slope 1 (t⁻¹ * E i))
      (∑ i ∈ S, T⁻¹ ^ 2 * bend 1 (T⁻¹ * E i)) T :=
    HasDerivAt.fun_sum (fun i hi => hasDerivAt_slopeFactor le_rfl (hE i hi) hT)
  rw [spectrumBend, mul_sum]
  exact (hd.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds hT] with _ ht using (spectrum_deriv hE ht).deriv)).deriv

theorem spectrum_gap_mode (hc : ModeCrossing (bend 1) c) (ht : T ∈ Ioc 0 R)
    {e : ℝ} (he : R * c < e) : 0 < bend 1 (T⁻¹ * e) := by
  apply hc.above
  rw [inv_mul_eq_div, lt_div_iff₀' ht.1]
  exact (mul_le_mul_of_nonneg_right ht.2 hc.pos.le).trans_lt he

/-- A positive prefix remains strictly convex after adding any finite
collection above the energy gap, uniformly for all temperatures up to R. -/
theorem spectrum_prefix_strictConvex (hc : ModeCrossing (bend 1) c)
    (hE : ∀ i ∈ S, 0 < E i) (hp : P ⊆ S)
    (hpre : ∀ t ∈ Ioc 0 R, 0 < spectrumBend E P t)
    (hgap : ∀ i ∈ S, i ∉ P → R * c < E i) :
    StrictConvexOn ℝ (Ioc 0 R) (spectrumCapacity E S) := by
  apply strictConvexOn_of_deriv2_pos' (convex_Ioc _ _)
    (fun _ ht => (spectrum_deriv hE ht.1).continuousAt.continuousWithinAt)
  intro t ht
  change 0 < deriv (deriv (spectrumCapacity E S)) t
  rw [spectrum_curvature hE ht.1]
  apply mul_pos (pow_pos (inv_pos.mpr ht.1) _)
  exact (hpre t ht).trans_le (sum_le_sum_of_subset_of_nonneg hp
    (fun i hi hn => (spectrum_gap_mode hc ht (hgap i hi hn)).le))

/-- With a gap for every mode, no separate prefix calculation is needed. -/
theorem spectrum_gap_strictConvex (hc : ModeCrossing (bend 1) c)
    (hR : 0 < R) (hs : S.Nonempty) (hgap : ∀ i ∈ S, R * c < E i) :
    StrictConvexOn ℝ (Ioc 0 R) (spectrumCapacity E S) :=
  spectrum_prefix_strictConvex (P := S) hc
    (fun i hi => (mul_pos hR hc.pos).trans (hgap i hi)) (by exact subset_refl _)
    (fun _ ht => sum_pos (fun i hi => spectrum_gap_mode hc ht (hgap i hi)) hs)
    (fun i hi _ => hgap i hi)

/-- Infinite-spectrum version on an open interval. -/
theorem spectrum_series_strictConvex {C : ℝ → ℝ} (hc : ModeCrossing (bend 1) c)
    (hpre : ∀ t ∈ Ioo 0 R, 0 < spectrumBend E P t)
    (hgap : ∀ i, i ∉ P → R * c < E i)
    (hs : ∀ t ∈ Ioo 0 R, Summable fun i => bend 1 (t⁻¹ * E i))
    (hd : ContinuousOn C (Ioo 0 R))
    (he : ∀ t ∈ Ioo 0 R, deriv (deriv C) t = t⁻¹ ^ 2 * ∑' i, bend 1 (t⁻¹ * E i)) :
    StrictConvexOn ℝ (Ioo 0 R) C := by
  apply strictConvexOn_of_deriv2_pos' (convex_Ioo _ _) hd
  intro t ht
  change 0 < deriv (deriv C) t
  rw [he t ht]
  apply mul_pos (pow_pos (inv_pos.mpr ht.1) _)
  exact (hpre t ht).trans_le ((hs t ht).sum_le_tsum P (fun i hi =>
    (spectrum_gap_mode hc ⟨ht.1, ht.2.le⟩ (hgap i hi)).le))

end PrimonConvexity
