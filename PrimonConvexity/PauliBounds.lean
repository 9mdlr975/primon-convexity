import PrimonConvexity.PauliTail

/-!
# The five inverse-temperature regions

The normalized curvature is positive on the two outer regions and negative
on the central region. In each remaining region we prove a strict sign for
its derivative. The remainder estimates use primes 229 and 113 respectively.
-/

noncomputable section

open Set

namespace PrimonConvexity

open Bounds

private theorem hot :
    cover fermionBend 5 110 3750000 1000000
      [⟨1050000, 2, 100⟩, ⟨1150000, 2, 100⟩, ⟨1300000, 2, 80⟩, ⟨1500000, 2, 55⟩,
       ⟨1750000, 2, 40⟩, ⟨2000000, 2, 28⟩, ⟨2250000, 2, 20⟩, ⟨2500000, 2, 18⟩,
       ⟨2750000, 2, 18⟩, ⟨3000000, 3, 14⟩, ⟨3250000, 4, 16⟩, ⟨3400000, 3, 16⟩,
       ⟨3550000, 5, 16⟩, ⟨3650000, 5, 18⟩, ⟨3750000, 10, 18⟩] = true := by
  decide +kernel

private theorem cold :
    cover fermionBend 5 110 7500000 5400000
      [⟨5500000, 6, 7⟩, ⟨6000000, 15, 6⟩, ⟨6500000, 4, 3⟩, ⟨7500000, 3, 2⟩] = true := by
  decide +kernel

private theorem central :
    negGrid fermionBend 4000000 5100000 120 50 20000 = true := by decide +kernel

private theorem falling :
    negGrid fermionDrift 3750000 4000000 20 15 0 = true := by decide +kernel

private theorem rising :
    sumGrid fermionDrift 5100000 5400000 16 30 300000 = true := by decide +kernel

variable {β : ℝ}

theorem pauli_positive_of_prefix {k : ℕ} (hβ : 1 < β) (hk : 61 ≤ k)
    (hp : 0 < prefixSum (bend (-1)) k β) : 0 < series (bend (-1)) β :=
  hp.trans_le (prefix_le_series (bend_decays (by norm_num)) hβ
    (fun _ hi => (fermion_bend_pos (tail_energy hβ.le (hk.trans hi))).le))

theorem pauli_hot_positive (hβ : 1 < β) (hu : β ≤ 15 / 4) :
    0 < series (bend (-1)) β := by
  apply pauli_positive_of_prefix (k := 110) hβ (by decide)
  exact cover_sound encloses_fermion (fun h => fermion_bend_pos (by simpa using h))
    hot hβ.le (by norm_num [Bounds.read]; linarith) (by norm_num [Bounds.read]; linarith)

theorem pauli_cold_positive (hl : 27 / 5 ≤ β) :
    0 < series (bend (-1)) β := by
  have hβ : 1 < β := by linarith
  apply pauli_positive_of_prefix (k := 110) hβ (by decide)
  rcases le_total β (15 / 2) with hu | hu
  · exact cover_sound encloses_fermion (fun h => fermion_bend_pos (by simpa using h))
      cold hβ.le (by norm_num [Bounds.read]; linarith) (by norm_num [Bounds.read]; linarith)
  · exact prefixSum_pos (by decide) (fun i => fermion_bend_pos (cold_energy hu i))

theorem pauli_central_negative (h : β ∈ Icc 4 (51 / 10)) :
    series (bend (-1)) β < 0 := by
  have hβ : 4 ≤ β := h.1
  have ht : ∀ i, 49 < i → 5 ≤ β * energy i := by
    intro i hi
    exact_mod_cast tailTest_sound (t := 5) (k := 50) (l := 4000000) (by decide +kernel)
      (by norm_num [Bounds.read]; exact hβ) hi
  have hp : prime 49 = 229 := (candidate_eq (by decide)).trans (by decide +kernel)
  have hu := fermion_series_upper (by linarith) ht
  have he := negGrid_sound encloses_fermion (by decide) (by decide) central
    (by linarith : 1 ≤ β) (by norm_num [Bounds.read]; exact hβ)
    (by norm_num [Bounds.read]; linarith [h.2])
  rw [hp] at hu
  norm_num [Bounds.read] at he hu
  linarith

theorem pauli_drift_negative (h : β ∈ Icc (15 / 4) 4) :
    series (drift (-1)) β < 0 := by
  have hβ : 1 < β := by linarith [h.1]
  have he := negGrid_sound encloses_drift (by decide) (by decide) falling hβ.le
    (by norm_num [Bounds.read]; linarith [h.1]) (by norm_num [Bounds.read]; exact h.2)
  rw [read_zero, neg_zero] at he
  refine lt_of_le_of_lt (series_le_prefix (drift_decays (by norm_num)) hβ ?_) he
  intro i hi
  apply (fermion_drift_bounds _).2
  exact_mod_cast tailTest_sound (t := 12) (l := 3750000) (by decide +kernel)
    (by norm_num [Bounds.read]; linarith [h.1] : Bounds.read 3750000 ≤ β) hi

theorem pauli_drift_positive (h : β ∈ Icc (51 / 10) (27 / 5)) :
    0 < series (drift (-1)) β := by
  have hβ : 5 ≤ β := by linarith [h.1]
  have ht : ∀ i, 29 < i → 12 ≤ β * energy i := by
    intro i hi
    exact_mod_cast tailTest_sound (t := 12) (k := 30) (l := 5000000) (by decide +kernel)
      (by norm_num [Bounds.read]; exact hβ) hi
  have hp : prime 29 = 113 := (candidate_eq (by decide)).trans (by decide +kernel)
  have hu := fermion_drift_lower hβ ht
  have he := sumGrid_sound encloses_drift (by decide) (by decide) rising
    (by linarith : 1 ≤ β) (by norm_num [Bounds.read]; linarith [h.1])
    (by norm_num [Bounds.read]; linarith [h.2])
  rw [hp] at hu
  norm_num [Bounds.read] at he hu
  linarith

end PrimonConvexity
