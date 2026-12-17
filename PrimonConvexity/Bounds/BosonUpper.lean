import PrimonConvexity.Bounds.Weighted
import PrimonConvexity.BosonTail

/-!
# Upper curvature certificates

Use eighty terms until inverse temperature eight and eight terms until
twenty-five. At lower temperatures the analytic estimate suffices on its own.
-/

namespace PrimonConvexity.Bounds

private theorem upper₁ : chain (upperBand 65000000 80) 8000000 3000000
    [⟨4000000, 5, 80⟩, ⟨5000000, 3, 80⟩, ⟨6000000, 3, 80⟩,
     ⟨7000000, 3, 80⟩, ⟨8000000, 8, 80⟩] = true := by decide +kernel

private theorem upper₂ : chain (upperBand 72970000 8) 25000000 8000000
    [⟨9000000, 11, 8⟩, ⟨9500000, 13, 8⟩, ⟨9750000, 12, 8⟩, ⟨10000000, 26, 8⟩,
     ⟨10100000, 15, 8⟩, ⟨10200000, 23, 8⟩, ⟨10300000, 30, 8⟩, ⟨10400000, 33, 8⟩,
     ⟨10500000, 32, 8⟩, ⟨10600000, 25, 8⟩, ⟨10700000, 17, 8⟩, ⟨10800000, 12, 8⟩,
     ⟨11000000, 16, 8⟩, ⟨11250000, 11, 8⟩, ⟨11500000, 6, 8⟩, ⟨12000000, 7, 8⟩,
     ⟨13000000, 7, 8⟩, ⟨14000000, 3, 8⟩, ⟨16000000, 3, 8⟩, ⟨18000000, 1, 8⟩,
     ⟨20000000, 1, 8⟩, ⟨25000000, 1, 8⟩] = true := by decide +kernel

private theorem energy80 : 6 ≤ energy 80 := by
  have h := tailTest_sound (k := 80) (t := 6) (l := 1000000) (by decide +kernel)
    (by norm_num [read] : read 1000000 ≤ 1) le_rfl
  simpa using h

private theorem energy8 : 3 ≤ energy 8 := by
  have h := tailTest_sound (k := 8) (t := 3) (l := 1000000) (by decide +kernel)
    (by norm_num [read] : read 1000000 ≤ 1) le_rfl
  simpa using h

private theorem prime80 : prime 80 = 419 :=
  (candidate_eq (by decide)).trans (by decide +kernel)

theorem very_cold_bound {β : ℝ} (hβ : 25 ≤ β) : β ^ 2 * series (bend 1) β ≤ 20 := by
  have he : 2 / 3 ≤ energy 0 := by linarith [energy_lower 0]
  have hh := boson_tail_bound (by norm_num : (2 : ℝ) < 25) hβ (by norm_num) (by norm_num)
    he (by norm_num : (0 : ℝ) ≤ 20)
    (by
      have ht := q_bound_nat (by norm_num : ((15 : ℕ) : ℝ) ≤ (25 - 2) * (2 / 3 : ℝ))
      linarith only [ht])
  norm_num [prime, prefixSum] at hh
  exact hh

theorem curvature_upper {β : ℝ} (hβ : 3 ≤ β) : β ^ 2 * series (bend 1) β < 73 := by
  rcases le_total β 8 with h8 | h8
  · have h := upper_chain upper₁ (by linarith : 1 ≤ β)
      (by norm_num [read]; exact hβ) (by norm_num [read]; exact h8)
    have hh := boson_tail_bound (by norm_num : (2 : ℝ) < 3) hβ (by norm_num) (by norm_num)
      energy80 (by norm_num : (0 : ℝ) ≤ 3000)
      (by
        have ht := q_bound_nat (by norm_num : ((6 : ℕ) : ℝ) ≤ (3 - 2) * (6 : ℝ))
        linarith only [ht])
    rw [prime80] at hh
    norm_num [read] at h hh
    linarith
  rcases le_total β 25 with h25 | h25
  · have h := upper_chain upper₂ (by linarith : 1 ≤ β)
      (by norm_num [read]; exact h8) (by norm_num [read]; exact h25)
    have hh := boson_tail_bound (by norm_num : (2 : ℝ) < 8) h8 (by norm_num) (by norm_num)
      energy8 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by
        have ht := q_bound_nat (by norm_num : ((18 : ℕ) : ℝ) ≤ (8 - 2) * (3 : ℝ))
        linarith only [ht])
    rw [ninth_prime] at hh
    norm_num [read] at h hh
    linarith
  · exact (very_cold_bound h25).trans_lt (by norm_num)

theorem quarter_bound : (4 : ℝ) ^ 2 * series (bend 1) 4 < 14 := by
  have hc : chain (upperBand 13000000 80) 4000000 4000000 [⟨4000000, 1, 80⟩] = true :=
    by decide +kernel
  have h := upper_chain hc (by norm_num : (1 : ℝ) ≤ 4) (by norm_num [read]) (by norm_num [read])
  have hh := boson_tail_bound (by norm_num : (2 : ℝ) < 4) le_rfl (by norm_num) (by norm_num)
    energy80 (by norm_num : (0 : ℝ) ≤ 40)
    (by
      have ht := q_bound_nat (by norm_num : ((12 : ℕ) : ℝ) ≤ (4 - 2) * (6 : ℝ))
      linarith only [ht])
  rw [prime80] at hh
  norm_num [read] at h hh ⊢
  linarith

theorem tenth_bound : 72 < (10 : ℝ) ^ 2 * series (bend 1) 10 := by
  have hc : chain (lowerBand 72000000) 10000000 10000000 [⟨10000000, 1, 8⟩] = true :=
    by decide +kernel
  have h := lower_chain hc (by norm_num : (1 : ℝ) < 10) (by norm_num [read]) (by norm_num [read])
  norm_num [read] at h ⊢
  exact h

end PrimonConvexity.Bounds
