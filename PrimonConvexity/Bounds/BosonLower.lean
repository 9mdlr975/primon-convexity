import PrimonConvexity.Bounds.Weighted

/-!
# Lower curvature certificates

The smallest margin occurs near inverse temperature 4.217. The narrow
bands there are checked with 28 to 35 modes. The remainder is positive.
-/

namespace PrimonConvexity.Bounds

private theorem nearPole : chain (lowerBand 14000000) 1100000 1000000
    [⟨1100000, 3, 125⟩] = true := by decide +kernel

private theorem lower₁ : chain (lowerBand 12600000) 4050000 1100000
    [⟨1300000, 2, 125⟩, ⟨1500000, 3, 60⟩, ⟨2000000, 6, 50⟩, ⟨2500000, 6, 32⟩,
     ⟨3000000, 12, 18⟩, ⟨3250000, 8, 20⟩, ⟨3500000, 13, 20⟩, ⟨3650000, 12, 20⟩,
     ⟨3800000, 22, 20⟩, ⟨3900000, 20, 25⟩, ⟨4000000, 35, 28⟩, ⟨4050000, 27, 28⟩] = true := by
  decide +kernel

private theorem lower₂ : chain (lowerBand 12600000) 4150000 4050000
    [⟨4100000, 37, 32⟩, ⟨4150000, 52, 35⟩] = true := by decide +kernel

private theorem lower₃ : chain (lowerBand 12600000) 4250000 4150000
    [⟨4250000, 134, 35⟩] = true := by decide +kernel

private theorem lower₄ : chain (lowerBand 12600000) 4350000 4250000
    [⟨4300000, 62, 32⟩, ⟨4350000, 46, 28⟩] = true := by decide +kernel

private theorem lower₅ : chain (lowerBand 12600000) 6700000 4350000
    [⟨4400000, 29, 25⟩, ⟨4500000, 41, 20⟩, ⟨4600000, 21, 15⟩, ⟨4800000, 24, 12⟩,
     ⟨5000000, 12, 8⟩, ⟨5500000, 17, 6⟩, ⟨6000000, 5, 4⟩, ⟨6700000, 3, 4⟩] = true := by
  decide +kernel

theorem curvature_near_pole {β : ℝ} (hβ : 1 < β) (hr : β ≤ 11 / 10) :
    14 < β ^ 2 * series (bend 1) β := by
  have h := lower_chain nearPole hβ (by norm_num [read]; linarith) (by norm_num [read]; linarith)
  norm_num [read] at h
  exact h

theorem curvature_lower {β : ℝ} (hβ : 1 < β) (hr : β ≤ 20 / 3) :
    12.6 < β ^ 2 * series (bend 1) β := by
  rcases le_total β (read 1100000) with h | h
  · have he := lower_chain nearPole hβ (by norm_num [read]; linarith) h
    norm_num [read] at he
    linarith
  rw [show (12.6 : ℝ) = read 12600000 by norm_num [read]]
  rcases le_total β (read 4050000) with h₁ | h₁
  · exact lower_chain lower₁ hβ h h₁
  rcases le_total β (read 4150000) with h₂ | h₂
  · exact lower_chain lower₂ hβ h₁ h₂
  rcases le_total β (read 4250000) with h₃ | h₃
  · exact lower_chain lower₃ hβ h₂ h₃
  rcases le_total β (read 4350000) with h₄ | h₄
  · exact lower_chain lower₄ hβ h₃ h₄
  · exact lower_chain lower₅ hβ h₄ (by norm_num [read]; linarith)

end PrimonConvexity.Bounds
