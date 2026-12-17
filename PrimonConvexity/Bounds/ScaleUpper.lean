import PrimonConvexity.Bounds.Secant

/-! # The upper scale certificate on the intermediate inverse temperatures -/

namespace PrimonConvexity.Bounds

private theorem band0 : chain (secantBand 2392929) 4225000 3400000
    [⟨3700000, 7, 14⟩,
     ⟨3900000, 6, 20⟩,
     ⟨4000000, 4, 27⟩,
     ⟨4100000, 6, 32⟩,
     ⟨4150000, 4, 41⟩,
     ⟨4200000, 8, 55⟩,
     ⟨4225000, 7, 75⟩] = true := by decide +kernel

private theorem band1 : chain (secantBand 2392929) 4240000 4225000
    [⟨4240000, 8, 110⟩] = true := by decide +kernel

private theorem band2 : chain (secantBand 2392929) 4245000 4240000
    [⟨4245000, 8, 160⟩] = true := by decide +kernel

private theorem band3 : chain (secantBand 2392929) 4250000 4245000
    [⟨4250000, 8, 160⟩] = true := by decide +kernel

private theorem band4 : chain (secantBand 2392929) 4253000 4250000
    [⟨4253000, 7, 240⟩] = true := by decide +kernel

private theorem band5 : chain (secantBand 2392929) 4255500 4253000
    [⟨4255500, 8, 260⟩] = true := by decide +kernel

private theorem band6 : chain (secantBand 2392929) 4258000 4255500
    [⟨4258000, 8, 260⟩] = true := by decide +kernel

private theorem band7 : chain (secantBand 2392929) 4261000 4258000
    [⟨4261000, 6, 240⟩] = true := by decide +kernel

private theorem band8 : chain (secantBand 2392929) 4270000 4261000
    [⟨4270000, 12, 155⟩] = true := by decide +kernel

private theorem band9 : chain (secantBand 2392929) 4700000 4270000
    [⟨4290000, 11, 95⟩,
     ⟨4320000, 7, 66⟩,
     ⟨4400000, 9, 40⟩,
     ⟨4500000, 5, 25⟩,
     ⟨4700000, 6, 15⟩] = true := by decide +kernel

private theorem band10 : chain (secantBand 2392929) 8100000 4700000
    [⟨5000000, 5, 10⟩,
     ⟨5500000, 5, 7⟩,
     ⟨6000000, 3, 5⟩,
     ⟨7000000, 4, 4⟩,
     ⟨8100000, 3, 3⟩] = true := by decide +kernel

theorem scale_upper_middle {β : ℝ} (hl : 3.4 ≤ β) (hr : β ≤ 8.1) :
    series (bend 1) (2.392929 * β) < series (bend 1) β := by
  rw [show (2.392929 : ℝ) = read 2392929 by norm_num [read]]
  have hs : 1 < read 2392929 := by norm_num [read]
  have hb : 1 < β := by linarith
  have h0 : read 3400000 ≤ β := by norm_num [read] at *; exact hl
  rcases le_total β (read 4225000) with hu | h1
  · exact secant_chain hs band0 hb h0 hu
  rcases le_total β (read 4240000) with hu | h2
  · exact secant_chain hs band1 hb h1 hu
  rcases le_total β (read 4245000) with hu | h3
  · exact secant_chain hs band2 hb h2 hu
  rcases le_total β (read 4250000) with hu | h4
  · exact secant_chain hs band3 hb h3 hu
  rcases le_total β (read 4253000) with hu | h5
  · exact secant_chain hs band4 hb h4 hu
  rcases le_total β (read 4255500) with hu | h6
  · exact secant_chain hs band5 hb h5 hu
  rcases le_total β (read 4258000) with hu | h7
  · exact secant_chain hs band6 hb h6 hu
  rcases le_total β (read 4261000) with hu | h8
  · exact secant_chain hs band7 hb h7 hu
  rcases le_total β (read 4270000) with hu | h9
  · exact secant_chain hs band8 hb h8 hu
  rcases le_total β (read 4700000) with hu | h10
  · exact secant_chain hs band9 hb h9 hu
  exact secant_chain hs band10 hb h10 (by norm_num [read] at hr ⊢; exact hr)

end PrimonConvexity.Bounds
