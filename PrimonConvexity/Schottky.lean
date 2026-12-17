import PrimonConvexity.FermionicCutoff

/-!
# The subcritical Schottky peaks

For each of the nine nonempty subcritical products we certify a region of
strict concavity and the sign of the first derivative on both sides. Two
additional endpoint evaluations localize the unique stationary point to
one millionth in inverse temperature.
-/

noncomputable section

open Set

namespace PrimonConvexity

open Bounds

/-- Lower endpoint in millionths of inverse temperature. Only ranks 1 to 9
are used. -/
def peakIndex : ℕ → ℕ
  | 1 => 3461540
  | 2 => 2668811
  | 3 => 2084484
  | 4 => 1716011
  | 5 => 1457055
  | 6 => 1291360
  | 7 => 1171796
  | 8 => 1088683
  | 9 => 1023279
  | _ => 0

private structure PeakData where
  a : ℕ
  b : ℕ
  hot : ℕ
  cold : ℕ
  middle : ℕ

private def data : ℕ → PeakData
  | 1 => ⟨2660000, 3570000, 1, 1, 1⟩
  | 2 => ⟨2160000, 3370000, 2, 1, 3⟩
  | 3 => ⟨1680000, 2890000, 2, 3, 5⟩
  | 4 => ⟨1460000, 2720000, 2, 3, 5⟩
  | 5 => ⟨1200000, 2260000, 1, 5, 6⟩
  | 6 => ⟨1090000, 2000000, 1, 7, 5⟩
  | 7 => ⟨1020000, 1980000, 1, 6, 5⟩
  | 8 => ⟨1030000, 1690000, 1, 8, 3⟩
  | 9 => ⟨1001000, 1630000, 1, 8, 3⟩
  | _ => ⟨0, 0, 0, 0, 0⟩

private def peakTest (k : ℕ) : Bool :=
  let d := data k
  let i := peakIndex k
  let valid := decide (1000000 < d.a ∧ d.a ≤ i ∧ i + 1 ≤ d.b ∧
    0 < d.hot ∧ 0 < d.cold ∧ 0 < d.middle)
  valid && negGrid fermionSlope 1000000 d.a d.hot k 0 &&
    sumGrid fermionSlope d.b 4500000 d.cold k 0 &&
    negGrid fermionBend d.a d.b d.middle k 0 &&
    negGrid fermionSlope i i 1 k 0 &&
    sumGrid fermionSlope (i + 1) (i + 1) 1 k 0

private theorem checked : allBelow (fun i => peakTest (i + 1)) 9 = true := by decide +kernel

private theorem valid {k : ℕ} (hk : 1 ≤ k) (hu : k ≤ 9) :
    1 < Bounds.read (data k).a ∧
    Bounds.read (data k).a ≤ Bounds.read (peakIndex k) ∧
    Bounds.read (peakIndex k + 1) ≤ Bounds.read (data k).b ∧
    0 < (data k).hot ∧ 0 < (data k).cold ∧ 0 < (data k).middle := by
  have h : peakTest k = true := by
    cases k with
    | zero => omega
    | succ k => exact allBelow_iff.mp checked k hu
  simp only [peakTest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h.1.1.1.1.1
  refine ⟨?_, ?_, ?_, h4⟩
  · rw [Bounds.read, lt_div_iff₀ (by norm_num), one_mul]
    exact_mod_cast h1
  · unfold Bounds.read
    gcongr
  · unfold Bounds.read
    gcongr

private theorem peak_signs {k : ℕ} (hk : 1 ≤ k) (hu : k ≤ 9) :
    let a := Bounds.read (data k).a
    let b := Bounds.read (data k).b
    let l := Bounds.read (peakIndex k)
    let r := Bounds.read (peakIndex k + 1)
    (∀ T : ℝ, 0 < T → b ≤ T⁻¹ → 0 < deriv (CFFin k) T) ∧
    (∀ T : ℝ, 0 < T → T⁻¹ ∈ Icc 1 a → deriv (CFFin k) T < 0) ∧
    (∀ T : ℝ, 0 < T → T⁻¹ ∈ Icc a b → deriv (deriv (CFFin k)) T < 0) ∧
    deriv (CFFin k) l⁻¹ < 0 ∧ 0 < deriv (CFFin k) r⁻¹ := by
  have h : peakTest k = true := by
    cases k with
    | zero => omega
    | succ k => exact allBelow_iff.mp checked k hu
  simp only [peakTest, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨_, hn⟩, hp⟩, hm⟩, hl⟩, hr⟩ := h
  obtain ⟨ha, ha', hb', n, p, m⟩ := valid hk hu
  have e : Bounds.read (peakIndex k) < Bounds.read (peakIndex k + 1) := by
    unfold Bounds.read
    gcongr
    omega
  have h1 := ha.trans_le ha'
  have h2 := h1.trans e
  have h3 := h2.trans_le hb'
  have h4 : k ≤ 1250 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro T hT hB
    rw [(hasDerivAt_CFFin k hT).deriv]
    apply mul_pos (inv_pos.mpr hT)
    rcases le_total T⁻¹ (9 / 2) with hc | hc
    · simpa only [read_zero] using sumGrid_sound encloses_slope p h4 hp
        (h3.le.trans hB) hB (by norm_num [Bounds.read]; linarith)
    exact prefixSum_pos hk (fun i => fermion_slope_pos (by nlinarith [energy_lower i]))
  · intro T hT hB
    rw [(hasDerivAt_CFFin k hT).deriv]
    apply mul_neg_of_pos_of_neg (inv_pos.mpr hT)
    simpa only [read_zero, neg_zero] using negGrid_sound encloses_slope n h4 hn
      hB.1 (by norm_num [Bounds.read]; exact hB.1) hB.2
  · intro T hT hB
    rw [(hasDerivAt_deriv_CFFin k hT).deriv]
    apply mul_neg_of_pos_of_neg (by positivity)
    simpa only [read_zero, neg_zero] using negGrid_sound encloses_fermion m h4 hm
      (ha.le.trans hB.1) hB.1 hB.2
  · have hL := zero_lt_one.trans h1
    rw [(hasDerivAt_CFFin k (inv_pos.mpr hL)).deriv, inv_inv]
    apply mul_neg_of_pos_of_neg hL
    simpa only [read_zero, neg_zero] using negGrid_sound encloses_slope (by decide)
      h4 hl h1.le le_rfl le_rfl
  · have hR := zero_lt_one.trans h2
    rw [(hasDerivAt_CFFin k (inv_pos.mpr hR)).deriv, inv_inv]
    apply mul_pos hR
    simpa only [read_zero] using sumGrid_sound encloses_slope (by decide) h4 hr h2.le le_rfl le_rfl

/-- Every subcritical gas has just one critical temperature, a strict global
maximum. The location is specified to one millionth in inverse temperature. -/
theorem schottky_peak {k : ℕ} (hk : 1 ≤ k) (hu : k ≤ 9) :
    ∃ c ∈ Ioo (0 : ℝ) 1,
      c⁻¹ ∈ Ioo ((peakIndex k : ℝ) / 1000000) (((peakIndex k : ℝ) + 1) / 1000000) ∧
      deriv (CFFin k) c = 0 ∧
      (∀ T ∈ Ioo 0 c, 0 < deriv (CFFin k) T) ∧
      (∀ T ∈ Ioc c 1, deriv (CFFin k) T < 0) ∧
      ∀ T ∈ Ioc 0 1, T ≠ c → CFFin k T < CFFin k c := by
  let a := Bounds.read (data k).a
  let b := Bounds.read (data k).b
  let l := Bounds.read (peakIndex k)
  let r := Bounds.read (peakIndex k + 1)
  obtain ⟨ha, ha', hb', _⟩ := valid hk hu
  have e : l < r := by
    unfold l r Bounds.read
    gcongr
    omega
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hl : 0 < l := ha0.trans_le ha'
  have hr : 0 < r := hl.trans e
  have hb : 0 < b := hr.trans_le hb'
  obtain ⟨cold, hot, middle, left, right⟩ := peak_signs hk hu
  have cont {u v : ℝ} (h : 0 < u) : ContinuousOn (deriv (CFFin k)) (Icc u v) :=
    fun _ ht => (hasDerivAt_deriv_CFFin k (h.trans_le ht.1)).continuousAt.continuousWithinAt
  obtain ⟨c, hci, hc⟩ := intermediate_value_Ioo' ((inv_lt_inv₀ hr hl).mpr e).le
    (cont (inv_pos.mpr hr)) (show (0 : ℝ) ∈ Ioo _ _ from ⟨left, right⟩)
  have hc0 := (inv_pos.mpr hr).trans hci.1
  have hc1 := hci.2.trans ((inv_lt_one₀ hl).mpr (ha.trans_le ha'))
  have hcβ : c⁻¹ ∈ Ioo l r :=
    ⟨(lt_inv_comm₀ hl hc0).mpr hci.2, (inv_lt_comm₀ hc0 hr).mpr hci.1⟩
  have hca : c < a⁻¹ := hci.2.trans_le ((inv_le_inv₀ hl ha0).mpr ha')
  have hcb : b⁻¹ < c := lt_of_le_of_lt ((inv_le_inv₀ hb hr).mpr hb') hci.1
  have hm : StrictAntiOn (deriv (CFFin k)) (Icc b⁻¹ a⁻¹) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (cont (inv_pos.mpr hb))
    intro t ht
    have hti : t ∈ Icc b⁻¹ a⁻¹ := interior_subset ht
    have ht0 := (inv_pos.mpr hb).trans_le hti.1
    exact middle t ht0 ⟨(le_inv_comm₀ ha0 ht0).mpr hti.2, (inv_le_comm₀ ht0 hb).mpr hti.1⟩
  have hs : c ∈ Icc b⁻¹ a⁻¹ := ⟨hcb.le, hca.le⟩
  have hpos : ∀ t ∈ Ioo 0 c, 0 < deriv (CFFin k) t := by
    intro t ht
    rcases le_total t b⁻¹ with he | he
    · exact cold t ht.1 ((le_inv_comm₀ hb ht.1).mpr he)
    · exact hc ▸ hm ⟨he, (ht.2.trans hca).le⟩ hs ht.2
  have hneg : ∀ t ∈ Ioc c 1, deriv (CFFin k) t < 0 := by
    intro t ht
    have ht0 := hc0.trans ht.1
    rcases le_total a⁻¹ t with he | he
    · exact hot t ht0 ⟨(one_le_inv₀ ht0).mpr ht.2, (inv_le_comm₀ ht0 ha0).mpr he⟩
    · exact hc ▸ hm hs ⟨(hcb.trans ht.1).le, he⟩ ht.1
  refine ⟨c, ⟨hc0, hc1⟩, ?_, hc, hpos, hneg, ?_⟩
  · simpa only [l, r, Bounds.read, Nat.cast_add, Nat.cast_one] using hcβ
  intro t ht hne
  rcases lt_or_gt_of_ne hne with he | he
  · have inc : StrictMonoOn (CFFin k) (Ioc 0 c) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
        (fun _ h => (hasDerivAt_CFFin k h.1).continuousAt.continuousWithinAt)
      rwa [interior_Ioc]
    exact inc ⟨ht.1, he.le⟩ ⟨hc0, le_rfl⟩ he
  · have dec : StrictAntiOn (CFFin k) (Icc c 1) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun _ h => (hasDerivAt_CFFin k (hc0.trans_le h.1)).continuousAt.continuousWithinAt)
      rw [interior_Icc]
      exact fun u h => hneg u ⟨h.1, h.2.le⟩
    exact dec ⟨le_rfl, hc1.le⟩ ⟨he.le, ht.2⟩ he

end PrimonConvexity
