import PrimonConvexity.Bounds.BosonDrift
import PrimonConvexity.Limits

/-!
# Lower bounds via secants

For a fixed scale and a finite prefix, write F for the difference of
normalized curvatures. A cell [a,b] passes if
a F(a) > (b-a) max(0,-inf x F'(x)), with the infimum taken over the cell.
This retains cancellation in the derivative near a stationary contact.
-/

noncomputable section
open Set Finset

namespace PrimonConvexity

def gap (f : ℝ → ℝ) (s : ℝ) (x : ℝ) := f x - f (s * x)

theorem gap_deriv {s β : ℝ} (k : ℕ) (hs : 0 < s) (hβ : 0 < β) :
    HasDerivAt (prefixSum (gap (bend 1) s) k)
      (β⁻¹ * prefixSum (gap (drift 1) s) k β) β := by
  have h := (prefix_bend_deriv k hβ).fun_sub
    ((prefix_bend_deriv k (mul_pos hs hβ)).comp β ((hasDerivAt_id' β).const_mul s))
  unfold prefixSum
  simp only [prefixSum, gap, sum_sub_distrib, mul_assoc, Function.comp_def] at h ⊢
  refine h.congr_deriv ?_
  field_simp

theorem gap_series_pos {s β : ℝ} {k : ℕ} (hs : 1 < s) (hβ : 1 < β)
    (ht : ∀ i, k ≤ i → 7 ≤ β * energy i)
    (hp : 0 < prefixSum (gap (bend 1) s) k β) :
    series (bend 1) (s * β) < series (bend 1) β := by
  have hb : 1 < s * β := by nlinarith
  have h := bend_decays (a := 1) le_rfl
  rw [← sub_pos, series, series, ← (h.summable hβ).tsum_sub (h.summable hb)]
  simp only [prefixSum, gap, ← mul_assoc] at hp
  refine hp.trans_le (((h.summable hβ).sub (h.summable hb)).sum_le_tsum _ ?_)
  intro i hi
  have hi' := ht i (by simpa using hi)
  have hl := lt_mul_of_one_lt_left (by linarith : 0 < β * energy i) hs
  rw [mul_assoc]
  exact (sub_pos.mpr (boson_bend_decreasing hi' (hi'.trans hl.le) hl)).le

namespace Bounds

def point (i : ℕ) : Box := ⟨i, i⟩

def compareAt (F : Box → Span) (s : ℕ) (B : Box) :=
  (F B).plus (F ((point (tick s)).mul B)).opposite

theorem compareAt_sound {F : Box → Span} {f : ℝ → ℝ} (hf : Encloses F f)
    {s : ℕ} (hs : 1 ≤ read s) : Encloses (compareAt F s) (gap f (read s)) := by
  intro x B hx h
  have hp : (point (tick s)).Holds (read s) := ⟨(val_tick s).le, (val_tick s).ge⟩
  have hu := h.trans (le_mul_of_one_le_left (by linarith : 0 ≤ x) hs)
  exact (hf hx h).plus (hf (hp.mul hx) hu).opposite

def secant (s k : ℕ) (B : Box) : Bool :=
  let u := aggregate (compareAt bosonBend s) (point B.lo) k
  let v := aggregate (compareAt bosonDrift s) B k
  decide ((B.hi - B.lo) * (v.neg.hi - v.pos.lo) + B.lo * u.neg.hi < B.lo * u.pos.lo)

private theorem secant_pos {a b x d : ℝ} {F D : ℝ → ℝ} (ha : 0 < a)
    (hx : x ∈ Icc a b) (hd : 0 ≤ d) (hu : (b - a) * d < a * F a)
    (h : ∀ z ∈ Icc a b, HasDerivAt F (z⁻¹ * D z) z ∧ -d ≤ D z) : 0 < F x := by
  have hF := pos_of_mul_pos_right ((mul_nonneg (sub_nonneg.mpr (hx.1.trans hx.2)) hd).trans_lt hu) ha.le
  rcases hx.1.eq_or_lt with e | e
  · rwa [← e]
  obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope F (fun y => y⁻¹ * D y) e
    (fun y hy => (h y ⟨hy.1, hy.2.trans hx.2⟩).1.continuousAt.continuousWithinAt)
    (fun y hy => (h y ⟨hy.1.le, hy.2.le.trans hx.2⟩).1)
  have hz0 := ha.trans hz.1
  rw [inv_mul_eq_div, div_eq_div_iff hz0.ne' (sub_pos.mpr e).ne'] at he
  have hu' := mul_le_mul_of_nonneg_right (h z ⟨hz.1.le, hz.2.le.trans hx.2⟩).2 (sub_nonneg.mpr hx.1)
  have he' : 0 < F x * z := by
    linarith only [he, hu', hu, mul_le_mul_of_nonneg_right hx.2 hd,
      mul_le_mul_of_nonneg_right hz.1.le hF.le]
  exact pos_of_mul_pos_left he' hz0.le

theorem secant_sound {B : Box} {β : ℝ} {s k : ℕ}
    (hs : 1 < read s) (hk : k ≤ 1250) (hB : B.Holds β) (hl : 1 ≤ val B.lo)
    (hc : secant s k B = true) : 0 < prefixSum (gap (bend 1) (read s)) k β := by
  let u := aggregate (compareAt bosonBend s) (point B.lo) k
  let v := aggregate (compareAt bosonDrift s) B k
  have h : (B.hi - B.lo) * (v.neg.hi - v.pos.lo) + B.lo * u.neg.hi < B.lo * u.pos.lo :=
    of_decide_eq_true hc
  have h' : (val B.hi - val B.lo) * val (v.neg.hi - v.pos.lo) <
      val B.lo * (val u.pos.lo - val u.neg.hi) := by
    rw [← max_eq_left (sub_nonneg.mpr (hB.1.trans hB.2)), ← val_sub, val, val, val, val, val]
    have hc' : ((B.hi - B.lo : ℕ) : ℝ) * ((v.neg.hi - v.pos.lo : ℕ) : ℝ) +
        (B.lo : ℝ) * u.neg.hi < (B.lo : ℝ) * u.pos.lo := by exact_mod_cast h
    have := scale_pos
    field_simp
    linarith
  have hp := aggregate_sound (compareAt_sound encloses_boson hs.le)
    (show (point B.lo).Holds (val B.lo) from ⟨le_rfl, le_rfl⟩) hl hk
  apply secant_pos (D := prefixSum (gap (drift 1) (read s)) k) (zero_lt_one.trans_le hl)
    hB (val_nonneg _) (h'.trans_le (mul_le_mul_of_nonneg_left hp.1 (val_nonneg _)))
  intro z hz
  have hz1 := hl.trans hz.1
  have hv : v.Holds (prefixSum (gap (drift 1) (read s)) k z) :=
    aggregate_sound (compareAt_sound encloses_bosonDrift hs.le) hz hz1 hk
  refine ⟨gap_deriv k (zero_lt_one.trans hs) (zero_lt_one.trans_le hz1), ?_⟩
  rw [val_sub]
  linarith only [hv.1, le_max_left (val v.neg.hi - val v.pos.lo) 0]

def secantBand (s l : ℕ) (b : Band) : Bool :=
  decide (0 < b.cells ∧ b.terms ≤ 1250) && tailTest 7 l b.terms &&
  allBelow (fun i =>
    let B := cell l b.stop b.cells i
    decide (scale ≤ B.lo) && secant s b.terms B) b.cells

theorem secant_chain {s l r : ℕ} {bs : List Band} {β : ℝ}
    (hs : 1 < read s) (hc : chain (secantBand s) r l bs = true)
    (hβ : 1 < β) (hl : read l ≤ β) (hr : β ≤ read r) :
    series (bend 1) (read s * β) < series (bend 1) β := by
  apply chain_sound hc hl hr
  intro j b h h1 h2
  simp only [secantBand, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨i, hi, hi'⟩ := exists_cell h.1.1.1 h1 h2
  have hh := Bool.and_eq_true_iff.mp (allBelow_iff.mp h.2 i hi)
  have he := val_mono (of_decide_eq_true hh.1)
  rw [val_scale] at he
  exact gap_series_pos hs hβ (fun i hi => by exact_mod_cast tailTest_sound h.1.2 h1 hi)
    (secant_sound hs h.1.1.2 hi' he hh.2)

end Bounds
end PrimonConvexity
