import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import PrimonConvexity.Bounds.Grid

/-!
# The two single-mode sign changes

The boson curvature numerator, multiplied by `exp x / 2`, has third
derivative `(x² - 6) sinh x`. Its first three Taylor data vanish at zero.
Three applications of Rolle's theorem therefore rule out two distinct
positive zeros. The fermion slope numerator is strictly increasing.
-/

noncomputable section

open Set Real

namespace PrimonConvexity

/-- Strict change from negative to positive at `c`, on the positive ray. -/
structure ModeCrossing (f : ℝ → ℝ) (c : ℝ) : Prop where
  pos : 0 < c
  zero : f c = 0
  below : ∀ x ∈ Ioo 0 c, f x < 0
  above : ∀ x, c < x → 0 < f x

theorem ModeCrossing.zero_iff {c x : ℝ} {f : ℝ → ℝ} (h : ModeCrossing f c) (hx : 0 < x) :
    f x = 0 ↔ x = c := by
  refine ⟨fun he => ?_, fun e => e.symm ▸ h.zero⟩
  rcases lt_trichotomy x c with ht | ht | ht
  · exact ((h.below x ⟨hx, ht⟩).ne he).elim
  · exact ht
  · exact ((h.above x ht).ne' he).elim

private def TwoZeros (f : ℝ → ℝ) : Prop :=
  ∃ x y : ℝ, 0 < x ∧ x < y ∧ f x = 0 ∧ f y = 0

private theorem crossing_of_signs {f : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hc : ContinuousOn f (Ioi 0)) (h : ¬TwoZeros f) (hl : f a < 0) (hr : 0 < f b) :
    ∃ c ∈ Ioo a b, ModeCrossing f c := by
  obtain ⟨c, he, hz⟩ := intermediate_value_Ioo hab.le
    (hc.mono (show Icc a b ⊆ Ioi 0 from fun _ hx => ha.trans_le hx.1))
    (show (0 : ℝ) ∈ Ioo _ _ from ⟨hl, hr⟩)
  have hp := ha.trans he.1
  refine ⟨c, he, hp, hz, ?_, ?_⟩
  · intro x hx
    by_contra! hn
    have h₁ : ContinuousOn f (Ioo 0 c) := hc.mono (fun _ hu => hu.1)
    obtain ⟨z, hzc, hf⟩ := isPreconnected_Ioo.intermediate_value
      (show a ∈ Ioo 0 c from ⟨ha, he.1⟩) hx h₁ (show (0 : ℝ) ∈ Icc _ _ from ⟨hl.le, hn⟩)
    exact h ⟨z, c, hzc.1, hzc.2, hf, hz⟩
  · intro x hx
    by_contra! hn
    have h₁ : ContinuousOn f (Ioi c) := hc.mono (Ioi_subset_Ioi hp.le)
    obtain ⟨z, hzc, hf⟩ := isPreconnected_Ioi.intermediate_value
      (mem_Ioi.mpr hx) (mem_Ioi.mpr he.2) h₁ (show (0 : ℝ) ∈ Icc _ _ from ⟨hn, hr.le⟩)
    exact h ⟨c, z, hp, hzc, hz, hf⟩

private theorem TwoZeros.next {f g : ℝ → ℝ} (h : TwoZeros f)
    (h0 : f 0 = 0) (hd : ∀ x, HasDerivAt f (g x) x) : TwoZeros g := by
  obtain ⟨x, y, hx, hy, he, hf⟩ := h
  have hc : Continuous f := continuous_iff_continuousAt.mpr (fun z => (hd z).continuousAt)
  obtain ⟨u, hu, h₁⟩ := exists_hasDerivAt_eq_zero (f' := g) hx hc.continuousOn
    (h0.trans he.symm) (fun z _ => hd z)
  obtain ⟨v, hv, h₂⟩ := exists_hasDerivAt_eq_zero (f' := g) hy hc.continuousOn
    (he.trans hf.symm) (fun z _ => hd z)
  exact ⟨u, v, hu.1, hu.2.trans hv.1, h₁, h₂⟩

private def A (x : ℝ) := (x ^ 2 + 6) * cosh x - 6 * x * sinh x + 2 * x ^ 2 - 6
private def A₁ (x : ℝ) := -4 * x * cosh x + x ^ 2 * sinh x + 4 * x
private def A₂ (x : ℝ) := (x ^ 2 - 4) * cosh x - 2 * x * sinh x + 4
private def A₃ (x : ℝ) := (x ^ 2 - 6) * sinh x

private theorem dA (x : ℝ) : HasDerivAt A (A₁ x) x := by
  have h := hasDerivAt_id' x
  refine (((((h.fun_pow 2).add_const 6).fun_mul (hasDerivAt_cosh x)).fun_sub
    ((h.const_mul 6).fun_mul (hasDerivAt_sinh x))).fun_add
    ((h.fun_pow 2).const_mul 2) |>.sub_const 6).congr_deriv ?_
  norm_num [A₁]
  ring

private theorem dA₁ (x : ℝ) : HasDerivAt A₁ (A₂ x) x := by
  have h := hasDerivAt_id' x
  refine ((((h.const_mul (-4)).fun_mul (hasDerivAt_cosh x)).fun_add
    ((h.fun_pow 2).fun_mul (hasDerivAt_sinh x))).fun_add (h.const_mul 4)).congr_deriv ?_
  norm_num [A₂]
  ring

private theorem dA₂ (x : ℝ) : HasDerivAt A₂ (A₃ x) x := by
  have h := hasDerivAt_id' x
  refine (((((h.fun_pow 2).sub_const 4).fun_mul (hasDerivAt_cosh x)).fun_sub
    ((h.const_mul 2).fun_mul (hasDerivAt_sinh x))).add_const 4).congr_deriv ?_
  norm_num [A₃]
  ring

private theorem no_two_A : ¬ TwoZeros A := by
  intro h
  have h1 := h.next (by norm_num [A]) dA
  have h2 := h1.next (by norm_num [A₁]) dA₁
  obtain ⟨x, y, hx, hy, he, hf⟩ := h2.next (by norm_num [A₂]) dA₂
  have hx2 := (mul_eq_zero.mp he).resolve_right (sinh_pos_iff.mpr hx).ne'
  have hy2 := (mul_eq_zero.mp hf).resolve_right (sinh_pos_iff.mpr (hx.trans hy)).ne'
  nlinarith

private theorem bend_zero_imp {x : ℝ} (hx : 0 < x) (he : bend 1 x = 0) : A x = 0 := by
  have hd := den_pos (a := 1) le_rfl hx
  have hq := q_pos x
  have hz := (mul_eq_zero.mp he).resolve_left (by positivity)
  have e : A x =
      (x ^ 2 - 6 * x + 6 + 1 * q x * (4 * x ^ 2 - 12) +
        (1 * q x) ^ 2 * (x ^ 2 + 6 * x + 6)) * (exp x / 2) := by
    rw [A, cosh_eq, sinh_eq, q, exp_neg]
    have hp := exp_pos x
    field_simp
    ring
  rw [e, hz, zero_mul]

private theorem no_two_boson : ¬ TwoZeros (bend 1) := by
  rintro ⟨x, y, hx, hy, he, hf⟩
  exact no_two_A ⟨x, y, hx, hy, bend_zero_imp hx he, bend_zero_imp (hx.trans hy) hf⟩

private def P (x : ℝ) := x - 2 - q x * (x + 2)

private theorem dP (x : ℝ) : HasDerivAt P (1 + q x * (x + 1)) x := by
  have h := hasDerivAt_id' x
  refine ((h.sub_const 2).fun_sub ((hasDerivAt_q x).fun_mul (h.add_const 2))).congr_deriv ?_
  ring

private theorem slope_zero_imp {x : ℝ} (hx : 0 < x) (he : slope (-1) x = 0) : P x = 0 := by
  have hd := den_pos (by norm_num : (-1 : ℝ) ≤ 1) hx
  have hq := q_pos x
  have hz := (mul_eq_zero.mp he).resolve_left (by positivity)
  unfold P
  linarith

private theorem no_two_fermion : ¬ TwoZeros (slope (-1)) := by
  have hm : StrictMonoOn P (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi _)
      (fun x _ => (dP x).continuousAt.continuousWithinAt)
    intro x hx
    have hp : 0 < x := interior_subset hx
    have hq := q_pos x
    rw [(dP x).deriv]
    positivity
  rintro ⟨x, y, hx, hy, he, hf⟩
  exact (hm hx (hx.trans hy) hy).ne
    ((slope_zero_imp hx he).trans (slope_zero_imp (hx.trans hy) hf).symm)

open Bounds

private theorem bracket {F : Box → Span} {f : ℝ → ℝ} (hs : Encloses F f)
    (hc : ContinuousOn f (Ioi 0)) (hu : ¬ TwoZeros f)
    (a b p r : ℕ) (ha : 2 / 3 ≤ val a) (hab : val a < val b)
    (hp : 0 < (p : ℝ)) (hr : 0 < (r : ℝ))
    (hl : test 0 0 (F ⟨a, a⟩).opposite = true)
    (hh : test 0 0 (F ⟨b, b⟩) = true)
    (he : logTest p ⟨0, a⟩ = true) (he' : logTest r ⟨b, 10 * scale⟩ = true) :
    ∃ c ∈ Ioo (val a) (val b), exp c ∈ Ioo (p : ℝ) r ∧ ModeCrossing f c := by
  have hn : f (val a) < 0 := by
    simpa using test_sound hl (hs (B := ⟨a, a⟩) ⟨le_rfl, le_rfl⟩ ha).opposite
  have hpos : 0 < f (val b) := by
    simpa using test_sound hh (hs (B := ⟨b, b⟩) ⟨le_rfl, le_rfl⟩ (ha.trans hab.le))
  obtain ⟨c, hi, hf⟩ := crossing_of_signs (by linarith) hab hc hu hn hpos
  refine ⟨c, hi, ⟨?_, ?_⟩, hf⟩
  · exact (exp_log hp).symm.trans_lt (exp_lt_exp.mpr ((logTest_sound hp he).2.trans_lt hi.1))
  · exact (exp_lt_exp.mpr (hi.2.trans_le (logTest_sound hr he').1)).trans_eq (exp_log hr)

/-- The unique positive zero of the single-mode fermionic slope. -/
theorem fermion_mode_threshold :
    ∃ c ∈ Ioo (2.3993572805 : ℝ) 2.3993572806,
      exp c ∈ Ioo (11 : ℝ) 13 ∧ ModeCrossing (slope (-1)) c := by
  have h := bracket encloses_slope
    (fun _ hx => (hasDerivAt_slope (by norm_num) hx).continuousAt.continuousWithinAt) no_two_fermion
    2399357280500000000 2399357280600000000 11 13
    (by norm_num [val, scale]) (by norm_num [val, scale]) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [val, scale] at h ⊢
  exact h

/-- The unique positive zero of the single-mode bosonic curvature. -/
theorem boson_mode_threshold :
    ∃ c ∈ Ioo (4.4911623355 : ℝ) 4.4911623356,
      exp c ∈ Ioo (89 : ℝ) 97 ∧ ModeCrossing (bend 1) c := by
  have h := bracket encloses_boson
    (fun _ hx => (hasDerivAt_bend le_rfl hx).continuousAt.continuousWithinAt) no_two_boson
    4491162335500000000 4491162335600000000 89 97
    (by norm_num [val, scale]) (by norm_num [val, scale]) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [val, scale] at h ⊢
  exact h

end PrimonConvexity
