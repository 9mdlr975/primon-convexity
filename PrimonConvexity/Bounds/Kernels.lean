import PrimonConvexity.Bounds.Exp
import PrimonConvexity.SingleMode

/-!
# Enclosures of mode derivatives

The cancellation in `x² - 6x + 6` is handled by evaluating
`(x - 3)² - 3`. The sign of each numerator is accounted for before
multiplication by the positive prefactor.
-/

noncomputable section

namespace PrimonConvexity

/-- Envelope used for all statistics of order at least three. -/
def envelope (y : ℝ) : ℝ := 11 * (y ^ 2 * (y - 3) ^ 2 * q y) / 10

def floorBend (x : ℝ) : ℝ := bend 1 x - envelope (max 6 (3 * x))

namespace Bounds

open Box

variable {x : ℝ} {b : Box}

private theorem Span.Holds.congr {s : Span} {u v : ℝ} (h : s.Holds u) (e : u = v) :
    s.Holds v := e ▸ h

private theorem small_weight (hx : 2 / 3 ≤ x) : q x ≤ 3 / 5 := by
  rw [q, Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
  linarith [Real.add_one_le_exp x]

private theorem denom_one (n : ℕ) : val 1 ≤ (1 + q x) ^ n := by
  have h : 1 ≤ 1 + q x := le_add_of_nonneg_right (q_pos _).le
  exact le_trans (by norm_num [val, scale] : val 1 ≤ 1) (one_le_pow₀ h)

private theorem denom_four (hx : 2 / 3 ≤ x) : val 1 ≤ (1 - q x) ^ 4 := by
  have h : 2 / 5 ≤ 1 - q x := by linarith [small_weight hx]
  exact le_trans (by norm_num [val, scale] : val 1 ≤ (2 / 5 : ℝ) ^ 4)
    (pow_le_pow_left₀ (by norm_num) h _)

def fermionSlope (b : Box) : Span :=
  let r := b.weight
  let factor := ((b.pow 2).mul r).div (((const 1).add r).pow 3)
  let sub := (const 2).add (r.mul (b.add (const 2)))
  (Span.mk b sub).mul factor

theorem fermionSlope_sound (h : b.Holds x) : (fermionSlope b).Holds (slope (-1) x) := by
  have r := h.weight
  have f := ((h.pow 2).mul r).div (((const_holds 1).add r).pow 3)
    (by simpa using (denom_one (x := x) 3))
  have t := (Span.diff h ((const_holds 2).add (r.mul (h.add (const_holds 2))))).mul f
  refine t.congr ?_
  simp only [Nat.cast_ofNat, Nat.cast_one, slope, den]
  ring

private def tailPoly (b : Box) := ((b.pow 2).add (b.times 6)).add (const 6)

private theorem tailPoly_sound (h : b.Holds x) :
    (tailPoly b).Holds (x ^ 2 + 6 * x + 6) := by
  simpa only [Nat.cast_ofNat, tailPoly] using
    (((h.pow 2).add (h.times 6)).add (const_holds 6))

def bosonBend (b : Box) : Span :=
  let r := b.weight
  let factor := ((b.pow 2).mul r).div (((const 1).cut r).pow 4)
  let p := ((b.distSq (const 3)).add (r.mul ((b.pow 2).times 4))).add
    ((r.pow 2).mul (tailPoly b))
  (Span.mk p ((const 3).add (r.times 12))).mul factor

theorem bosonBend_sound (h : b.Holds x) (hx : 2 / 3 ≤ x) :
    (bosonBend b).Holds (bend 1 x) := by
  have r := h.weight
  have h1 : q x ≤ ((1 : ℕ) : ℝ) := by norm_num; linarith [small_weight hx]
  have f := ((h.pow 2).mul r).div (((const_holds 1).sub r h1).pow 4)
    (by simpa using denom_four hx)
  have p := ((h.distSq (const_holds 3)).add (r.mul ((h.pow 2).times 4))).add
    ((r.pow 2).mul (tailPoly_sound h))
  have t := (Span.diff p ((const_holds 3).add (r.times 12))).mul f
  refine t.congr ?_
  simp only [Nat.cast_ofNat, Nat.cast_one, bend, den, one_mul]
  ring

def fermionBend (b : Box) : Span :=
  let r := b.weight
  let factor := ((b.pow 2).mul r).div (((const 1).add r).pow 4)
  let p := ((b.distSq (const 3)).add (r.times 12)).add ((r.pow 2).mul (tailPoly b))
  (Span.mk p ((const 3).add (r.mul ((b.pow 2).times 4)))).mul factor

theorem fermionBend_sound (h : b.Holds x) : (fermionBend b).Holds (bend (-1) x) := by
  have r := h.weight
  have f := ((h.pow 2).mul r).div (((const_holds 1).add r).pow 4)
    (by simpa using (denom_one (x := x) 4))
  have p := ((h.distSq (const_holds 3)).add (r.times 12)).add
    ((r.pow 2).mul (tailPoly_sound h))
  have t := (Span.diff p ((const_holds 3).add (r.mul ((h.pow 2).times 4)))).mul f
  refine t.congr ?_
  simp only [Nat.cast_ofNat, Nat.cast_one, bend, den]
  ring

def fermionDrift (b : Box) : Span :=
  let r := b.weight
  let factor := ((b.pow 2).mul r).div (((const 1).add r).pow 5)
  let u := b.times 24
  let v := (b.pow 2).times 10
  let w := b.pow 3
  let p := (((v.add (const 12)).add (r.mul ((w.times 11).add (const 36)))).add
    ((r.pow 2).mul (u.add (const 36)))).add
    ((r.pow 3).mul (((w.add v).add u).add (const 12)))
  let n := ((w.add u).add (r.mul ((v.times 3).add u))).add
    ((r.pow 2).mul ((w.times 11).add (v.times 3)))
  (Span.mk p n).mul factor

theorem fermionDrift_sound (h : b.Holds x) : (fermionDrift b).Holds (drift (-1) x) := by
  have r := h.weight
  have f := ((h.pow 2).mul r).div (((const_holds 1).add r).pow 5)
    (by simpa using (denom_one (x := x) 5))
  have u := h.times 24
  have v := (h.pow 2).times 10
  have w := h.pow 3
  have p := (((v.add (const_holds 12)).add (r.mul ((w.times 11).add (const_holds 36)))).add
    ((r.pow 2).mul (u.add (const_holds 36)))).add
    ((r.pow 3).mul (((w.add v).add u).add (const_holds 12)))
  have n := ((w.add u).add (r.mul ((v.times 3).add u))).add
    ((r.pow 2).mul ((w.times 11).add (v.times 3)))
  refine ((Span.diff p n).mul f).congr ?_
  simp only [Nat.cast_ofNat, Nat.cast_one, drift, den]
  ring

def envelopeBox (b : Box) : Box :=
  ((((b.pow 2).mul (b.distSq (const 3))).mul b.weight).times 11).div (const 10)

theorem envelopeBox_sound (h : b.Holds x) : (envelopeBox b).Holds (envelope x) := by
  have t := ((((h.pow 2).mul (h.distSq (const_holds 3))).mul h.weight).times 11).div
    (const_holds 10) (by norm_num [val, scale])
  simpa only [envelopeBox, envelope, Nat.cast_ofNat] using t

def higherOrder (b : Box) : Span :=
  (bosonBend b).plus ⟨const 0, envelopeBox ((const 6).bigger (b.times 3))⟩

theorem higherOrder_sound (h : b.Holds x) (hx : 2 / 3 ≤ x) :
    (higherOrder b).Holds (floorBend x) := by
  have k := envelopeBox_sound ((const_holds 6).bigger (h.times 3))
  have t := (bosonBend_sound h hx).plus (Span.diff (const_holds 0) k)
  simpa only [higherOrder, floorBend, Nat.cast_zero, Nat.cast_ofNat, zero_add, sub_eq_add_neg]
    using t

end Bounds
end PrimonConvexity
