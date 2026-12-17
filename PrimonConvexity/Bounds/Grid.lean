import PrimonConvexity.Bounds.Primes
import PrimonConvexity.Bounds.Kernels

/-!
# Closed interval certificates

The outer grid has endpoints in millionths. Internally we subdivide in
fixed-point arithmetic, using the same rounded boundary on both sides.
Adjacent cells therefore cover the entire interval, including its endpoints.
-/

namespace PrimonConvexity.Bounds

def tick (n : ℕ) := n * 1000000000000

noncomputable def read (n : ℕ) : ℝ := (n : ℝ) / 1000000

theorem val_tick (n : ℕ) : val (tick n) = read n := by
  norm_num [val, tick, scale, read]
  ring

def boundary (l r n i : ℕ) : ℕ := (tick l * (n - i) + tick r * i) / n

def cell (l r n i : ℕ) : Box := ⟨boundary l r n i, boundary l r n (i + 1)⟩

private theorem locate {n : ℕ} {u : ℕ → ℝ} {x : ℝ}
    (hn : 0 < n) (hl : u 0 ≤ x) (hr : x ≤ u n) :
    ∃ i < n, u i ≤ x ∧ x ≤ u (i + 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hu : u n ≤ x
    · exact ⟨n, Nat.lt_succ_self n, hu, hr⟩
    have hp : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; contradiction)
    obtain ⟨i, hi, h⟩ := ih hp (le_of_not_ge hu)
    exact ⟨i, by omega, h⟩

theorem exists_cell {l r n : ℕ} {x : ℝ} (hn : 0 < n) (hl : read l ≤ x) (hr : x ≤ read r) :
    ∃ i < n, (cell l r n i).Holds x := by
  apply locate (u := fun i => val (boundary l r n i)) hn
  · simpa [boundary, Nat.mul_div_cancel _ hn, val_tick] using hl
  · simpa [boundary, Nat.mul_div_cancel _ hn, val_tick] using hr

/-- A strict lower bound of `(a - b) / 10^6`, with subtraction in the reals. -/
def test (a b : ℕ) (s : Span) : Bool :=
  decide (s.neg.hi + tick a < s.pos.lo + tick b)

theorem test_sound {a b : ℕ} {s : Span} {x : ℝ} (h : test a b s = true) (hs : s.Holds x) :
    read a - read b < x := by
  have t := val_strictMono (of_decide_eq_true h)
  rw [val_add, val_add, val_tick, val_tick] at t
  linarith only [hs.1, t]

def grid (F : Box → Span) (l r n a b : ℕ) : Bool :=
  allBelow (fun i => test a b (F (cell l r n i))) n

theorem grid_sound {l r n a b : ℕ} {F : Box → Span} {x y : ℝ} (hn : 0 < n)
    (hc : grid F l r n a b = true) (hl : read l ≤ x) (hr : x ≤ read r)
    (hf : ∀ B : Box, B.Holds x → (F B).Holds y) : read a - read b < y := by
  obtain ⟨i, hi, he⟩ := exists_cell hn hl hr
  exact test_sound (allBelow_iff.mp hc i hi) (hf _ he)

def aggregate (F : Box → Span) (B : Box) : ℕ → Span
  | 0 => ⟨Box.const 0, Box.const 0⟩
  | i + 1 => (aggregate F B i).plus (F (B.mul (energyBox i)))

/-- Enclosure contract, needed only above the lowest physical energy. -/
def Encloses (F : Box → Span) (f : ℝ → ℝ) : Prop :=
  ∀ {x : ℝ} {B : Box}, B.Holds x → 2 / 3 ≤ x → (F B).Holds (f x)

theorem encloses_slope : Encloses fermionSlope (slope (-1)) := fun h _ => fermionSlope_sound h
theorem encloses_boson : Encloses bosonBend (bend 1) := fun h => bosonBend_sound h
theorem encloses_fermion : Encloses fermionBend (bend (-1)) := fun h _ => fermionBend_sound h
theorem encloses_drift : Encloses fermionDrift (drift (-1)) := fun h _ => fermionDrift_sound h
theorem encloses_higher : Encloses higherOrder floorBend := fun h => higherOrder_sound h

theorem aggregate_sound {F : Box → Span} {f : ℝ → ℝ} (hf : Encloses F f)
    {B : Box} {β : ℝ} {k : ℕ} (h : B.Holds β) (hβ : 1 ≤ β) (hk : k ≤ 1250) :
    (aggregate F B k).Holds (prefixSum f k β) := by
  induction k with
  | zero =>
    simpa [prefixSum, aggregate] using Span.diff (Box.const_holds 0) (Box.const_holds 0)
  | succ k ih =>
    rw [aggregate, prefixSum, Finset.sum_range_succ]
    apply (ih (by omega)).plus
    apply hf (h.mul (row_sound hk).2)
    have he := energy_lower k
    have hh := le_mul_of_one_le_left (energy_pos k).le hβ
    linarith

/-- Evaluate just the first `k` modes over all cells. -/
def sumGrid (F : Box → Span) (l r n k a : ℕ) : Bool :=
  grid (fun B => aggregate F B k) l r n a 0

/-- Evaluate the negative of a sum, for a strict upper bound. -/
def negGrid (F : Box → Span) (l r n k a : ℕ) : Bool :=
  grid (fun B => (aggregate F B k).opposite) l r n a 0

theorem read_zero : read 0 = 0 := by simp [read]

theorem sumGrid_sound {F : Box → Span} {f : ℝ → ℝ} {l r n k a : ℕ}
    (hf : Encloses F f) (hn : 0 < n) (hk : k ≤ 1250) (hc : sumGrid F l r n k a = true)
    {β : ℝ} (hβ : 1 ≤ β) (hl : read l ≤ β) (hr : β ≤ read r) :
    read a < prefixSum f k β := by
  have h := grid_sound hn hc hl hr (fun _ h => aggregate_sound hf h hβ hk)
  simpa only [read_zero, sub_zero] using h

theorem negGrid_sound {F : Box → Span} {f : ℝ → ℝ} {l r n k a : ℕ}
    (hf : Encloses F f) (hn : 0 < n) (hk : k ≤ 1250) (hc : negGrid F l r n k a = true)
    {β : ℝ} (hβ : 1 ≤ β) (hl : read l ≤ β) (hr : β ≤ read r) :
    prefixSum f k β < -read a := by
  have h := grid_sound hn hc hl hr (fun _ h => (aggregate_sound hf h hβ hk).opposite)
  rw [read_zero, sub_zero] at h
  exact lt_neg.mpr h

end PrimonConvexity.Bounds
