import PrimonConvexity.Bounds.Grid
import PrimonConvexity.Tails

/-!
# Piecewise prime certificates

A band gives the right endpoint in millionths of inverse temperature, the
number of equal subdivisions, and the number of modes evaluated. If some
terms are omitted the certificate must show that the first omitted energy
is already in the analytically positive region at the *left* endpoint.
-/

namespace PrimonConvexity.Bounds

structure Band where
  stop : ℕ
  cells : ℕ
  terms : ℕ
  deriving Repr

def tailTest (t l k : ℕ) : Bool :=
  decide (k < 1250 ∧ t * scale ^ 2 ≤ tick l * (energyBox k).lo)

theorem tailTest_sound {t l k : ℕ} (h : tailTest t l k = true) {β : ℝ}
    (hl : read l ≤ β) {i : ℕ} (hi : k ≤ i) : (t : ℝ) ≤ β * energy i := by
  have hh := of_decide_eq_true h
  have h₀ : (t : ℝ) ≤ val (tick l) * val (energyBox k).lo := by
    rw [val, val, ← mul_div_mul_comm, ← sq, le_div_iff₀ (pow_pos scale_pos 2)]
    exact_mod_cast hh.2
  rw [val_tick] at h₀
  have hβ : 0 ≤ β := (by unfold read; positivity : 0 ≤ read l).trans hl
  exact h₀.trans (mul_le_mul hl (((row_sound hh.1).2).1.trans (energy_mono hi)) (val_nonneg _) hβ)

def pass (F : Box → Span) (t K l : ℕ) (b : Band) : Bool :=
  decide (0 < b.cells ∧ b.terms ≤ K ∧ b.terms ≤ 1250) &&
  (decide (b.terms = K) || tailTest t l b.terms) &&
  sumGrid F l b.stop b.cells b.terms 0

/-- Chain a local verification rule along adjacent closed bands. -/
def chain (check : ℕ → Band → Bool) (r : ℕ) : ℕ → List Band → Bool
  | _, [] => false
  | l, b :: bs => check l b && (decide (r ≤ b.stop) || chain check r b.stop bs)

theorem chain_sound {P : Prop} {check : ℕ → Band → Bool} {l r : ℕ} {β : ℝ}
    {bs : List Band} (hc : chain check r l bs = true)
    (hl : read l ≤ β) (hr : β ≤ read r)
    (step : ∀ k b, check k b = true → read k ≤ β → β ≤ read b.stop → P) : P := by
  induction bs generalizing l with
  | nil => simp [chain] at hc
  | cons b bs ih =>
    simp only [chain, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
    rcases le_total β (read b.stop) with hu | hu
    · exact step l b hc.1 hl hu
    rcases hc.2 with he | he
    · exact step l b hc.1 hl (hr.trans (by unfold read; gcongr))
    · exact ih he hu

def cover (F : Box → Span) (t K r l : ℕ) : List Band → Bool :=
  chain (pass F t K) r l

variable {F : Box → Span} {f : ℝ → ℝ} {t K l r : ℕ} {β : ℝ}

theorem pass_sound (hf : Encloses F f) (ht : ∀ {x : ℝ}, (t : ℝ) ≤ x → 0 < f x)
    {b : Band} (hc : pass F t K l b = true)
    (hβ : 1 ≤ β) (hl : read l ≤ β) (hr : β ≤ read b.stop) :
    0 < prefixSum f K β := by
  simp only [pass, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
  have hw := sumGrid_sound hf hc.1.1.1 hc.1.1.2.2 hc.2 hβ hl hr
  rw [read_zero] at hw
  rcases hc.1.2 with he | he
  · rwa [← he]
  · exact hw.trans_le (prefixSum_mono hc.1.1.2.1
      (fun _ hi => (ht (tailTest_sound he hl hi)).le))

theorem cover_sound (hf : Encloses F f) (ht : ∀ {x : ℝ}, (t : ℝ) ≤ x → 0 < f x)
    {bs : List Band} (hc : cover F t K r l bs = true)
    (hβ : 1 ≤ β) (hl : read l ≤ β) (hr : β ≤ read r) :
    0 < prefixSum f K β :=
  chain_sound hc hl hr (fun _ _ h => pass_sound hf ht h hβ)

/-- All nonempty prefixes up to and including `K` are negative for 1 ≤ β ≤ 1.001. -/
def wallTest (F : Box → Span) (K : ℕ) : Bool :=
  allBelow (fun i => test 0 0 (aggregate F ⟨scale, tick 1001000⟩ (i + 1)).opposite) K

theorem wallTest_sound (hf : Encloses F f) (hK : K ≤ 1250) (hc : wallTest F K = true)
    {k : ℕ} (hk : 0 < k) (hk' : k ≤ K) (hβ : 1 ≤ β) (hw : β ≤ 1001 / 1000) :
    prefixSum f k β < 0 := by
  cases k with
  | zero => omega
  | succ k =>
    have h : Box.Holds ⟨scale, tick 1001000⟩ β := by
      simp only [Box.Holds, val_scale, val_tick, read]
      exact ⟨hβ, by norm_num; linarith⟩
    have hu := test_sound (allBelow_iff.mp hc k hk') (aggregate_sound hf h hβ
      (hk'.trans hK)).opposite
    simpa using hu

/-- Check a pair of bounds on the absolute value with the stated sign. -/
def wallRange (F : Box → Span) (k l u : ℕ) (negative : Bool) : Bool :=
  let s := aggregate F (Box.const 1) k
  let z := if negative then s.opposite else s
  test l 0 z && test 0 u z.opposite

theorem wallRange_sound (hf : Encloses F f) {k a b : ℕ} {negative : Bool} (hk : k ≤ 1250)
    (hc : wallRange F k a b negative = true) :
    let y := if negative then -(prefixSum f k 1) else prefixSum f k 1
    read a < y ∧ y < read b := by
  let s := aggregate F (Box.const 1) k
  have h : (Box.const 1).Holds 1 := by simpa using Box.const_holds 1
  have hs : s.Holds (prefixSum f k 1) := aggregate_sound hf h le_rfl hk
  have hz : (if negative then s.opposite else s).Holds
      (if negative then -(prefixSum f k 1) else prefixSum f k 1) := by
    cases negative
    · exact hs
    · exact hs.opposite
  have h' := Bool.and_eq_true_iff.mp hc
  have hl := test_sound h'.1 hz
  have hu := test_sound h'.2 hz.opposite
  rw [read_zero, sub_zero] at hl
  rw [read_zero, zero_sub, neg_lt_neg_iff] at hu
  exact ⟨hl, hu⟩

end PrimonConvexity.Bounds
