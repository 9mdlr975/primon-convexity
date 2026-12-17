import PrimonConvexity.Defs

/-!
# Integer interval arithmetic

A `Box` encloses a nonnegative real. Endpoints have a common denominator.
Products, powers and quotients are rounded outwards by ordinary natural number
division. A `Span` encloses a signed real by enclosing its two parts separately.
All the evaluation functions use only natural number arithmetic.
-/

noncomputable section

namespace PrimonConvexity.Bounds

def scale : ℕ := 1000000000000000000

theorem scale_pos : 0 < (scale : ℝ) := by norm_num [scale]

def val (n : ℕ) : ℝ := n / (scale : ℝ)

theorem val_nonneg (n : ℕ) : 0 ≤ val n := div_nonneg (Nat.cast_nonneg _) scale_pos.le

theorem val_mono : Monotone val := fun _ _ h =>
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) scale_pos.le

theorem val_strictMono : StrictMono val := fun _ _ h =>
  div_lt_div_of_pos_right (Nat.cast_lt.mpr h) scale_pos

@[simp] theorem val_zero : val 0 = 0 := by simp [val]

@[simp] theorem val_scale : val scale = 1 := div_self scale_pos.ne'

theorem val_add (a b : ℕ) : val (a + b) = val a + val b := by simp [val, add_div]

theorem val_sub (a b : ℕ) : val (a - b) = max (val a - val b) 0 := by
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, val_zero, max_eq_right (sub_nonpos.mpr (val_mono h))]
  · rw [max_eq_left (sub_nonneg.mpr (val_mono h))]
    simp only [val, Nat.cast_sub h, sub_div]

theorem round_down (a b : ℕ) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b := by
  by_cases hb : b = 0
  · simp [hb]
  apply (le_div_iff₀ (by positivity : 0 < (b : ℝ))).mpr
  exact_mod_cast Nat.div_mul_le_self a b

theorem round_up (a b : ℕ) : (a : ℝ) / b ≤ ((a / b + 1 : ℕ) : ℝ) := by
  by_cases hb : b = 0
  · simp [hb]
  apply (div_le_iff₀' (by positivity : 0 < (b : ℝ))).mpr
  exact_mod_cast (Nat.lt_mul_div_succ a (Nat.pos_of_ne_zero hb)).le

theorem val_down (a b : ℕ) : val (a / b) ≤ ((a : ℝ) / b) / scale :=
  div_le_div_of_nonneg_right (round_down a b) scale_pos.le

theorem val_up (a b : ℕ) : ((a : ℝ) / b) / scale ≤ val (a / b + 1) :=
  div_le_div_of_nonneg_right (round_up a b) scale_pos.le

structure Box where
  lo : ℕ
  hi : ℕ
  deriving Repr

namespace Box

def Holds (b : Box) (x : ℝ) : Prop := val b.lo ≤ x ∧ x ≤ val b.hi

variable {b c : Box} {x y : ℝ}

theorem Holds.nonneg (h : b.Holds x) : 0 ≤ x := (val_nonneg _).trans h.1

def const (n : ℕ) : Box := ⟨n * scale, n * scale⟩

theorem const_holds (n : ℕ) : (const n).Holds n := by
  simp [Holds, const, val, mul_div_cancel_right₀ _ scale_pos.ne']

def add (b c : Box) : Box := ⟨b.lo + c.lo, b.hi + c.hi⟩

theorem Holds.add (h : b.Holds x) (k : c.Holds y) : (b.add c).Holds (x + y) := by
  simp only [Holds, Box.add, val_add]
  exact ⟨add_le_add h.1 k.1, add_le_add h.2 k.2⟩

def cut (b c : Box) : Box := ⟨b.lo - c.hi, b.hi - c.lo⟩

theorem Holds.cut (h : b.Holds x) (k : c.Holds y) : (b.cut c).Holds (max (x - y) 0) := by
  simp only [Holds, Box.cut, val_sub]
  exact ⟨max_le_max (sub_le_sub h.1 k.2) le_rfl, max_le_max (sub_le_sub h.2 k.1) le_rfl⟩

theorem Holds.sub (h : b.Holds x) (k : c.Holds y) (hy : y ≤ x) : (b.cut c).Holds (x - y) := by
  simpa only [max_eq_left (sub_nonneg.mpr hy)] using h.cut k

def bigger (b c : Box) : Box := ⟨max b.lo c.lo, max b.hi c.hi⟩

theorem Holds.bigger (h : b.Holds x) (k : c.Holds y) : (b.bigger c).Holds (max x y) := by
  simp only [Holds, Box.bigger, val_mono.map_max]
  exact ⟨max_le_max h.1 k.1, max_le_max h.2 k.2⟩

def times (b : Box) (n : ℕ) : Box := ⟨n * b.lo, n * b.hi⟩

theorem Holds.times (h : b.Holds x) (n : ℕ) : (b.times n).Holds (n * x) := by
  simp only [Holds, Box.times, val, Nat.cast_mul, mul_div_assoc]
  exact ⟨mul_le_mul_of_nonneg_left h.1 (by positivity), mul_le_mul_of_nonneg_left h.2 (by positivity)⟩

def mul (b c : Box) : Box :=
  ⟨b.lo * c.lo / scale, b.hi * c.hi / scale + 1⟩

theorem Holds.mul (h : b.Holds x) (k : c.Holds y) : (b.mul c).Holds (x * y) := by
  have e (i j : ℕ) : ((i * j : ℕ) : ℝ) / scale / scale = val i * val j := by
    simp only [val, Nat.cast_mul]
    ring
  constructor
  · refine (val_down _ _).trans ?_
    rw [e]
    exact mul_le_mul h.1 k.1 (val_nonneg _) h.nonneg
  · refine le_trans ?_ (val_up _ _)
    rw [e]
    exact mul_le_mul h.2 k.2 k.nonneg (val_nonneg _)

def pow (b : Box) (n : ℕ) : Box :=
  ⟨b.lo ^ n * scale / scale ^ n, b.hi ^ n * scale / scale ^ n + 1⟩

theorem Holds.pow (h : b.Holds x) (n : ℕ) : (b.pow n).Holds (x ^ n) := by
  have e (i : ℕ) : ((i ^ n * scale : ℕ) : ℝ) / ((scale ^ n : ℕ) : ℝ) / scale = val i ^ n := by
    have hs := scale_pos
    simp only [val, Nat.cast_mul, Nat.cast_pow, div_pow]
    field_simp
  constructor
  · refine (val_down _ _).trans ?_
    rw [e]
    exact pow_le_pow_left₀ (val_nonneg _) h.1 _
  · refine le_trans ?_ (val_up _ _)
    rw [e]
    exact pow_le_pow_left₀ h.nonneg h.2 _

/-- The divisor is bounded below by one unit of the fixed scale. -/
def div (b c : Box) : Box :=
  ⟨b.lo * scale / c.hi, b.hi * scale / max 1 c.lo + 1⟩

theorem Holds.div (h : b.Holds x) (k : c.Holds y) (hy : val 1 ≤ y) :
    (b.div c).Holds (x / y) := by
  have e (i j : ℕ) : ((i * scale : ℕ) : ℝ) / j / scale = val i / val j := by
    have hs := scale_pos
    rw [Nat.cast_mul, div_right_comm, mul_div_cancel_right₀ _ hs.ne', val, val,
      div_div_div_cancel_right₀ hs.ne']
  have hv := val_zero ▸ val_strictMono (show 0 < 1 by decide)
  constructor
  · refine (val_down _ _).trans ?_
    rw [e]
    exact div_le_div₀ h.nonneg h.1 (lt_of_lt_of_le hv hy) k.2
  · refine le_trans ?_ (val_up _ _)
    rw [e, val_mono.map_max]
    exact div_le_div₀ (val_nonneg _) h.2 (lt_max_of_lt_left hv) (max_le hy k.1)

/-- Squared distance, without subtraction of approximately equal squares. -/
def distSq (b c : Box) : Box := ((b.cut c).pow 2).add ((c.cut b).pow 2)

theorem Holds.distSq (h : b.Holds x) (k : c.Holds y) : (b.distSq c).Holds ((x - y) ^ 2) := by
  have e : (x - y) ^ 2 = max (x - y) 0 ^ 2 + max (y - x) 0 ^ 2 := by
    rcases le_total x y with hxy | hxy
    · rw [max_eq_right (sub_nonpos.mpr hxy), max_eq_left (sub_nonneg.mpr hxy)]
      ring
    · rw [max_eq_right (sub_nonpos.mpr hxy), max_eq_left (sub_nonneg.mpr hxy)]
      ring
  rw [e]
  exact ((h.cut k).pow 2).add ((k.cut h).pow 2)

end Box

/-- An interval for a signed quantity, expressed as a difference. -/
structure Span where
  pos : Box
  neg : Box
  deriving Repr

namespace Span

def Holds (s : Span) (x : ℝ) : Prop :=
  val s.pos.lo - val s.neg.hi ≤ x ∧ x ≤ val s.pos.hi - val s.neg.lo

variable {s t : Span} {x y : ℝ} {b c : Box}

theorem diff (h : b.Holds x) (k : c.Holds y) : Holds ⟨b, c⟩ (x - y) :=
  ⟨sub_le_sub h.1 k.2, sub_le_sub h.2 k.1⟩

def plus (s t : Span) : Span := ⟨s.pos.add t.pos, s.neg.add t.neg⟩

theorem Holds.plus (h : s.Holds x) (k : t.Holds y) : (s.plus t).Holds (x + y) := by
  simp only [Holds, Span.plus, Box.add, val_add]
  constructor <;> linarith only [h.1, h.2, k.1, k.2]

def opposite (s : Span) : Span := ⟨s.neg, s.pos⟩

theorem Holds.opposite (h : s.Holds x) : s.opposite.Holds (-x) :=
  ⟨by simpa [Span.opposite] using neg_le_neg h.2, by simpa [Span.opposite] using neg_le_neg h.1⟩

/-- Multiply only after separating the positive and negative parts. -/
def mul (s : Span) (b : Box) : Span := ⟨b.mul (s.pos.cut s.neg), b.mul (s.neg.cut s.pos)⟩

theorem Holds.mul (h : s.Holds x) (k : b.Holds y) : (s.mul b).Holds (y * x) := by
  have hp : (s.pos.cut s.neg).Holds (max x 0) := by
    simp only [Box.Holds, Box.cut, val_sub]
    exact ⟨max_le_max h.1 le_rfl, max_le_max h.2 le_rfl⟩
  have hn : (s.neg.cut s.pos).Holds (max (-x) 0) := by
    simp only [Box.Holds, Box.cut, val_sub]
    exact ⟨max_le_max h.opposite.1 le_rfl, max_le_max h.opposite.2 le_rfl⟩
  have e : y * x = y * max x 0 - y * max (-x) 0 := by
    rw [← mul_sub, show max x 0 - max (-x) 0 = x from posPart_sub_negPart x]
  rw [e]
  exact diff (k.mul hp) (k.mul hn)

end Span
end PrimonConvexity.Bounds
