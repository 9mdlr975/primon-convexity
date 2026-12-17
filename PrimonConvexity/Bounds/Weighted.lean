import PrimonConvexity.Limits

/-!
# Absolute bounds for the physical bosonic curvature

Apply the factor `β²` once to the signed sum. A lower test uses analytic
positivity for all omitted modes. An upper test fixes a cutoff for a
separate remainder estimate.
-/

namespace PrimonConvexity.Bounds

def weighted (k : ℕ) (B : Box) : Span :=
  (aggregate bosonBend B k).mul (B.pow 2)

theorem weighted_sound {β : ℝ} {k : ℕ} {B : Box} (h : B.Holds β)
    (hβ : 1 ≤ β) (hk : k ≤ 1250) :
    (weighted k B).Holds (β ^ 2 * prefixSum (bend 1) k β) :=
  (aggregate_sound encloses_boson h hβ hk).mul (h.pow 2)

def lowerBand (m l : ℕ) (b : Band) : Bool :=
  decide (0 < b.cells ∧ b.terms ≤ 1250) && tailTest 5 l b.terms &&
  grid (weighted b.terms) l b.stop b.cells m 0

def upperBand (m k l : ℕ) (b : Band) : Bool :=
  decide (0 < b.cells ∧ b.terms = k ∧ k ≤ 1250) &&
  grid (fun B => (weighted k B).opposite) l b.stop b.cells 0 m

variable {m k r l : ℕ} {bs : List Band} {β : ℝ}

theorem lower_chain (hc : chain (lowerBand m) r l bs = true)
    (hβ : 1 < β) (hl : read l ≤ β) (hr : β ≤ read r) :
    read m < β ^ 2 * series (bend 1) β := by
  apply chain_sound hc hl hr
  intro j b h h1 h2
  simp only [lowerBand, Bool.and_eq_true, decide_eq_true_eq] at h
  have hh := grid_sound h.1.1.1 h.2 h1 h2 (fun _ he => weighted_sound he hβ.le h.1.1.2)
  rw [read_zero, sub_zero] at hh
  refine hh.trans_le (mul_le_mul_of_nonneg_left
    (prefix_le_series (bend_decays le_rfl) hβ ?_) (sq_nonneg β))
  intro i hi
  apply (boson_bend_pos _).le
  exact_mod_cast tailTest_sound h.1.2 h1 hi

theorem upper_chain (hc : chain (upperBand m k) r l bs = true)
    (hβ : 1 ≤ β) (hl : read l ≤ β) (hr : β ≤ read r) :
    β ^ 2 * prefixSum (bend 1) k β < read m := by
  apply chain_sound hc hl hr
  intro j b h h1 h2
  simp only [upperBand, Bool.and_eq_true, decide_eq_true_eq] at h
  have hh := grid_sound h.1.1 h.2 h1 h2 (fun _ he => (weighted_sound he hβ h.1.2.2).opposite)
  rwa [read_zero, zero_sub, neg_lt_neg_iff] at hh

end PrimonConvexity.Bounds
