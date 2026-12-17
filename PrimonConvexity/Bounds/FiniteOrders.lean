import PrimonConvexity.Bounds.Secant
import PrimonConvexity.Envelope

/-!
# Exact finite order checks

A rejected nonempty prefix has a strict negative witness at β = 1 or
β = 2. The latter handles the smallest prefixes, whose curvature can
already be positive at the wall. Beyond the accepted rank use the
positive tail of the order-independent envelope.
-/

namespace PrimonConvexity.Bounds

private def orderBox (m : ℕ) (B : Box) :=
  (bosonBend B).plus (bosonBend (B.times m)).opposite

private theorem order_sound {m : ℕ} (hm : 3 ≤ m) :
    Encloses (orderBox m) (gap (bend 1) m) := by
  intro x B h hx
  have he : (3 : ℝ) ≤ m := by exact_mod_cast hm
  exact (bosonBend_sound h hx).plus
    (bosonBend_sound (h.times m) (by nlinarith)).opposite

def orderCheck (m K : ℕ) (bs : List Band) : Bool :=
  cover (orderBox m) 5 K 7500000 1000000 bs &&
  allBelow (fun j => let k := j + 1
    test 0 0 (aggregate (orderBox m) (Box.const 1) k).opposite ||
    test 0 0 (aggregate (orderBox m) (Box.const 2) k).opposite) (K - 1)

theorem third : orderCheck 3 66
    [⟨1001000, 3, 66⟩, ⟨1003000, 3, 66⟩, ⟨1007000, 3, 66⟩, ⟨1015000, 3, 66⟩,
     ⟨1030000, 3, 66⟩, ⟨1060000, 3, 66⟩, ⟨1120000, 3, 66⟩, ⟨1250000, 3, 66⟩,
     ⟨1500000, 4, 55⟩, ⟨2000000, 6, 36⟩, ⟨2500000, 8, 18⟩, ⟨3000000, 8, 16⟩,
     ⟨3500000, 14, 12⟩, ⟨4000000, 14, 12⟩, ⟨4500000, 13, 10⟩, ⟨5000000, 7, 8⟩,
     ⟨6000000, 7, 6⟩, ⟨7500000, 3, 4⟩] = true := by decide +kernel

theorem fourth : orderCheck 4 63
    [⟨1001000, 1, 63⟩, ⟨1003000, 2, 63⟩, ⟨1007000, 2, 63⟩, ⟨1015000, 2, 63⟩,
     ⟨1030000, 2, 63⟩, ⟨1060000, 2, 63⟩, ⟨1120000, 3, 63⟩, ⟨1250000, 3, 63⟩,
     ⟨1500000, 4, 55⟩, ⟨2000000, 6, 36⟩, ⟨2500000, 8, 18⟩, ⟨3000000, 6, 16⟩,
     ⟨3500000, 7, 12⟩, ⟨4000000, 6, 12⟩, ⟨4500000, 5, 10⟩, ⟨5000000, 4, 8⟩,
     ⟨6000000, 5, 6⟩, ⟨7500000, 3, 4⟩] = true := by decide +kernel

theorem fifth : orderCheck 5 63
    [⟨1001000, 1, 63⟩, ⟨1003000, 1, 63⟩, ⟨1007000, 2, 63⟩, ⟨1015000, 2, 63⟩,
     ⟨1030000, 2, 63⟩, ⟨1060000, 2, 63⟩, ⟨1120000, 3, 63⟩, ⟨1250000, 3, 63⟩,
     ⟨1500000, 3, 55⟩, ⟨2000000, 6, 36⟩, ⟨2500000, 7, 18⟩, ⟨3000000, 5, 16⟩,
     ⟨3500000, 5, 12⟩, ⟨4000000, 5, 12⟩, ⟨4500000, 4, 10⟩, ⟨5000000, 3, 8⟩,
     ⟨6000000, 5, 6⟩, ⟨7500000, 3, 4⟩] = true := by decide +kernel

variable {m K k : ℕ} {bs : List Band}

theorem order_pos (hm : 3 ≤ m) (hK : 61 ≤ K) (hc : orderCheck m K bs = true)
    (hk : K ≤ k) {β : ℝ} (hb : 1 ≤ β) : 0 < prefixSum (gap (bend 1) m) k β := by
  have he : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have ht {x : ℝ} (hx : 5 ≤ x) : 0 < gap (bend 1) m x :=
    (floorBend_pos hx).trans_le (floorBend_le (by linarith)
      (mul_le_mul_of_nonneg_right he (by linarith : 0 ≤ x)))
  rcases le_total β (15 / 2) with hu | hu
  · have h := cover_sound (order_sound hm) (fun h => ht (by simpa using h))
      (Bool.and_eq_true_iff.mp hc).1 hb (by norm_num [read]; exact hb) (by norm_num [read]; linarith)
    exact h.trans_le (prefixSum_mono hk (fun _ hi => (ht (tail_energy hb (hK.trans hi))).le))
  · exact prefixSum_pos (by omega) (fun i => ht (cold_energy hu i))

theorem order_neg (hm : 3 ≤ m) (hK : K ≤ 1250) (hc : orderCheck m K bs = true)
    (hk : 1 ≤ k) (hu : k < K) : ∃ β : ℝ, 1 ≤ β ∧ prefixSum (gap (bend 1) m) k β < 0 := by
  cases k with
  | zero => omega
  | succ k =>
    have h := allBelow_iff.mp (Bool.and_eq_true_iff.mp hc).2 k (by omega)
    have h1 := aggregate_sound (order_sound hm) (Box.const_holds 1) (by norm_num) (hu.le.trans hK)
    have h2 := aggregate_sound (order_sound hm) (Box.const_holds 2) (by norm_num) (hu.le.trans hK)
    rcases Bool.or_eq_true_iff.mp h with he | he
    · exact ⟨1, by norm_num, by simpa using test_sound he h1.opposite⟩
    · exact ⟨2, by norm_num, by simpa using test_sound he h2.opposite⟩

end PrimonConvexity.Bounds
