import PrimonConvexity.Bounds.BosonDrift

/-!
# Transversality certificates for finite bosonic sums

On each closed cell, every prefix either has fixed strict sign or has
strictly positive logarithmic derivative. For larger ranks on the same
cell we can stop after a positive prefix followed by a positive tail.
-/

namespace PrimonConvexity.Bounds

private def transverse (B : Box) (k : ℕ) :=
  let f := aggregate bosonBend B k
  test 0 0 f || test 0 0 f.opposite || test 0 0 (aggregate bosonDrift B k)

private def crossingBand (l : ℕ) (b : Band) : Bool :=
  decide (0 < b.cells ∧ b.terms ≤ 61) &&
    (decide (b.terms = 61) ||
      (tailTest 5 l b.terms && sumGrid bosonBend l b.stop b.cells b.terms 0)) &&
    allBelow (fun i => allBelow (fun j =>
      transverse (cell l b.stop b.cells i) (j + 1)) b.terms) b.cells

private theorem first : chain crossingBand 1600000 999000
    [⟨1100000, 13, 61⟩, ⟨1300000, 18, 54⟩, ⟨1600000, 19, 30⟩] = true := by decide +kernel

private theorem second : chain crossingBand 7500000 1600000
    [⟨2000000, 26, 20⟩, ⟨2500000, 35, 13⟩, ⟨3000000, 38, 10⟩, ⟨3500000, 36, 8⟩,
     ⟨4500000, 57, 7⟩, ⟨5500000, 21, 6⟩, ⟨7500000, 19, 5⟩] = true := by decide +kernel

private theorem crossing_chain {l r k : ℕ} {bs : List Band} {β : ℝ}
    (hc : chain crossingBand r l bs = true) (hk : 1 ≤ k) (hu : k ≤ 61)
    (hb : 0.99 ≤ β) (hl : read l ≤ β) (hr : β ≤ read r)
    (hz : prefixSum (bend 1) k β = 0) : 0 < prefixSum (drift 1) k β := by
  apply chain_sound hc hl hr
  intro j b h h1 h2
  simp only [crossingBand, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  have hc' := h.1.1.1
  have hm := h.1.1.2
  have hk' : k ≤ 1250 := by omega
  by_cases hkb : k ≤ b.terms
  · obtain ⟨i, hi, hi'⟩ := exists_cell hc' h1 h2
    have hc'' : transverse (cell j b.stop b.cells i) k = true := by
      cases k with
      | zero => omega
      | succ k => exact allBelow_iff.mp (allBelow_iff.mp h.2 i hi) k hkb
    have hf := aggregate_wall encloses_boson hi' hb hk'
    rw [hz] at hf
    simp only [transverse, Bool.or_eq_true] at hc''
    rcases hc'' with (h | h) | h
    · simpa using test_sound h hf
    · simpa using test_sound h hf.opposite
    · simpa only [read_zero, sub_zero] using
        test_sound h (aggregate_wall encloses_bosonDrift hi' hb hk')
  · rcases h.1.2 with he | he
    · omega
    have hf := grid_sound hc' he.2 h1 h2 (fun _ h' =>
      aggregate_wall encloses_boson h' hb (by omega : b.terms ≤ 1250))
    rw [read_zero, sub_zero] at hf
    have ht : prefixSum (bend 1) b.terms β ≤ prefixSum (bend 1) k β := by
      apply prefixSum_mono (by omega)
      intro i hi
      apply (boson_bend_pos _).le
      exact_mod_cast tailTest_sound he.1 h1 hi
    exact (hf.not_ge (ht.trans_eq hz)).elim

theorem drift_at_zero {k : ℕ} {β : ℝ} (hk : 1 ≤ k) (hu : k ≤ 61)
    (hb : 0.999 ≤ β) (hz : prefixSum (bend 1) k β = 0) : 0 < prefixSum (drift 1) k β := by
  rcases le_total β (read 1600000) with h | h
  · exact crossing_chain first hk hu (by linarith) (by norm_num [read] at hb ⊢; exact hb) h hz
  rcases le_total β (read 7500000) with he | he
  · exact crossing_chain second hk hu (by linarith) h he hz
  have hc : 15 / 2 ≤ β := by norm_num [read] at he; linarith
  exact ((prefixSum_pos hk (fun i => boson_bend_pos (cold_energy hc i))).ne' hz).elim

theorem margin_signs :
    prefixSum (bend 1) 60 1.003644 < 0 ∧ 0 < prefixSum (bend 1) 60 1.003645 ∧
    prefixSum (bend 1) 61 0.999224 < 0 ∧ 0 < prefixSum (bend 1) 61 0.999225 := by
  have h {n k : ℕ} (hk : k ≤ 1250) (hn : 0.99 ≤ read n) :=
    aggregate_wall encloses_boson
      (show (Box.mk (tick n) (tick n)).Holds (read n) from ⟨(val_tick _).le, (val_tick _).ge⟩) hn hk
  have h₁ := test_sound (a := 0) (b := 0) (by decide +kernel)
    (h (n := 1003644) (k := 60) (by decide) (by norm_num [read])).opposite
  have h₂ := test_sound (a := 0) (b := 0) (by decide +kernel)
    (h (n := 1003645) (k := 60) (by decide) (by norm_num [read]))
  have h₃ := test_sound (a := 0) (b := 0) (by decide +kernel)
    (h (n := 999224) (k := 61) (by decide) (by norm_num [read])).opposite
  have h₄ := test_sound (a := 0) (b := 0) (by decide +kernel)
    (h (n := 999225) (k := 61) (by decide) (by norm_num [read]))
  norm_num [read] at *
  exact ⟨h₁, h₂, h₃, h₄⟩

end PrimonConvexity.Bounds
