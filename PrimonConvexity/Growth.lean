import PrimonConvexity.SingleMode

/-!
# Subexponential factors

On the ray containing all physical mode energies, the rational expressions
left after one Boltzmann factor is removed have subexponential growth.
Closure under multiplication lets us handle the higher derivatives without
choosing a large, common polynomial coefficient.
-/

noncomputable section

open Real

namespace PrimonConvexity

def Slow (g : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 / 3 ≤ x → |g x| ≤ C * exp (ε * x)

namespace Slow

variable {f g : ℝ → ℝ}

theorem bounded {c : ℝ} (hc : 0 ≤ c) (h : ∀ x : ℝ, 2 / 3 ≤ x → |f x| ≤ c) : Slow f := by
  intro ε hε
  refine ⟨c, hc, fun x hx => (h x hx).trans ?_⟩
  exact le_mul_of_one_le_right hc (one_le_exp_iff.mpr (mul_nonneg hε.le (by linarith)))

theorem const (c : ℝ) : Slow (fun _ => c) :=
  bounded (abs_nonneg c) (fun _ _ => le_rfl)

theorem coordinate : Slow (fun x => x) := by
  intro ε hε
  refine ⟨ε⁻¹, by positivity, fun x hx => ?_⟩
  rw [abs_of_pos (by linarith : 0 < x), le_inv_mul_iff₀ hε]
  linarith [add_one_le_exp (ε * x)]

theorem weight : Slow q :=
  bounded zero_le_one fun x hx => by
    rw [abs_of_pos (q_pos _)]
    exact (q_lt_one (by linarith : 0 < x)).le

theorem invDen {a : ℝ} (ha : a ≤ 1) : Slow (fun x => (den a x)⁻¹) := by
  refine bounded (by norm_num : (0 : ℝ) ≤ 3) ?_
  intro x hx
  have he : q x ≤ 3 / 5 := by
    rw [q, exp_neg, ← one_div, div_le_iff₀ (exp_pos x)]
    linarith [add_one_le_exp x]
  have hd := den_pos ha (by linarith : 0 < x)
  rw [abs_of_pos (inv_pos.mpr hd), inv_le_iff_one_le_mul₀ hd]
  unfold den
  linarith [mul_le_of_le_one_left (q_pos x).le ha]

theorem neg (hf : Slow f) : Slow (fun x => -f x) := by
  simpa only [Slow, abs_neg] using hf

theorem add (hf : Slow f) (hg : Slow g) : Slow (fun x => f x + g x) := by
  intro ε hε
  obtain ⟨C, hC, h⟩ := hf ε hε
  obtain ⟨D, hD, k⟩ := hg ε hε
  refine ⟨C + D, by positivity, fun x hx => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h x hx) (k x hx))

theorem sub (hf : Slow f) (hg : Slow g) : Slow (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : Slow f) (hg : Slow g) : Slow (fun x => f x * g x) := by
  intro ε hε
  obtain ⟨C, hC, h⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨D, hD, k⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨C * D, by positivity, fun x hx => ?_⟩
  rw [abs_mul]
  refine (mul_le_mul (h x hx) (k x hx) (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm, ← exp_add, show ε / 2 * x + ε / 2 * x = ε * x by ring]

theorem pow (hf : Slow f) (n : ℕ) : Slow (fun x => f x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

end Slow

/-- An exponential factor times a subexponential function. -/
def Decays (f : ℝ → ℝ) : Prop := ∃ g, Slow g ∧ ∀ x, f x = q x * g x

namespace Decays

variable {f g : ℝ → ℝ}

theorem mul (hf : Decays f) (hg : Slow g) : Decays (fun x => f x * g x) := by
  obtain ⟨u, h, he⟩ := hf
  exact ⟨_, h.mul hg, fun x => by simp only [he, mul_assoc]⟩

theorem neg (hf : Decays f) : Decays (fun x => -f x) := by
  obtain ⟨u, h, he⟩ := hf
  exact ⟨_, h.neg, fun x => by simp only [he, mul_neg]⟩

theorem add (hf : Decays f) (hg : Decays g) : Decays (fun x => f x + g x) := by
  obtain ⟨u, h, he⟩ := hf
  obtain ⟨v, k, ke⟩ := hg
  exact ⟨_, h.add k, fun x => by simp only [he, ke, mul_add]⟩

end Decays

open Slow

variable {a : ℝ}

theorem occupation_decays (ha : a ≤ 1) : Decays (occupation a) :=
  ⟨_, (invDen ha).neg, fun x => by simp [occupation, div_eq_mul_inv]⟩

theorem variance_decays (ha : a ≤ 1) : Decays (variance a) :=
  ⟨_, (invDen ha).pow 2, fun x => by simp [variance, div_eq_mul_inv]⟩

private theorem prefactor_decays (ha : a ≤ 1) (n : ℕ) :
    Decays (fun x => x ^ 2 * q x / den a x ^ n) := by
  refine ⟨_, (coordinate.pow 2).mul ((invDen ha).pow n), fun x => ?_⟩
  simp only [inv_pow, div_eq_mul_inv]
  ring

theorem mode_decays (ha : a ≤ 1) : Decays (mode a) := prefactor_decays ha 2

theorem slope_decays (ha : a ≤ 1) : Decays (slope a) :=
  (prefactor_decays ha 3).mul <| (coordinate.sub (const 2)).add
    (((const a).mul weight).mul (coordinate.add (const 2)))

theorem bend_decays (ha : a ≤ 1) : Decays (bend a) := by
  have w := (const a).mul weight
  have u := coordinate.pow 2
  have v := (const 6).mul coordinate
  exact (prefactor_decays ha 4).mul <|
    (((u.sub v).add (const 6)).add (w.mul (((const 4).mul u).sub (const 12)))).add
      ((w.pow 2).mul ((u.add v).add (const 6)))

theorem drift_decays (ha : a ≤ 1) : Decays (drift a) := by
  have w := (const a).mul weight
  have u := coordinate.pow 3
  have v := (const 10).mul (coordinate.pow 2)
  have r := (const 24).mul coordinate
  have z := (const (-11)).mul u
  have t := (const 30).mul (coordinate.pow 2)
  have a₀ := ((u.neg.add v).sub r).add (const 12)
  have a₁ := ((z.add t).add r).sub (const 36)
  have a₂ := ((z.sub t).add r).add (const 36)
  have a₃ := ((u.neg.sub v).sub r).sub (const 12)
  exact (prefactor_decays ha 5).mul <|
    ((a₀.add (w.mul a₁)).add ((w.pow 2).mul a₂)).add ((w.pow 3).mul a₃)

end PrimonConvexity
