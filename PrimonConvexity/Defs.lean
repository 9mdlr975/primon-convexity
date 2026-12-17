import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Primon gases

The prime index is zero-based. Temperatures are real, and the physical range
is specified in each statement. We differentiate the partition function's
logarithm in inverse temperature before substituting the physical temperature.
-/

noncomputable section

open Real Finset

namespace PrimonConvexity

/-- `prime 0 = 2`. -/
def prime (i : ℕ) : ℕ := Nat.nth Nat.Prime i

/-- Energy of a single quantum in mode `i`. -/
def energy (i : ℕ) : ℝ := log (prime i)

theorem prime_strictMono : StrictMono prime :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

theorem prime_ge_two (i : ℕ) : 2 ≤ prime i := (Nat.prime_nth_prime i).two_le

theorem prime_pos (i : ℕ) : 0 < (prime i : ℝ) := by
  exact_mod_cast (Nat.prime_nth_prime i).pos

theorem energy_mono : Monotone energy := by
  intro i j hij
  exact log_le_log (prime_pos _) (by exact_mod_cast prime_strictMono.monotone hij)

theorem energy_lower (i : ℕ) : 69 / 100 < energy i := by
  have h : log 2 ≤ energy i :=
    log_le_log (by norm_num) (by exact_mod_cast prime_ge_two i)
  linarith [log_two_gt_d9]

theorem energy_pos (i : ℕ) : 0 < energy i := by linarith [energy_lower i]

/-- Boltzmann weight at dimensionless energy `x`. -/
def q (x : ℝ) : ℝ := exp (-x)

theorem q_pos (x : ℝ) : 0 < q x := exp_pos _

theorem q_lt_one {x : ℝ} (hx : 0 < x) : q x < 1 :=
  exp_lt_one_iff.mpr (neg_neg_of_pos hx)

theorem q_antitone : Antitone q := fun _ _ h => exp_le_exp.mpr (neg_le_neg h)

theorem q_energy (i : ℕ) (β : ℝ) : q (β * energy i) = (prime i : ℝ) ^ (-β) := by
  rw [Real.rpow_def_of_pos (prime_pos _)]
  unfold q energy
  congr 1
  ring

/-- Bosonic partition function on the first `k` primes. -/
def ZBFin (k : ℕ) (β : ℝ) : ℝ :=
  ∏ i ∈ range k, (1 - (prime i : ℝ) ^ (-β))⁻¹

/-- Fermionic partition function on the first `k` primes. -/
def ZFFin (k : ℕ) (β : ℝ) : ℝ :=
  ∏ i ∈ range k, (1 + (prime i : ℝ) ^ (-β))

/-- Physical heat capacity as a function of temperature. -/
def heat (Z : ℝ → ℝ) (T : ℝ) : ℝ :=
  (T⁻¹) ^ 2 * deriv (deriv (fun β => log (Z β))) T⁻¹

def CBFin (k : ℕ) := heat (ZBFin k)
def CFFin (k : ℕ) := heat (ZFFin k)

/-- `a = 1` for bosons and `a = -1` for fermions. -/
def den (a x : ℝ) : ℝ := 1 - a * q x

theorem den_pos {a x : ℝ} (ha : a ≤ 1) (hx : 0 < x) : 0 < den a x :=
  sub_pos.mpr ((mul_le_of_le_one_left (q_pos x).le ha).trans_lt (q_lt_one hx))

/-- Single-mode capacity. -/
def mode (a x : ℝ) : ℝ := x ^ 2 * q x / den a x ^ 2

/-- Temperature derivative multiplied by `T`. -/
def slope (a x : ℝ) : ℝ :=
  x ^ 2 * q x / den a x ^ 3 * (x - 2 + a * q x * (x + 2))

/-- Second temperature derivative multiplied by `T²`. -/
def bend (a x : ℝ) : ℝ :=
  x ^ 2 * q x / den a x ^ 4 *
    (x ^ 2 - 6 * x + 6 + a * q x * (4 * x ^ 2 - 12) +
      (a * q x) ^ 2 * (x ^ 2 + 6 * x + 6))

/-- A prime prefix evaluated at inverse temperature `β`. -/
def prefixSum (f : ℝ → ℝ) (k : ℕ) (β : ℝ) : ℝ :=
  ∑ i ∈ range k, f (β * energy i)

end PrimonConvexity
