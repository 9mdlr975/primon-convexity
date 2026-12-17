import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import PrimonConvexity.Series

/-!
# The infinite partition functions

The boson gas is defined using Mathlib's Riemann zeta function. The
fermionic product is defined separately, so its identification with the
order-two quotient is a theorem. We use the Euler product only in its
ordinary half-plane of absolute convergence.
-/

noncomputable section

open Real Filter
open scoped Topology

namespace PrimonConvexity

/-- Riemann zeta on the real axis. -/
def ZB (β : ℝ) : ℝ := (riemannZeta (β : ℂ)).re

/-- The Pauli product over the primes. -/
def ZF (β : ℝ) : ℝ := ∏' i, (1 + (prime i : ℝ) ^ (-β))

/-- Partition function for multiplicity strictly below `m` at every prime. -/
def Zm (m : ℕ) (β : ℝ) : ℝ := ZB β / ZB (m * β)

def CB : ℝ → ℝ := heat ZB
def CF : ℝ → ℝ := heat ZF
def Cm (m : ℕ) : ℝ → ℝ := heat (Zm m)

private def primeEquiv : ℕ ≃ Nat.Primes :=
  Equiv.ofBijective (fun i => ⟨prime i, Nat.prime_nth_prime i⟩)
    ⟨fun _ _ e => prime_strictMono.injective (congrArg Subtype.val e),
     fun p => ⟨Nat.count Nat.Prime p.val, Subtype.ext (Nat.nth_count p.property)⟩⟩

variable {β : ℝ}

private theorem hasProd_boson (hβ : 1 < β) :
    HasProd (fun i => (1 - (prime i : ℝ) ^ (-β))⁻¹) (exp (series (logMode 1) β)) := by
  apply Real.hasProd_of_hasSum_log
  · intro i
    rw [← q_energy]
    exact inv_pos.mpr (sub_pos.mpr (q_lt_one (mul_pos (zero_lt_one.trans hβ) (energy_pos i))))
  · simpa only [← q_energy, log_inv, series, logMode, den, neg_mul, one_mul] using
      (summable_logMode 1 hβ).hasSum

/-- The imaginary part vanishes as well. -/
theorem riemannZeta_eq_exp_series (hβ : 1 < β) :
    riemannZeta (β : ℂ) = (exp (series (logMode 1) β) : ℂ) := by
  have h := primeEquiv.hasProd_iff.mpr
    (riemannZeta_eulerProduct_hasProd (s := (β : ℂ)) (by simpa))
  have k := (hasProd_boson hβ).map Complex.ofRealHom Complex.continuous_ofReal
  have e : (fun p : Nat.Primes => (1 - (p : ℂ) ^ (-(β : ℂ)))⁻¹) ∘ primeEquiv =
      Complex.ofRealHom ∘ (fun i => (1 - (prime i : ℝ) ^ (-β))⁻¹) := by
    funext i
    change (1 - (prime i : ℂ) ^ (-(β : ℂ)))⁻¹ = (((1 - (prime i : ℝ) ^ (-β))⁻¹ : ℝ) : ℂ)
    rw [Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_cpow (prime_pos i).le, Complex.ofReal_natCast, Complex.ofReal_neg]
  rw [e] at h
  exact h.unique k

theorem ZB_eq_exp_series (hβ : 1 < β) : ZB β = exp (series (logMode 1) β) := by
  rw [ZB, riemannZeta_eq_exp_series hβ, Complex.ofReal_re]

theorem ofReal_ZB (hβ : 1 < β) : (ZB β : ℂ) = riemannZeta (β : ℂ) := by
  rw [ZB_eq_exp_series hβ, riemannZeta_eq_exp_series hβ]

theorem ZB_pos (hβ : 1 < β) : 0 < ZB β := ZB_eq_exp_series hβ ▸ exp_pos _

theorem log_ZB (hβ : 1 < β) : log (ZB β) = series (logMode 1) β := by
  rw [ZB_eq_exp_series hβ, log_exp]

theorem ZB_hasProd (hβ : 1 < β) :
    HasProd (fun i => (1 - (prime i : ℝ) ^ (-β))⁻¹) (ZB β) := by
  rw [ZB_eq_exp_series hβ]
  exact hasProd_boson hβ

private theorem hasProd_fermion (hβ : 1 < β) :
    HasProd (fun i => 1 + (prime i : ℝ) ^ (-β)) (exp (series (logMode (-1)) β)) := by
  apply Real.hasProd_of_hasSum_log
  · intro i
    rw [← q_energy]
    exact add_pos zero_lt_one (q_pos _)
  · simpa [← q_energy, series, logMode, den] using (summable_logMode (-1) hβ).hasSum

theorem ZF_eq_exp_series (hβ : 1 < β) : ZF β = exp (series (logMode (-1)) β) :=
  (hasProd_fermion hβ).tprod_eq

theorem ZF_pos (hβ : 1 < β) : 0 < ZF β := ZF_eq_exp_series hβ ▸ exp_pos _

theorem log_ZF (hβ : 1 < β) : log (ZF β) = series (logMode (-1)) β := by
  rw [ZF_eq_exp_series hβ, log_exp]

theorem ZF_hasProd (hβ : 1 < β) :
    HasProd (fun i => 1 + (prime i : ℝ) ^ (-β)) (ZF β) := by
  rw [ZF_eq_exp_series hβ]
  exact hasProd_fermion hβ

theorem tendsto_ZBFin (hβ : 1 < β) :
    Tendsto (fun k => ZBFin k β) atTop (𝓝 (ZB β)) := (ZB_hasProd hβ).tendsto_prod_nat

theorem tendsto_ZFFin (hβ : 1 < β) :
    Tendsto (fun k => ZFFin k β) atTop (𝓝 (ZF β)) := (ZF_hasProd hβ).tendsto_prod_nat

theorem logMode_two {x : ℝ} (hx : 0 < x) :
    logMode (-1) x = logMode 1 x - logMode 1 (2 * x) := by
  have e : q (2 * x) = q x ^ 2 := by rw [q, q, two_mul, neg_add, exp_add, sq]
  have h1 := (sub_pos.mpr (q_lt_one hx)).ne'
  have h2 := (add_pos zero_lt_one (q_pos x)).ne'
  simp only [logMode, den, e, one_mul, neg_mul, neg_neg, sub_neg_eq_add]
  rw [show 1 - q x ^ 2 = (1 - q x) * (1 + q x) by ring, log_mul h1 h2]
  ring

theorem ZF_eq_Zm_two (hβ : 1 < β) : ZF β = Zm 2 β := by
  have h2 : 1 < 2 * β := by linarith
  have e : series (logMode (-1)) β =
      series (logMode 1) β - series (logMode 1) (2 * β) := by
    unfold series
    rw [← (summable_logMode 1 hβ).tsum_sub (summable_logMode 1 h2)]
    refine tsum_congr fun i => ?_
    rw [logMode_two (mul_pos (zero_lt_one.trans hβ) (energy_pos i)), mul_assoc]
  rw [Zm, Nat.cast_ofNat, ZF_eq_exp_series hβ, e, exp_sub, ZB_eq_exp_series hβ, ZB_eq_exp_series h2]

end PrimonConvexity
