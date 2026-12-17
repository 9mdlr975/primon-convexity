# The sharp convexity threshold for parastatistical primon gases

For real $s>1$, let $C_s(T)=C_B(T)-C_B(T/s)$ on $0<T<1$. This Lean package proves that **$C_s$ is convex exactly when $s\ge s^*$**, where

$$
2.39291 < s^* < 2.39293.
$$

Below the threshold some temperature has negative curvature. At the threshold the curvature is nonnegative everywhere. Above it the curvature is strictly positive everywhere. In particular, the only integer order $m\ge 2$ with a concave interval is $m=2$.

[Headlines.lean](PrimonConvexity/Headlines.lean) collects the main results. The [proof summary](PROOF_SUMMARY.md) gives the rational bounds and verification certificate.

| Heat capacity | Domain | Result |
|---|---|---|
| Fermions on the first $k$ primes | $0<T\le 1$ | Strictly increasing exactly when $k\ge 10$. Each smaller nonempty product has one stationary point, a strict global maximum. |
| Bosons on the first $k$ primes | $0<T\le 1$ | Strictly increasing for $k\ge 1$ and strictly convex exactly for $k\ge 61$. Every smaller nonempty prefix has one inflection from convex to concave. |
| Finite order $m$ on the first $k$ primes | $0<T\le 1$ | Strict convexity begins at rank 66 for $m=3$ and rank 63 for $m=4,5$. |
| Infinite Pauli gas | $0<T<1$ | Strictly increasing with exactly two inflection points and one open interval of negative curvature. |
| Infinite order-$m$ gas | $0<T<1$ | Strictly increasing for every integer $m\ge 2$ and strictly convex for $m\ge 3$. |
| Infinite boson gas | $0<T<1$ | Strictly increasing with strictly positive second derivative. |

## An inequality for the Riemann zeta function

For the real function $L(\beta)=\log\zeta(\beta)$, the theorem `log_zeta_differential_inequality` gives

$$
6\beta^2 L''(\beta)+6\beta^3 L'''(\beta)+\beta^4 L''''(\beta)>0
\qquad (\beta>1).
$$

[LogZeta.lean](PrimonConvexity/LogZeta.lean) differentiates $L''(\beta)=C_B(1/\beta)/\beta^2$ twice. The left side equals $C_B''(1/\beta)/\beta^2$, so this inequality and strict positivity of physical bosonic curvature are equivalent.

## Build and inspect

The toolchain file pins Lean 4.34.1. The Lake manifest pins Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`. With the Lean toolchain manager installed, run the following commands in the package root.

```sh
lake exe cache get
lake build
lake env lean VerifyAxioms.lean
lake env leanchecker -v PrimonConvexity
```

The cache step is optional when the pinned Mathlib build is already available. The audit checks the exact dependency set for the named results and checks every imported project theorem for additional dependencies. The last command replays the library modules with Lean's kernel.

```lean
import PrimonConvexity
open PrimonConvexity Set

#check sharp_continuous_threshold
#check log_zeta_differential_inequality
#check log_zeta_iff
#check capacity_monotonicity
#check finite_mfree_thresholds
#check sharp_fermionic_threshold
#check sharp_bosonic_threshold
#check exact_convexity_dichotomy

example (T : ℝ) (hT : T ∈ Ioc (0 : ℝ) 1) :
    0 < deriv (heat (ZFFin 10)) T :=
  (fermionic_cutoff 10).mpr le_rfl T hT

example (m : ℕ) (hm : 3 ≤ m) :
    StrictConvexOn ℝ (Ioo 0 1) (Cm m) :=
  ((integer_scale_corollary (by omega : 2 ≤ m)).2.2 hm).1

example : ConvexOn ℝ (Ioo 0 1) (Cs sStar) :=
  (scale_convex_iff (by linarith [sStar_bracket.1] : 1 < sStar)).mpr le_rfl

example : StrictConvexOn ℝ (Ioc 0 1) (CmFin 3 66) :=
  (finite_mfree_thresholds.2.2.1.strict 66).mpr le_rfl
```

## From the partition functions to the sign tests

The prime index starts at zero, so `prime 0 = 2` and the first $k$ modes use `Finset.range k`. The definition of `heat Z T` differentiates $\log Z$ twice in $\beta$ and multiplies the result at $\beta=1/T$ by $\beta^2$. The finite derivatives at one are ordinary two-sided derivatives. The infinite products are used only for $\beta>1$.

For a prime $p$ put $x=\beta\log p$, $q=e^{-x}$ and let $a=1$ for bosons or $a=-1$ for fermions. The mode contributes $x^2q/(1-aq)^2$ to the capacity. Its contributions to $TC'$ and $T^2C''$ are `slope a x` and `bend a x`. The latter is

$$
\frac{x^2q}{(1-aq)^4}
\left[x^2-6x+6+aq(4x^2-12)+(aq)^2(x^2+6x+6)\right].
$$

[Finite.lean](PrimonConvexity/Finite.lean) derives these sums directly from the finite products. [Euler.lean](PrimonConvexity/Euler.lean) identifies the bosonic product with Mathlib's Riemann zeta function and the independently defined fermionic product with the order-two quotient. [Series.lean](PrimonConvexity/Series.lean) justifies termwise differentiation by dominating the summands on each ray $\beta\ge s>1$ by a multiple of $p^{-(s+1)/2}$. The strict limit signs follow from a fixed positive partial sum and a nonnegative tail.

For order $m$, each prime permits the occupations $0,\ldots,m-1$. The resulting quotient $\zeta(\beta)/\zeta(m\beta)$ gives $C_m(T)=C_B(T)-C_B(T/m)$. Write $b(x)$ for `bend 1 x`. For every real scale $s\ge 3$ and $x\ge 2/3$, [Envelope.lean](PrimonConvexity/Envelope.lean) proves

$$
 b(sx)\le E(\max(6,3x)),\qquad E(y)=\tfrac{11}{10} y^2(y-3)^2e^{-y}.
$$

The difference $b(x)-E(\max(6,3x))$ is positive for $x\ge 5$. Its sum on the first 110 primes is positive throughout the remaining inverse-temperature range. This single comparison proves all higher orders simultaneously.

For the Pauli gas, the normalized curvature $T^2 C_F''(T)$ has a strict sign on three regions in $\beta$ and a strictly signed derivative on the two intervals separating them. [PauliZeros.lean](PrimonConvexity/PauliZeros.lean) uses the intermediate value theorem on each transition interval. [PauliWindow.lean](PrimonConvexity/PauliWindow.lean) translates the result to physical temperature.

## Locating the real threshold

Write $B(\beta)=\sum_p \operatorname{bend}(1,\beta\log p)$. The sign of $C_s''(T)$ is the sign of $B(\beta)-B(s\beta)$, where $\beta=1/T$. [ContinuousScale.lean](PrimonConvexity/ContinuousScale.lean) uses three comparisons.

1. **Exclusion.** [ScaleLower.lean](PrimonConvexity/Bounds/ScaleLower.lean) proves $B(4.255603)<0.701060$ and $B(u)>0.701060$ throughout $[5.9,10.18328]$. For $1<s\le 2.39291$, some power of $s$ sends $4.255603$ into that interval. At least one step increases $B$, which gives a negative curvature witness.
2. **Upper bound.** [ScaleWarm.lean](PrimonConvexity/Bounds/ScaleWarm.lean) treats $1<\beta\le 3.4$ uniformly for $s\ge 2.39$. On $[3.4,8.1]$, [ScaleUpper.lean](PrimonConvexity/Bounds/ScaleUpper.lean) verifies the single scale $2.392929$. Near the minimum, [Secant.lean](PrimonConvexity/Bounds/Secant.lean) bounds each finite difference at the left endpoint and uses its derivative over the whole cell. Omitted modes contribute positively.
3. **Closure and strictness.** $B$ decreases strictly on $[8.1,\infty)$. Whenever $\beta\ge 3.4$ and $s\ge 2.39$, the argument $s\beta$ lies on this decreasing ray. Thus increasing any admissible scale makes the comparison strict everywhere. Continuity in $s$ puts the infimum in the admissible set.

## Finite prefixes and other spectra

[FiniteOrders.lean](PrimonConvexity/FiniteOrders.lean) identifies the finite quotient with the product of the occupation sums and differentiates it. The negative witnesses for smaller nonempty prefixes use $T=1$ or $T=1/2$. Some small prefixes have positive curvature at one.

[BosonicInflection.lean](PrimonConvexity/BosonicInflection.lean) proves that each zero of the normalized finite bosonic curvature crosses upward in inverse temperature. This gives uniqueness and the reversed sign pattern in physical temperature. The rank-61 inflection exceeds one by between $0.0775\%$ and $0.0777\%$, which rounds to $0.078\%$.

[GeneralSpectrum.lean](PrimonConvexity/GeneralSpectrum.lean) removes the prime assumption. Given a positive prefix curvature up to temperature $R$, adding modes of energy $E_i>R x_B^*$ preserves strict convexity. The finite theorem derives the derivatives from the mode sum. The infinite version takes summability, continuity and the termwise curvature formula as hypotheses.

For example, the certified upper bound on $x_B^*$ gives the following criterion up to $R=1$.

```lean
import PrimonConvexity
open PrimonConvexity Set

example {ι : Type*} (E : ι → ℝ) (S : Finset ι) (hS : S.Nonempty)
    (h : ∀ i ∈ S, 4.4911623356 ≤ E i) :
    StrictConvexOn ℝ (Ioc 0 1) (spectrumCapacity E S) := by
  obtain ⟨c, hc, _, hmode⟩ := boson_mode_threshold
  exact spectrum_gap_strictConvex hmode zero_lt_one hS (fun i hi => by linarith [hc.2, h i hi])
```

## How the numerical certificates work

All endpoints in [Bounds](PrimonConvexity/Bounds) are rational. The library proves outward rounding at scale $10^{18}$ and bounds the exponential by range reduction and the degree-nine Taylor polynomial with a proved remainder. The prime table supplies candidates. Lean checks primality, intervening gaps and both logarithm inequalities. Each band shares its boundary with the next cell, so the certificates apply to every real temperature in the stated interval.

The checks reduce natural-number expressions with `decide +kernel`. The [inverse-cube](PrimonConvexity/CubicTail.lean) and [bosonic](PrimonConvexity/BosonTail.lean) remainder estimates control sums beyond the computed primes. No external numerical program is needed to verify a theorem.
