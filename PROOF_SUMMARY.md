# PrimonConvexity proof summary

**The sharp real threshold satisfies $2.39291<s^*<2.39293$.** For $s>1$ the function $C_s(T)=C_B(T)-C_B(T/s)$ is convex on $(0,1)$ exactly when $s\ge s^*$. The endpoint is included. Every larger scale gives strictly positive curvature, and every smaller scale in the physical range has a negative-curvature witness.

Lean 4.34.1 uses Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. The 48 library modules contain 5,715 lines. With the 71-line standalone audit, the package contains 5,786 Lean lines.

## Headline theorems

All names are in the `PrimonConvexity` namespace. Ranks start at one. Finite products include the wall $T=1$ and infinite gases use $0<T<1$.

| Result | Conclusion |
|---|---|
| [`sharp_continuous_threshold`](PrimonConvexity/Headlines.lean#L26) | A unique real threshold, with the strict rational bounds and all three regimes above. |
| [`log_zeta_iff`](PrimonConvexity/Headlines.lean#L45) and [`log_zeta_differential_inequality`](PrimonConvexity/Headlines.lean#L61) | For $L=\log\zeta$ on $\beta>1$, $6\beta^2 L''+6\beta^3 L'''+\beta^4 L''''>0$. The global equivalence follows from the [pointwise identity](PrimonConvexity/LogZeta.lean#L57) with $C_B''(1/\beta)/\beta^2$. |
| [`capacity_monotonicity`](PrimonConvexity/Headlines.lean#L70) | Strict increase for every nonempty finite bosonic prefix, the infinite boson gas and every infinite gas of integral order $m\ge 2$. |
| [`sharp_fermionic_threshold`](PrimonConvexity/Headlines.lean#L77) | Positive slope and strict increase each begin at rank 10, crossing from prime 23 to 29. Ranks 1 through 9 have exactly one stationary point, a strict maximum bracketed to $10^{-6}$ in inverse temperature. The infinite gas has positive slope. |
| [`sharp_bosonic_threshold`](PrimonConvexity/Headlines.lean#L103) | Positive curvature and strict convexity each begin at rank 61, crossing from prime 281 to 283. Ranks 1 through 60 have a unique inflection, with positive curvature below and negative curvature above. The infinite gas has positive curvature. |
| [`finite_mfree_thresholds`](PrimonConvexity/Headlines.lean#L120) | $k_c(3)=66$ with $p_{66}=317$, and $k_c(4)=k_c(5)=63$ with $p_{63}=307$. Both curvature and strict convexity cutoffs hold for the [finite occupation products](PrimonConvexity/FiniteOrders.lean#L19). Each smaller nonempty prefix fails convexity at $T=1$ or $T=1/2$ by a negative second derivative. |
| [`exact_convexity_dichotomy`](PrimonConvexity/Headlines.lean#L131) | The [integer corollary](PrimonConvexity/ContinuousScale.lean#L157) of $2<s^*<3$ gives strict convexity for $m\ge 3$. The $m=2$ gas agrees with the Pauli gas and has exactly one concave interval. |

## How the scale is certified

For $B(\beta)=\beta^{-2}C_B''(1/\beta)$, the curvature is $C_s''(T)=\beta^2(B(\beta)-B(s\beta))$ with $\beta=1/T$.

* [Lower exclusion](PrimonConvexity/Bounds/ScaleLower.lean) gives $B(4.255603)<0.701060<B(u)$ for $5.9\le u\le10.18328$. The first bound uses 1,250 primes with an inverse-cube remainder bound of $800/(2\cdot10177^2)$. For every $1<s\le2.39291$ some positive power of $s$ carries $4.255603$ into the higher interval, forcing an increasing step.
* [Warm comparison](PrimonConvexity/Bounds/ScaleWarm.lean) covers $1<\beta\le3.4$ for all $s\ge2.39$. [Secant bounds](PrimonConvexity/Bounds/Secant.lean) certify the [scale 2.392929](PrimonConvexity/Bounds/ScaleUpper.lean) for $3.4\le\beta\le8.1$, using up to 260 primes per cell. The remaining modes contribute positively.
* [Strict decrease](PrimonConvexity/Bounds/ScaleLower.lean) of $B$ begins by $\beta=8.1$. Since $2.39\cdot3.4>8.1$, increasing an admissible scale gives strict positivity everywhere. [Continuity at the infimum](PrimonConvexity/ContinuousScale.lean) gives convexity at equality.

The discrete-spectrum extension in [GeneralSpectrum.lean](PrimonConvexity/GeneralSpectrum.lean#L49) proves that a prefix with positive curvature on $(0,R]$ remains strictly convex after adding any finite set of energies above $R x_B^*$. It includes the all-gap case and an infinite analogue under explicit convergence and differentiation hypotheses.

## Certified constants

All decimal endpoints are exact rationals. Parentheses denote strict bounds.

| Quantity | Enclosure | Source |
|---|---|---|
| $s^*$ | $(2.39291,2.39293)$ | [ContinuousScale](PrimonConvexity/ContinuousScale.lean#L93) |
| $T_{\mathrm{infl},60}$, $T_{\mathrm{infl},61}$ | $(0.996368,0.996370)$, $(1.000775,1.000777)$ | [BosonicInflection](PrimonConvexity/BosonicInflection.lean#L108) |
| $C'_{F,9}(1)$, $C'_{F,10}(1)$ | $(-0.159494,-0.159493)$, $(0.258040,0.258041)$ | [FermionicCutoff](PrimonConvexity/FermionicCutoff.lean#L55) |
| $C''_{B,60}(1)$, $C''_{B,61}(1)$ | $(-0.413821,-0.413820)$, $(0.089608,0.089609)$ | [BosonicCutoff](PrimonConvexity/BosonicCutoff.lean#L54) |
| $x_F^*$, $e^{x_F^*}$ | $(2.3993572805,2.3993572806)$, $(11,13)$ | [ModeZeros](PrimonConvexity/ModeZeros.lean#L169) |
| $x_B^*$, $e^{x_B^*}$ | $(4.4911623355,4.4911623356)$, $(89,97)$ | [ModeZeros](PrimonConvexity/ModeZeros.lean#L181) |
| Pauli inflection temperatures $T_1,T_2$ | $(0.189770,0.189772)$, $(0.257555,0.257557)$ | [PauliWindow](PrimonConvexity/PauliWindow.lean#L108) |
| Maximum $C_B''$ on $(0,1/3]$ | $(72,73)$ | [Quantitative](PrimonConvexity/Quantitative.lean#L42) |
| Minimum $C_B''$ on $[0.15,1)$ | $(12.6,14)$ | [Quantitative](PrimonConvexity/Quantitative.lean#L64) |

The rank-61 excess above the wall lies strictly between **0.0775% and 0.0777%**. To three decimal places in percent this is **0.078%**. The [sign certificates](PrimonConvexity/Bounds/Inflections.lean) and [crossing proof](PrimonConvexity/BosonicInflection.lean) cover temperatures through 1.001.

The subcritical fermionic slopes and bosonic curvatures are negative throughout $[1000/1001,1]$. The unique Pauli concave interval contains $[1/5,1/4]$. For $m\ge3$ and $0.15\le T<1$, [`higher_order_uniform_lower`](PrimonConvexity/Quantitative.lean#L88) gives $C_m''>202/45$.

## Verification certificate

| Check | Result |
|---|---|
| `lake build` | Exit 0. A clean project build compiled all 48 modules across 3,291 jobs, with 0 errors and 0 warnings. |
| `lake env lean VerifyAxioms.lean` | Exit 0. All 99 named results have exactly `[propext, Classical.choice, Quot.sound]`. The full scan found no further dependencies in 851 theorem declarations across 48 library modules. |
| `lake env leanchecker -v PrimonConvexity` | Exit 0. The 48 replayed module names matched the source inventory, each exactly once. |
| Public API | Both Lean blocks in the README compiled. A separate import checked the lower and upper bracket endpoints, convexity at equality, the integral corollary, finite cutoffs, inflection uniqueness and an arbitrary finite spectrum. |

The tracked sources contain no proof holes, extra assumptions, untrusted evaluation, option overrides or internal identifiers. Interval checks reduce inside the kernel under the default heartbeat budget.

The SHA-256 of the sorted checksum list for all 49 Lean files is `ac1db496c5a2d02afc985d73a994f7d02c5ba21f14cf3b4dc778c0432db13b92`. Reproduce it at the package root with

```sh
git ls-files '*.lean' | LC_ALL=C sort | xargs shasum -a 256 | shasum -a 256
```
