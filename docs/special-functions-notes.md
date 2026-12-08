# Special Functions Formalization Notes

These notes record observations and interface decisions for the special
functions of `ProjectAinos/SpecialFunctions/`. The correspondence with the
textbook is [courant-hilbert.md](courant-hilbert.md).

## SF01. The hyperbolic radial Laplacian is defined only at positive radius

**Observation.** Geodesic polar coordinates of the hyperbolic space `H³` are
singular at the pole. The radial Laplacian
`f'' + 2 coth r f' − ℓ(ℓ+1) f/sinh² r` was a function of every real `r`. At
`r = 0`, Lean's conventions `x/0 = 0` gave it the value `f''(0)`, which is not the
Laplacian of the smooth function at the pole: for `cosh` the formula gives
`3 cosh r` at every positive radius and its limit at the pole is `3`, while the
junk value is `1`.

**Interface decision.** `Hyperbolic.laplacian` takes a radius in `Ioi 0`. The
statements that used it with a hypothesis `0 < r` take `⟨r, hr⟩`.
`laplacian_congr` replaces the unfolding of the definition when a profile is
changed near the radius. `laplacian_cosh` and `tendsto_laplacian_cosh` record the
regression.

**Proof status.** Proved. The value at the pole is not defined; a theorem about
it would take the limit along `comap Subtype.val (𝓝 0)`.
[HyperbolicHarmonics](../ProjectAinos/SpecialFunctions/HyperbolicHarmonics.lean)

## SF02. Kummer's equation holds for the regularized function at the poles of `b`

**Observation.** The standard function `M(a, b, z) = Γ(b) · ₁F̃₁(a; b; z)` is the
regularized series times `Γ(b)`, and Mathlib's `Gamma` is `0` at the poles
`b = 0, −1, −2, …`. There `M` vanishes identically, so the theorem `equation`,
stated for all complex parameters, reduces to `0 = 0`. The regularized function
is a nonzero solution there: at `a = 1`, `b = 0` its derivative at `0` is `1`.

**Interface decision.** `Kummer.regularized_equation` states the equation for the
regularized function for all complex parameters, and `equation` is derived from
it. The derivative `hasDerivAt_regularized` is public. `M_one_zero` and
`regularized_one_zero` record that `M` vanishes and the regularized function
does not, at `a = 1`, `b = 0`.

**Proof status.** Proved. [Kummer](../ProjectAinos/SpecialFunctions/Kummer.lean)

## SF03. Cesàro averages of oscillations

**Observation.** The infinite-time average of a finite sum of oscillations `e^{iωt}` reduces to
one limit: `T⁻¹ ∫₀ᵀ e^{iωt} dt` tends to `1` for `ω = 0` and to `0` otherwise, because the
integral is bounded by `2/|ω|`. Mathlib has the integral of `e^{ct}` on an interval but no
averages over growing intervals.

**Interface decision.** `SpecialFunctions/TimeAverage.lean` imports only Mathlib and defines
`cesaroAverage f T = T⁻¹ ∫₀ᵀ f` for `f : ℝ → ℂ`, with its linearity and
`tendsto_cesaroAverage_exp`. Topic 9 applies it to each entry of a matrix-valued evolution.

**Proof status.** Proved. [TimeAverage](../ProjectAinos/SpecialFunctions/TimeAverage.lean)
