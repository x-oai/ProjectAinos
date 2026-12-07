/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
import ProjectAinos

/-! The two trace reversals through the library root. `traceReverse σ` acts on a covariant
perturbation `h_{ab}` on the flat background with the Minkowski coefficients;
`densityTraceReverse` acts on a contravariant test density `φ^{jl}` with the inverse of the metric
coefficients `C`. Both keep their matrix types. -/

open ProjectAinos.SmoothGeometry ProjectAinos.SmoothGeometry.CoordinateMetric

example {d : ℕ} (σ : LorentzConvention) (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    traceReverse σ A = A - (flatTrace σ A / 2) • Minkowski.metricMatrix σ d := rfl

example {d : ℕ} (C φ : MinkowskiModel d → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (x : MinkowskiModel d) :
    densityTraceReverse C φ x = φ x - ((∑ m, ∑ n, C x m n * φ x m n) / 2) • (C x)⁻¹ := rfl
