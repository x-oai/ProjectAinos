/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
import ProjectAinos.GeneralRelativity.StationaryFarField

/-! The stationary far field (Landau–Lifshitz §105) compares its linear field with the Kerr
coefficients `Kerr.sig`, `Kerr.gtt` and `Kerr.gtp` only. Its import closure must contain the
coefficient module `KerrCoefficients` and must not contain the generated Kerr certificate
`ProjectAinos.GeneralRelativity.Kerr`, whose Christoffel and Ricci lemmas it does not use. -/

open Lean Elab Command

run_cmd do
  let modules := (← getEnv).allImportedModuleNames
  unless modules.contains `ProjectAinos.GeneralRelativity.KerrCoefficients do
    throwError "StationaryFarField does not import ProjectAinos.GeneralRelativity.KerrCoefficients"
  if modules.contains `ProjectAinos.GeneralRelativity.Kerr then
    throwError "the import closure of StationaryFarField contains the Kerr certificate \
      ProjectAinos.GeneralRelativity.Kerr"

/-- The coefficients used by the comparison keep their names. -/
example (M a r c : ℝ) : ProjectAinos.GeneralRelativity.Kerr.gtp M a r c =
    -(2 * M * a * r * (1 - c ^ 2) / ProjectAinos.GeneralRelativity.Kerr.sig a r c) := rfl

example (M a r c : ℝ) : ProjectAinos.GeneralRelativity.Kerr.gtt M a r c =
    -(1 - 2 * M * r / ProjectAinos.GeneralRelativity.Kerr.sig a r c) := rfl
