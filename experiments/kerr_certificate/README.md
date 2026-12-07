# Kerr certificate generator

These scripts generate `ProjectAinos/GeneralRelativity/KerrCoefficients.lean` and
`ProjectAinos/GeneralRelativity/Kerr.lean`: the Kerr metric in the rational Boyer–Lindquist chart
`(t, r, χ = cos θ, φ)`, its certified Christoffel symbols and the vacuum equations
(Landau–Lifshitz §104).

- `gen.py` computes the metric and its Christoffel table with SymPy and prints the twenty
  nonzero symbols. The table is recomputed on every run and on every import (about a second);
  there is no cache, so a change of the metric in `compute` always takes effect.
- `kast.py` turns the SymPy expressions into Lean terms: exponents are written `^ (n : ℕ)`, and
  the denominators `Σ = r² + a²χ²` and `Δ = r² − 2Mr + a²` are atoms.
- `build.py` fills `template_coefficients.lean` with the coefficients `gtt`, `gtp`, `grr`, `gcc`,
  `gpp` and writes `KerrCoefficients.lean`, which holds `Σ`, `Δ`, the outer horizon and the
  coefficients and imports no certificate. It fills `template.lean` with the generated lemmas and
  writes `Kerr.lean`, which imports `KerrCoefficients.lean`. A consumer of the formulas alone,
  such as `StationaryFarField.lean`, imports `KerrCoefficients`;
  `checks/StationaryFarFieldImports.lean` checks that its import closure does not contain `Kerr`.

From the repository root:

```sh
cd experiments/kerr_certificate
../.venv/bin/python gen.py > /dev/null
../.venv/bin/python build.py ../../ProjectAinos/GeneralRelativity
```

The argument of `build.py` is the output directory (by default this directory). The outputs are
the checked-in files byte for byte. Lean checks every generated lemma; the scripts are not
trusted.
