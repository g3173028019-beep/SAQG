# Lean checks for shared-area gravity

**Scope.** This formal companion belongs to the [earlier editions](https://github.com/g3173028019-beep/SAQG/releases/tag/v2026.12.15.4). The fifth and sixth editions add no Lean proofs. The metric dynamics, spectral comparisons and nonlinear tests in the sixth edition are analytical arguments for review.

[SAQGChecks.lean](SAQGChecks.lean) contains 16 theorems in the `SAQGChecks` namespace. The file imports only mathlib. It checks individual implications in the papers, with every input to those implications stated in Lean.

## Running the checks

Use a mathlib project with Lean **4.33.0**. The reference project pins mathlib to `db584cd6d46c92f209a44c0f1c829460d327499d`. With that dependency available, run the following from the project root, replacing the path with the one on your machine.

```sh
lake env lean path/to/SAQGChecks.lean
```

A successful run prints an axiom dependency report for each theorem. In the reference run the only reported dependencies were `propext`, `Classical.choice` and `Quot.sound`.

## Scope

- **Projection onto a cut.** For an orthogonally projectable complex Hilbert subspace, `aperture_deficit` identifies the missing norm after an isometry. `intermediate_cut` and `no_lost_term` show precisely what an intermediate projection removes. Invariance of a physical sector still needs a separate argument.
- **Work and mass.** From the supplied balance equation, `work_remainder`, `unique_minimum` and `adjacent_gap` check the exact square remainder, uniqueness on the positive branch and the neighboring charge gap. `komar_split` verifies the integrated expressions for density, pressure and total mass given the assumed count of the hollow annulus. It accepts those integrals in evaluated form.
- **Endpoint comparison.** `clock_speed` tests the assumed real quadratic-form inequality on the vector \((1,-1/(1+H))\), where \(H\) is the positive square root of the mean ratio. `clock_quarter` deduces \(l>e/4\) for \(H^2<49\) and \(e>0\). `clock_saturation` shows sharpness at the level of the matrix inequality. The spectral estimate leading to this matrix and the existence of the terminal wave map are analytical steps.
- **Line balance.** `resolved_balance` determines the normalized marginal and the factor \(z=1/d\) from the pair law. `stationary_log_gap` and `frequency_only_obstruction` check the strict logarithmic inequality for an abstract finite table with a stationary positive weight. `nine_letter_obstruction` proves the concrete nine-letter case directly by summing over triples. Its hypothesis is equality against every line test, so it permits an unresolved parent. With positive inverse strengths depending only on the line frequency \(1+(a-b)/64\), it forces \(x>\log 9\). It does not derive the incident population, the dwell rule or thermality of a quantum state.
- **Bounded probes.** `nonnegative_initial_slope` and `constant_orbit_step` give the discrete concavity argument on a half-line and on all integers. Positivity and concavity of the phase-orbit energy must first be established for the actual dynamics.

The file does not formalize the field equations, continuum scattering, the finite-time recovery estimates or the gravitational interpretation of these models.
