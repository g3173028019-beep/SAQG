# Lean checks for shared-area gravity

[Sixth-edition project](v6/) · [Six joint results](v6/checks/JointSix.txt) · [7,692 named checks](v6/checks/Verified.tsv) · [Page 67 correction](../docs/ERRATUM-17.md)

The [V6 project](v6/) pins Lean 4.37.1 and its dependencies. Its README explains how to rebuild the sources and compare axiom sets. The [build report](v6/checks/BUILD.md) distinguishes compiled modules, imported prerequisites and named checks.

## Section map and the reference ring

[Sections 2–36](v6/checks/SECTIONS.md) · [Section 9 results and open proof](v6/checks/SECTION-09.md) · [Section 9 declarations](v6/checks/Section09Names.tsv)

The 2,896-source project now indexes 7,692 distinct declarations with recorded axiom reports. The §9 update includes the common chart construction, the finite smooth lift under its reference hypotheses and the radial projection test. The source merge uses saved verification records. A fresh combined build has not been run.

## Sections 2–8, 10–12 and 32–36

[Scope and entry points](v6/checks/DEC22.md) · [Names by group](v6/checks/Dec22Names.tsv) · [Module index](v6/checks/Dec22Modules.tsv)

Run `python3 verify.py --dec22` from `formal/v6` to select the 29 targeted entry points and check 3,099 names. The update adds 2,344 names to the previous 4,625. It includes the local §8 variation and bracket proofs. The separate §9 update has its own replay entry.

## Sections 25–31

[Section guide](v6/checks/SECTIONS-25-31.md) · [Names by section](v6/checks/SectionNames.tsv) · [Sources by section](v6/checks/SectionModules.tsv)

Run `python3 verify.py --sections-25-31` from `formal/v6` to reproduce the incremental check. The extension adds 1,644 previously unlisted names and a locally supplied proof of the §27 weld identity. The previous 2,980 results remain in the merged index.

## Earlier companion

[SAQGChecks.lean](SAQGChecks.lean) contains 16 separate theorems from the [earlier editions](https://github.com/g3173028019-beep/SAQG-Shared-Area-Quantum-Gravity/releases/tag/v2026.12.15.4). The original run used Lean 4.33.0. For the 4.37.1 replay, first make the dependencies available as described in the [V6 guide](v6/), then run the following from the v6 directory.

```sh
lake env lean -DmaxRecDepth=8192 ../SAQGChecks.lean
```

The larger recursion limit lets Lean elaborate the nine-letter argument. The proof file is unchanged. All 16 dependency reports use only the usual Lean axioms.

## Scope of those 16 statements

- **Projection onto a cut.** For an orthogonally projectable complex Hilbert subspace, `aperture_deficit` identifies the missing norm after an isometry. `intermediate_cut` and `no_lost_term` show precisely what an intermediate projection removes. Invariance of a physical sector still needs a separate argument.
- **Work and mass.** From the supplied balance equation, `work_remainder`, `unique_minimum` and `adjacent_gap` check the exact square remainder, uniqueness on the positive branch and the neighboring charge gap. `komar_split` verifies the integrated expressions for density, pressure and total mass given the assumed count of the hollow annulus. It accepts those integrals in evaluated form.
- **Endpoint comparison.** `clock_speed` tests the assumed real quadratic-form inequality on the vector \((1,-1/(1+H))\), where \(H\) is the positive square root of the mean ratio. `clock_quarter` deduces \(l>e/4\) for \(H^2<49\) and \(e>0\). `clock_saturation` shows sharpness at the level of the matrix inequality. The spectral estimate leading to this matrix and the existence of the terminal wave map are analytical steps.
- **Line balance.** `resolved_balance` determines the normalized marginal and the factor \(z=1/d\) from the pair law. `stationary_log_gap` and `frequency_only_obstruction` check the strict logarithmic inequality for an abstract finite table with a stationary positive weight. `nine_letter_obstruction` proves the concrete nine-letter case directly by summing over triples. Its hypothesis is equality against every line test, so it permits an unresolved parent. With positive inverse strengths depending only on the line frequency \(1+(a-b)/64\), it forces \(x>\log 9\). It does not derive the incident population, the dwell rule or thermality of a quantum state.
- **Bounded probes.** `nonnegative_initial_slope` and `constant_orbit_step` give the discrete concavity argument on a half-line and on all integers. Positivity and concavity of the phase-orbit energy must first be established for the actual dynamics.

The file does not formalize the field equations, continuum scattering, the finite-time recovery estimates or the gravitational interpretation of these models.
