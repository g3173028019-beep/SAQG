# Lean proofs for the sixth edition of SAQG

**[Six joint theorems](checks/JointSix.lean) · [Statements and axiom reports](checks/JointSix.txt) · [Declaration index](checks/Verified.tsv) · [§17 erratum](../../docs/ERRATUM-17.md)**

The project checks mathematical statements associated with [the technical paper](../../papers/theory/manuscript.pdf). Its reference is [45f0de4](https://github.com/g3173028019-beep/SAQG-Shared-Area-Quantum-Gravity/blob/45f0de419440aa86d08b2ddceabcf7a812ec4e9f/papers/theory/main.tex), including a counterexample to an intermediate formula on page 67. The corrected edition changes that line only.

## Section map and the reference ring

[Sections 2–36](checks/SECTIONS.md) · [Section 9 results and open proof](checks/SECTION-09.md) · [Section 9 declarations](checks/Section09Names.tsv)

The 2,896-source project now indexes 7,692 distinct declarations with recorded axiom reports. The §9 update includes the common chart construction, the finite smooth lift under its reference hypotheses and the radial projection test. The source merge uses saved verification records. A fresh combined build has not been run.

## Sections 2–8, 10–12 and 32–36

[Scope and proofs](checks/DEC22.md) · [Name index](checks/Dec22Names.tsv) · [Module index](checks/Dec22Modules.tsv)

That snapshot contained 2,368 Lean sources and 6,969 named declarations, including prerequisites. This incremental check added 579 modules and 2,344 distinct names. It includes the local §8 proof chain. The later §9 update is listed above.

## Sections 25–31

[Section guide and checked scope](checks/SECTIONS-25-31.md) · [Name index](checks/SectionNames.tsv) · [Module index](checks/SectionModules.tsv)

The preceding inventory contained 1,789 Lean source files and 4,625 distinct named declarations. That update used eight targeted Lake entry points, including two for §30. The update checks 1,756 names from the section logs, including 1,644 additions, and one locally proved §27 lemma. The [earlier release](https://github.com/g3173028019-beep/SAQG-Shared-Area-Quantum-Gravity/releases/tag/v2026.12.21.6.1) preserves the preceding 2,980-name snapshot.

## Start with the shared coefficient

For one prepared mass spectrum the proposed coefficient is $F=MJ/(4\pi)$. The six results below are in the namespace `SAQG.Comparison`. [Read the full signatures](checks/JointSix.txt) for the hypotheses and quantifiers.

| Lean source | Theorem | What it connects |
|---|---|---|
| [CalibrationChain](CalibrationChain.lean) | `same_preparation_calibration` | A reference charge and area, the ratio on other hinges, guide work and the right derivative of the pair kernel. |
| [FullBridge](FullBridge.lean) | `prepared_pair_and_weak_action` | The slope and a weak limit of sampled actions using one coefficient and local chart estimates. |
| [PartitionBridge](PartitionBridge.lean) | `prepared_pair_and_partitioned_action` | The partitioned construction with explicit uniform remainder and continuum comparison hypotheses. |
| [UnifiedResponse](UnifiedResponse.lean) | `joint_response_and_weak_action` | A positive measure representing the Euclidean response, the zero-momentum slope and the weak action. |
| [UnifiedResponse](UnifiedResponse.lean) | `joint_response_and_variations` | The first two action variations under smoothness and uniform derivative bounds. |
| [UnifiedSpectrum](UnifiedSpectrum.lean) | `prepared_complex_and_geometric_comparison` | Absolute continuity, complex continuation, the inverse-response residue and the geometric comparison with positive loads and a mass gap. |

The reference charge and area equations are inputs. The geometric results require a registered family and estimates on that family. The variation theorem also assumes bounds on third derivatives. Lean verifies the implications. Whether the state is realized dynamically, whether those estimates hold on general geometries and how to complete the ultraviolet dynamics remain scientific questions.

[Source compatibility change](checks/instance-names.diff) · Two formerly anonymous matrix instances in the phase module now have explicit local names. This prevents a collision when both first-jet modules are imported together. No mathematical definitions or proof steps were changed.

## Rebuild

The toolchain selects Lean **4.37.1**. The manifest locks Mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` and pins eight further dependencies. Use Git, elan and Python 3.10 or newer. From this directory on a fresh checkout run

```sh
python3 verify.py --hashes
lake exe cache get
python3 verify.py --six
python3 verify.py --sections-25-31
python3 verify.py --dec22
python3 verify.py --section-09
python3 verify.py
```

The cache command is optional and retrieves external dependencies. Choose one verification mode. The targeted commands check the six joint results, §§25–31, the early 22 December extension, or §9, respectively. With no flag the script builds all targets and checks the merged declaration index. For experiments in an edited copy, run `lake build` and the audit commands directly. Linux or a WSL-native directory is recommended.

- `lake build` builds the 2,895 project modules. A [second historical audit entry](audit/replay-variants/s35-massive/SAQGSection35SpatialAudit.lean) is checked separately with `lake env lean` because it shares its filename with the current entry.
- [AllNamed.lean](checks/AllNamed.lean) imports the project together and requests types and axiom dependencies for the 7,692 names in the merged index. The list includes prerequisites and supporting lemmas. Each declaration is counted once.
- The permitted axiom set is `propext`, `Classical.choice`, `Quot.sound`. The audit compares the actual set for each declaration with the index. The older [16 checks](../SAQGChecks.lean) are outside this count.
- Lake's `allowNonModules` setting declares the use of legacy Lean files with module-system dependencies. It avoids repeated import-format warnings without changing any proof statements. Style diagnostics can still appear.

## Source map

| Directory | Selected topics |
|---|---|
| [Foundation](Foundation/) | Endpoint operators, contacts, ribbon and current calculations |
| [Quantum](Quantum/) | Prepared spectra, measurement and charge calibration |
| [Gravity](Gravity/) | Hinges, registered material data, action and variations |
| [CK](CK/) | Analytic stages, control families and registered returns for §9 |
| [Causal](Causal/) | Cut transport and reduced gravitational steps |
| [Dynamics](Dynamics/) | Response functions, ordering, supports and finite rings |
| [Release](Release/) | Radiation, spectral bounds, crossing and propagation |

The [rebuild report](checks/BUILD.md) records the reference and checks. The results apply to individual statements. Counts of modules and declarations cannot establish how much of the physical theory is true.

