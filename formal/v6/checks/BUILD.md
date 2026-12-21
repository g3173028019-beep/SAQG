# Build and audit record · 21 December 2026

## 22 December · Section 9 source integration

[Statement guide](SECTION-09.md) · [Named reports](Section09Names.tsv) · [Module inventory](Section09Modules.tsv)

The release adds the saved §9 results and three import roots. Its merged index lists 7,692 names. The new replay entry collects 752 public names from individual module logs. The index was assembled without a new combined Lean run.

## 22 December · Targeted verification

[Sections 2–8, 10–12 and 32–36](DEC22.md) · [Names](Dec22Names.tsv) · [Source inventory](Dec22Modules.tsv)

Lean 4.37.1 checked 579 added modules against the existing dependencies and replayed 3,099 named declarations in one environment. Of these, 2,344 were new to the index. Section 9 remained outside the update. The command was `python3 verify.py --dec22`. The previous and current imports were also loaded together to check namespace compatibility. This was an incremental verification.

Across that 6,969-name inventory, 6,951 entries report all three standard axioms, 13 report none, three report only `propext`, one reports only `Quot.sound` and one reports `Quot.sound` and `propext`. The individual reports are in [Verified.tsv](Verified.tsv).

## Previous incremental build of §§25–31

The [section guide](SECTIONS-25-31.md) records the eight entry points and their scope. This extension reuses the previously built dependencies. It contributes 343 new sources, 1,644 new names from the input and one locally proved lemma to the base below. At that stage the merged index contained 4,625 distinct names. Of these, 4,619 use the three standard axioms, one uses only `propext`, and five report no axioms. The counts combine the two checked inventories. This update did not run a new full build.

## Original 2,980-name source rebuild

[Project guide](../README.md) · [Joint theorem signatures](JointSix.txt) · [All reported names](Verified.tsv) · [Source digests](Sources.tsv)

We rebuilt the supplied project on Debian under WSL 2 from an empty project build directory. The workspace used the nine pinned Git revisions in [the manifest](../lake-manifest.json). Only external dependencies used precompiled cache files. No SAQG build products were imported from the original proof sessions.

```text
Lean (version 4.37.1, x86_64-unknown-linux-gnu, commit 6be762c4573d467cf3159beda61a8e74cc269a36, Release)
Lake version 5.0.0-src+6be762c (Lean version 4.37.1)
```

## Reproduction record

| Test | Result |
|---|---|
| Input package | 2,429 manifest entries matched. Of 1,446 Lean files, 1,445 have their original digests. One has two explicit instance names. |
| Joint chain | 41 source modules including the five joint files. The six named results passed a separate Lean invocation with warnings treated as errors. |
| Full build | Lake completed all requested targets. All 1,445 expected module outputs were present. |
| Alternative historical entry | The remaining §35 spatial audit file compiled separately. It has the same module basename as a root audit. |
| Named replay | One import environment, 2,974 distinct archived names plus six joint results. The axiom sets for the archived names match the supplied index. |
| Earlier companion | The original 16 checks passed separately with `-DmaxRecDepth=8192`. They are excluded from the 2,980. |

## Axioms reported for the 2,980 names

| Exact reported set | Count |
|---|---:|
| (none) | 4 |
| Classical.choice,Quot.sound,propext | 2975 |
| propext | 1 |

The original source archive and reference paper are identified in [reference.json](reference.json). The build configuration declares `allowNonModules = true` to prevent repeated mixed-module import warnings. This was the only configuration change for the base rebuild. The incremental update adds the new root modules to the Lake library globs. The original aggregate failed when importing both first-jet modules because Lean generated the same local matrix instance names. We [named the two phase instances](instance-names.diff) and rebuilt their dependents. The types, values, priorities, statements and proof bodies are unchanged. Source linter warnings were retained. We did not globally promote style diagnostics to errors or weaken proof obligations. The bundled `IntegrationAudit` checks the declarations imported by its own entry point. The independent name replay has a separate scope and includes the six joint results.

These checks concern elaboration, kernel checking and recorded axiom dependencies. They do not validate the physical premises, independently reconstruct the experiments or certify every sentence in the paper. See [the corrected inverse](../../../docs/ERRATUM-17.md).
