import Gravity.Section09HamiltonForwardTable

/-! Genuine smooth finite-dimensional coefficient kernels of the original
Hamilton map. This file does not replace the standard smooth tame
composition theorem by a fixed-site jet estimate. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
open Filter
open scoped BigOperators Topology ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.QuietAnalyticMeridian SAQG.Sections.Gravity.QuietMaterialReference

attribute [local irreducible] movingLaboratory movingU movingInv movingActualMark nativeRawMetricJetValue

private theorem hDecode_smooth : ContDiff ℝ ∞ hDecode := by
  have P (s : HamiltonCoord) : ContDiff ℝ ∞ (fun a : HamiltonCoord→ℝ=>a s) :=
    contDiff_apply ℝ (fun _ : HamiltonCoord=>ℝ) s
  have S := (P (.inl 0)).prodMk ((P (.inl 1)).prodMk ((P (.inl 2)).prodMk (P (.inl 3))))
  have T : ContDiff ℝ ∞ (fun a : HamiltonCoord→ℝ=>fun i : Fin 13=>a (.inr i)) :=
    contDiff_pi.mpr fun i=>P (.inr i)
  exact S.prodMk T

private theorem hSlot_smooth (s : HamiltonForwardSlot) :
    ContDiff ℝ ∞ (fun a : HamiltonForwardSlot→ℝ=>a s) :=
  contDiff_apply ℝ (fun _ : HamiltonForwardSlot=>ℝ) s

private theorem hMetricJet_smooth (i j : Fin 4) : ContDiff ℝ ∞ (fun a=>hMetricJet a i j) := by
  have X (k : Option (Fin 4)) :
      ContDiff ℝ ∞ (fun a : HamiltonForwardSlot→ℝ=>hDecode (fun b=>a (.movedX (k,b)))) :=
    hDecode_smooth.comp (contDiff_pi.mpr fun b=>hSlot_smooth (.movedX (k,b)))
  exact ((X none).prodMk ((X (some i)).prodMk (X (some j)))).prodMk
    (contDiff_const.prodMk (contDiff_const.prodMk contDiff_const))

private theorem hMarkJet_smooth : ContDiff ℝ ∞ hMarkJet := by
  have X (k : Bool) :
      ContDiff ℝ ∞ (fun a : HamiltonForwardSlot→ℝ=>hDecode (fun b=>a (.nativeMark (k,b)))) :=
    hDecode_smooth.comp (contDiff_pi.mpr fun b=>hSlot_smooth (.nativeMark (k,b)))
  exact ((X false).prodMk (X true)).prodMk
    ((hSlot_smooth .window).prodMk (hSlot_smooth .exteriorMark))

theorem original_Hamilton_metric_coefficient_smooth
    (p : ChartParameters) (a : HamiltonForwardSlot→ℝ) (i j : Fin 4)
    (fld : MaterialSmoothFieldAt (movingLaboratory p) (movingU p) (movingInv p)
      (hDecode (fun b=>a (.movedX (none,b))))) :
    ContDiffAt ℝ ∞ (nativeHamiltonForwardMetric p i j) a := by
  have V (k l : Fin 4) : ContDiffAt ℝ ∞
      (fun x=>nativeRawMetricJetValue p (hMetricJet x k l)) a := by
    have R : ContDiffAt ℝ ∞ (nativeRawMetricJetValue p) (hMetricJet a k l) :=
      original_native_raw_jet_metric_smooth p (hMetricJet a k l) fld
    have H : ContDiffAt ℝ ∞ (fun x : HamiltonForwardSlot→ℝ=>hMetricJet x k l) a :=
      (hMetricJet_smooth k l).contDiffAt
    exact ContDiffAt.comp (g:=nativeRawMetricJetValue p)
      (f:=fun x : HamiltonForwardSlot→ℝ=>hMetricJet x k l) a R H
  have S (s : HamiltonForwardSlot) : ContDiffAt ℝ ∞ (fun x : HamiltonForwardSlot→ℝ=>x s) a :=
    (hSlot_smooth s).contDiffAt
  have G : ContDiffAt ℝ ∞ (fun x : HamiltonForwardSlot→ℝ=>∑ k : Fin 4,∑ l : Fin 4,
      x (.jac (k,i))*x (.jac (l,j))*nativeRawMetricJetValue p (hMetricJet x k l)) a := by
    apply ContDiffAt.sum
    intro k _
    apply ContDiffAt.sum
    intro l _
    exact ((S _).mul (S _)).mul (V k l)
  exact ((S .window).mul G).add ((contDiffAt_const.sub (S .window)).mul (S (.exterior (i,j))))

theorem original_Hamilton_mark_coefficient_smooth
    (p : ChartParameters) (a : HamiltonForwardSlot→ℝ)
    (r : AnalyticAt ℝ (movingRadius p) (hMarkJet a).1.1)
    (φ : AnalyticAt ℝ movingAzimuth (hMarkJet a).1.1)
    (h : AnalyticAt ℝ (literalMovingHeight p) (hMarkJet a).1.1)
    (u : AnalyticAt ℝ (movingU p) (hMarkJet a).1.1)
    (v : AnalyticAt ℝ (movingInv p) (hMarkJet a).1.1)
    (pos : 0<normSq p.κ (lieRate (movingU p) (movingInv p) (hMarkJet a).1.2 (hMarkJet a).1.1)) :
    ContDiffAt ℝ ∞ (nativeHamiltonForwardMark p) a :=
  (original_nonzero_compact_angular_mark_jet_smooth p (hMarkJet a) r φ h u v pos).comp a
    hMarkJet_smooth.contDiffAt

/-- Once the actual sampled jet curve is provided, its ordinary
chain-rule derivative is the derivative of the physical output itself.
The metric is sampled at `ψ t q` at every t, including in the
eventual equality used to transport the derivative. -/
theorem original_Hamilton_exact_row_curve_chain
    (p : ChartParameters) (X ψ : ℝ→MovingInput→MovingInput) (χ : MovingInput→ℝ)
    (b : ℝ→MovingInput→MaterialSmallMatrix) (c : ℝ→MovingInput→ℝ)
    (q : MovingInput) (t₀ : ℝ) (row : Option HamiltonMetricRows) (v : HamiltonForwardSlot→ℝ)
    (J : HasDerivAt (fun t=>actualHamiltonFirstJet (X t) (ψ t) χ (b t) (c t) q) v t₀)
    (O : DifferentiableAt ℝ (nativeHamiltonForwardRow p row)
      (actualHamiltonFirstJet (X t₀) (ψ t₀) χ (b t₀) (c t₀) q))
    (reg : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ (X t) (ψ t q) ∧
      (∀ a,DifferentiableAt ℝ (fun x=>movingLaboratory p x a) (X t (ψ t q))) ∧
      DifferentiableAt ℝ (movingU p) (X t (ψ t q))) :
    HasDerivAt (fun t=>match row with
      | none => χ q*actualHamiltonMark p (X t) q+(1-χ q)*c t q
      | some (i,j) => χ q*actualMaterialTensorPullback (ψ t) originalMaterialSpacetimeDirections
          originalMaterialSpacetimeDual (actualHamiltonMetric p (X t)) q i j+
          (1-χ q)*b t q i j)
      (fderiv ℝ (nativeHamiltonForwardRow p row)
        (actualHamiltonFirstJet (X t₀) (ψ t₀) χ (b t₀) (c t₀) q) v) t₀ := by
  apply (O.hasFDerivAt.comp_hasDerivAt t₀ J).congr_of_eventuallyEq
  filter_upwards [reg] with t R
  cases row with
  | none => exact (original_Hamilton_mark_table_readback p (X t) (ψ t) χ (b t) (c t) q).symm
  | some ij =>
    obtain ⟨i,j⟩ := ij
    exact (original_Hamilton_metric_table_readback p (X t) (ψ t) χ (b t) (c t) q
      i j R.1 R.2.1 R.2.2).symm

#print axioms original_Hamilton_metric_coefficient_smooth
#print axioms original_Hamilton_mark_coefficient_smooth
#print axioms original_Hamilton_exact_row_curve_chain
end SAQG.Sections.Gravity.MaterialGramConnection
