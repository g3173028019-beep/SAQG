import Gravity.Section09HamiltonPhysicalDonorJointKernel

/-! Convert the actual native physical directional jets on the fixed
zero-offset slice into derivatives on the normalized real torus
cover. The angular axis contributes one factor 1/(2π) per use. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
open Set Filter
open scoped Topology ContDiff
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.Smooth9 SAQG.Sections.Gravity.Smooth9.RingMask

def nativeAxisScale (i : Fin 4) : ℝ := if i=3 then (2*Real.pi)⁻¹ else 1
def normalizedSiteLinear : TorusCover→L[ℝ]MovingInput :=
  spacetimeChart.symm.toContinuousLinearMap.prod (0 : TorusCover→L[ℝ]FieldOffsets)

theorem original_native_axis_scale_exact (i : Fin 4) :
    normalizedSiteLinear (nativeAxisScale i • coverAxis i)=originalMaterialSpacetimeDirections i := by
  fin_cases i <;> simp [normalizedSiteLinear,nativeAxisScale,coverAxis,spacetimeChart,
    originalMaterialSpacetimeDirections,smul_eq_mul]
  field_simp [Real.pi_ne_zero]

def nativeJetScale : (r : ℕ)→(Fin r→Fin 5)→ℝ
  | 0,_ => 1
  | r+1,j => Fin.cases (nativeJetScale r (Fin.tail j))
      (fun i=>nativeAxisScale i*nativeJetScale r (Fin.tail j)) (j 0)

section Restrict
variable {H Z : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem original_scales_of_actual_restricted_directional_jet
    (A : TorusCover→L[ℝ]H) (d : Fin 4→H)
    (axis : ∀ i,A (nativeAxisScale i • coverAxis i)=d i)
    (f : H→Z) {O : Set H} (o : IsOpen O) (sf : ContDiffOn ℝ ∞ f O)
    (r : ℕ) (x : TorusCover) (hx : A x∈O) :
    actualCorrectionDirectionalJet d r f (A x)=
      fun j=>nativeJetScale r j • actualCorrectionDirectionalJet coverAxis r (f ∘ A) x j := by
  let O' := A ⁻¹' O
  have o' : IsOpen O' := o.preimage A.continuous
  have sFA : ContDiffOn ℝ ∞ (f ∘ A) O' :=
    sf.comp A.contDiff.contDiffOn (fun _ hx=>hx)
  induction r generalizing x with
  | zero => funext j; simp only [actualCorrectionDirectionalJet,nativeJetScale,one_smul,Function.comp_apply]
  | succ r ih =>
    funext j
    cases hj : j 0 using Fin.cases with
    | zero =>
      simpa only [actualCorrectionDirectionalJet,nativeJetScale,hj,Fin.cases_zero] using
        congrFun (ih x hx) (Fin.tail j)
    | succ i =>
      let g := fun y=>actualCorrectionDirectionalJet d r f y (Fin.tail j)
      let h := fun y=>actualCorrectionDirectionalJet coverAxis r (f ∘ A) y (Fin.tail j)
      have gg : DifferentiableAt ℝ g (A x) :=
        (((contDiffOn_pi.mp (original_actual_directional_jet_smooth d f r o sf) _) _
          hx).contDiffAt (o.mem_nhds hx)).differentiableAt (by simp)
      have hh : DifferentiableAt ℝ h x :=
        (((contDiffOn_pi.mp (original_actual_directional_jet_smooth coverAxis (f ∘ A) r o' sFA) _) _
          hx).contDiffAt (o'.mem_nhds hx)).differentiableAt (by simp)
      have e : g ∘ A =ᶠ[𝓝 x] (fun y=>nativeJetScale r (Fin.tail j) • h y) := by
        filter_upwards [o'.mem_nhds hx] with y hy
        exact congrFun (ih y hy) (Fin.tail j)
      have C := (gg.hasFDerivAt.comp x A.hasFDerivAt).fderiv
      have D := (hh.hasFDerivAt.const_smul (nativeJetScale r (Fin.tail j))).fderiv
      have E := congrArg (fun L : TorusCover→L[ℝ]Z=>L (nativeAxisScale i • coverAxis i))
        (C.symm.trans (e.fderiv_eq.trans D))
      rw [ContinuousLinearMap.comp_apply,axis,map_smul] at E
      change fderiv ℝ g (A x) (d i) =
        nativeAxisScale i • (nativeJetScale r (Fin.tail j) • fderiv ℝ h x (coverAxis i)) at E
      simp only [actualCorrectionDirectionalJet,nativeJetScale,hj,Fin.cases_succ]
      change fderiv ℝ g (A x) (d i) =
        (nativeAxisScale i*nativeJetScale r (Fin.tail j)) • fderiv ℝ h x (coverAxis i)
      rw [mul_smul]
      exact E

def normalizeActualJet (r : ℕ) : CorrectionJet Z r→L[ℝ]CorrectionJet Z r :=
  ContinuousLinearMap.pi (fun j=>
    nativeJetScale r j • (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin r→Fin 5=>Z) j))

theorem original_native_jet_equals_scaled_cover_jet
    (f : MovingInput→Z) {O : Set MovingInput} (o : IsOpen O) (sf : ContDiffOn ℝ ∞ f O)
    (r : ℕ) (x : TorusCover) (hx : hNormalizedSite x∈O) :
    actualCorrectionDirectionalJet originalMaterialSpacetimeDirections r f (hNormalizedSite x)=
      normalizeActualJet r (actualCorrectionDirectionalJet coverAxis r (f ∘ hNormalizedSite) x) :=
  original_scales_of_actual_restricted_directional_jet normalizedSiteLinear
    originalMaterialSpacetimeDirections original_native_axis_scale_exact f o sf r x hx
end Restrict

#print axioms original_native_axis_scale_exact
#print axioms original_native_jet_equals_scaled_cover_jet
end SAQG.Sections.Gravity.Hamilton09

