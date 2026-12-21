import Gravity.Section27ActualPulseConformalTensor
import Gravity.Section27OriginalMeasuredAreaODE
import Gravity.Section27PulseConsequencesAnalytic
import Gravity.Section27QuietAreaSupport

/-! §27, 7536–7563: assemble existing computations on one original quiet
screen. This consumer takes the actual, already solved Cartesian contrast
on every original chart; the separate elliptic construction must supply it. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Filter Function MeasureTheory
open scoped ContDiff Topology
namespace SAQG.Full.Gravity.ProductScreen

local instance actualPulseBorelSpace : MeasurableSpace FourCoreScreen := borel FourCoreScreen
local instance actualPulseBorel : BorelSpace FourCoreScreen := ⟨rfl⟩

def actualMeasuredPulseMean (P : ℝ×FourCoreScreen→ℝ) (u : ℝ) : ℝ :=
  quietMean actualFourCoreQuietArea (fun x=>P (u,x))

abbrev ActualPulseOnScreen := ℝ×FourCoreScreen→ℝ

def actualPulseCoordinatePullback (j : ActualQuietConformalCoordinate)
    (H : ActualPulseOnScreen) (q : ℝ×(ℝ×ℝ)) : ℝ :=
  H (q.1,actualConformalChartToScreen j q.2)

/-- The actual classical Poisson output needed by the original section.
The weighted right-hand side is the same physically measured quiet mean,
never a reference-torus or unweighted mean. -/
structure ActualJointQuietCartesianContrast
    (I : Set ℝ) (F : ℝ) (P H : ActualPulseOnScreen) : Prop where
  continuous : ContinuousOn H (I ×ˢ (univ : Set FourCoreScreen))
  smoothAt : ∀ j : ActualQuietConformalCoordinate, ∀ u∈I,
    ∀ z∈actualConformalParameterDomain j,
      ContDiffAt ℝ 2 (actualPulseCoordinatePullback j H) (u,z)
  equation : ∀ j : ActualQuietConformalCoordinate, ∀ u∈I,
    ∀ z∈actualConformalParameterDomain j,
      -F*capEuclideanLaplacian (fun q=>actualPulseCoordinatePullback j H (u,q)) z =
        actualConformalQuietWeight j z*
          (actualPulseCoordinatePullback j P (u,z)-actualMeasuredPulseMean P u)

theorem actual_pulse_continuous_slice (I : Set ℝ) (H : ActualPulseOnScreen)
    (hH : ContinuousOn H (I ×ˢ (univ : Set FourCoreScreen))) {u : ℝ} (hu : u∈I) :
    Continuous (fun x=>H (u,x)) :=
  hH.comp_continuous (continuous_const.prodMk continuous_id) (fun x=>⟨hu,mem_univ x⟩)

theorem actual_joint_cartesian_pulse_is_native_contrast
    (I : Set ℝ) (F : ℝ) (P H : ActualPulseOnScreen) (hP : Continuous P)
    (h : ActualJointQuietCartesianContrast I F P H) {u : ℝ} (hu : u∈I) :
    ActualClassicalQuietContrast F ⟨fun x=>P (u,x),hP.comp (continuous_const.prodMk continuous_id)⟩
      ⟨fun x=>H (u,x),actual_pulse_continuous_slice I H h.continuous hu⟩ := by
  intro j
  refine ⟨?_,?_⟩
  · intro q hq
    have hqH := h.smoothAt j u hu q hq
    exact (hqH.comp q (contDiff_const.prodMk contDiff_id).contDiffAt).contDiffWithinAt
  · intro q hq
    rw [actual_quiet_conformal_divergence_is_cartesian j _ hq,←mul_div_assoc,
      div_eq_iff (actual_quiet_conformal_weight_positive j hq).ne']
    exact (h.equation j u hu q hq).trans (mul_comm _ _)

private theorem germ_slice {f g : ℝ×(ℝ×ℝ)→ℝ} {u : ℝ} {z : ℝ×ℝ}
    (h : f =ᶠ[𝓝 (u,z)] g) :
    (fun q=>f (u,q)) =ᶠ[𝓝 z] (fun q=>g (u,q)) :=
  h.comp_tendsto ((continuous_const.prodMk continuous_id).continuousAt (x:=z)).tendsto

/-- The local representative is required to agree with the *actual*
warping, height and quiet metric on a neighborhood, not only their
values at one point. The field equation is stated at the represented
point using the calibrated quiet constitutive stress ρ=2F K. -/
structure ActualOriginalPulseTensorAt
    (j : ActualQuietConformalCoordinate) (F : ℝ) (P H : ActualPulseOnScreen)
    (A : ℝ→ℝ) (u r : ℝ) (z : ℝ×ℝ) where
  fields : Fields
  areaGerm : fields.A =ᶠ[𝓝 u] A
  heightGerm : (fun q : ℝ×(ℝ×ℝ)=>fields.H q.1 q.2) =ᶠ[𝓝 (u,z)] actualPulseCoordinatePullback j H
  quietMetricGerm : ∀ i k,
    (fun q=>fields.h q i k) =ᶠ[𝓝 z] fun q=>if i=k then actualConformalQuietWeight j q else 0
  areaDensityActual : areaDensity fields ⟨u,r,z.1,z.2⟩=actualConformalQuietWeight j z
  contrastActual : -F*screenLaplacian fields ⟨u,r,z.1,z.2⟩=
    actualPulseCoordinatePullback j P (u,z)-actualMeasuredPulseMean P u
  originalFieldEquation : ∀ i k,
    fieldEquation fields F (fun p=>2*F*quietGaussian fields p)
      (fun p=>actualPulseCoordinatePullback j P (p.u,p.xy)) ⟨u,r,z.1,z.2⟩ i k
  pulseConserved : ∀ k, pulseCovariantDivergence fields
    (fun p=>actualPulseCoordinatePullback j P (p.u,p.xy)) ⟨u,r,z.1,z.2⟩ k=0
  axialDetNull : let q : Point := ⟨u,r,z.1,z.2⟩
    metric fields q 0 0*metric fields q 1 1-metric fields q 0 1*metric fields q 1 0= -1 ∧
      inverse fields q 0 0=0
  nullEllMetric : let q : Point := ⟨u,r,z.1,z.2⟩
    contraction (metric fields q) (nullEll fields q)=0
  physicalRankOnePulse : let q : Point := ⟨u,r,z.1,z.2⟩
    ∀ i k, pulseStress fields (fun p=>actualPulseCoordinatePullback j P (p.u,p.xy)) q i k=
      invSquare (A u)*actualPulseCoordinatePullback j P (u,z)*metric fields q i 1*metric fields q k 1
  nullParallel : ∀ k i,christoffel fields ⟨u,r,z.1,z.2⟩ k i 1=0
  originalFocusing : let q : Point := ⟨u,r,z.1,z.2⟩
    contraction (ricci fields q) (nullEll fields q)=actualPulseCoordinatePullback j P (u,z)/(2*F*(A u)^2)
  darkTidalTrace : actualPulseCoordinatePullback j P (u,z)=0 →
    screenTidalTrace fields ⟨u,r,z.1,z.2⟩=0
  areaRicciContribution :
    -2*deriv (deriv A) u/A u=actualMeasuredPulseMean P u/(2*F*(A u)^2)
  contrastRicciContribution :
    -screenLaplacian fields ⟨u,r,z.1,z.2⟩/(2*(A u)^2)=
      (actualPulseCoordinatePullback j P (u,z)-actualMeasuredPulseMean P u)/(2*F*(A u)^2)

theorem original_actual_quiet_pulse_pointwise_tensor
    (I : Set ℝ) (F : ℝ) (hF : 0<F) (P H : ActualPulseOnScreen)
    (hH : ActualJointQuietCartesianContrast I F P H)
    (A : ℝ→ℝ) (Ao : IsOpen I) (As : ContDiffOn ℝ 2 A I)
    (Apos : ∀ u∈I,0<A u)
    (Aeq : ∀ u∈I,-4*F*A u*deriv (deriv A) u=actualMeasuredPulseMean P u)
    (j : ActualQuietConformalCoordinate) {u : ℝ} (hu : u∈I) (r : ℝ) {z : ℝ×ℝ}
    (hz : z∈actualConformalParameterDomain j) :
    Nonempty (ActualOriginalPulseTensorAt j F P H A u r z) := by
  let h := actualPulseCoordinatePullback j H
  let w := actualConformalQuietWeight j
  let read : ℝ→(ℝ×ℝ)→ℝ := fun t x=>actualPulseCoordinatePullback j P (t,x)
  let q : Point := ⟨u,r,z.1,z.2⟩
  obtain ⟨B,Bp,Bs,Be⟩ := actual_pulse_positive_c2_germ_representative A u
    ((As u hu).contDiffAt (Ao.mem_nhds hu)) (Apos u hu)
  obtain ⟨G,Gs,Ge⟩ := actual_pulse_c2_germ_representative h (u,z) (hH.smoothAt j u hu z hz)
  obtain ⟨W,Wp,Ws,We⟩ := actual_pulse_positive_c2_germ_representative w z
    ((actual_quiet_conformal_weight_smoothAt j hz).of_le (by simp))
    (actual_quiet_conformal_weight_positive j hz)
  let D := actualConformalPulseFields B Bp Bs G Gs W Wp Ws
  have hL := actual_cartesian_pulse_laplacian_germ (germ_slice Ge)
  have hB : B u=A u := Be.eq_of_nhds
  have hB2 : deriv (deriv B) u=deriv (deriv A) u := Be.deriv.deriv_eq
  have hW : W z=w z := We.eq_of_nhds
  have hContrast := hH.equation j u hu z hz
  change -F*capEuclideanLaplacian (fun y=>h (u,y)) z =
    w z*(read u z-actualMeasuredPulseMean P u) at hContrast
  have hContr : -F*(capEuclideanLaplacian (fun y=>G (u,y)) z/W z) =
      read u z-actualMeasuredPulseMean P u := by
    rw [hL,hW,←mul_div_assoc,div_eq_iff (actual_quiet_conformal_weight_positive j hz).ne']
    exact hContrast.trans (mul_comm _ _)
  have ht : -4*F*B q.u*deriv (deriv B) q.u -
      F*(capEuclideanLaplacian (fun y=>G (q.u,y)) q.xy/W q.xy)=read q.u q.xy := by
    change -4*F*B u*deriv (deriv B) u -
      F*(capEuclideanLaplacian (fun y=>G (u,y)) z/W z)=read u z
    rw [hB,hB2,Aeq u hu]
    linarith only [hContr]
  obtain ⟨law,conserv,nell,ax,rankOne,par⟩ :=
    actual_conformal_pulse_tensor_equation B Bp Bs G Gs W Wp Ws F read q ht
  have hLap : screenLaplacian D q=capEuclideanLaplacian (fun y=>G (u,y)) z/W z := by
    apply (eq_div_iff (Wp z).ne').2
    rw [mul_comm]
    exact actual_conformal_pulse_tensor_laplacian B Bp Bs G Gs W Wp Ws q
  refine ⟨⟨D,Be,Ge,?_,?_,?_,law,conserv,ax,nell,?_,par,?_,?_,?_,?_⟩⟩
  · intro i k
    filter_upwards [We] with x hx
    change (if i=k then W x else 0)=(if i=k then w x else 0)
    rw [hx]
  · change Real.sqrt ((if (0:SIndices)=0 then W z else 0)*(if (1:SIndices)=1 then W z else 0)-
      (if (0:SIndices)=1 then W z else 0)*(if (1:SIndices)=0 then W z else 0))=w z
    norm_num [Fin.ext_iff,←pow_two]
    rw [Real.sqrt_sq (Wp z).le,hW]
  · change -F*screenLaplacian D q=_
    rw [hLap]
    exact hContr
  · simpa only [q,Point.xy,Prod.mk.eta,hB] using rankOne
  · simpa only [D,actualConformalPulseFields,q,Point.xy,Prod.mk.eta,read,hB] using
      actual_original_focusing D F (fun p=>2*F*quietGaussian D p)
        (fun p=>read p.u p.xy) q hF.ne' rfl (law 0 0)
  · intro dark
    exact original_dark_patch_zero_tidal_trace D F (fun p=>2*F*quietGaussian D p)
      (fun p=>read p.u p.xy) q hF.ne' rfl (law 0 0) dark
  · have e := Aeq u hu
    field_simp [hF.ne',(Apos u hu).ne']
    linear_combination e
  · change -screenLaplacian D q/(2*(A u)^2)=(read u z-actualMeasuredPulseMean P u)/(2*F*(A u)^2)
    have e : -F*screenLaplacian D q=read u z-actualMeasuredPulseMean P u := by
      rw [hLap]
      exact hContr
    field_simp [hF.ne',(Apos u hu).ne']
    linear_combination e

#print axioms actual_pulse_continuous_slice
#print axioms actual_joint_cartesian_pulse_is_native_contrast
#print axioms original_actual_quiet_pulse_pointwise_tensor
end SAQG.Full.Gravity.ProductScreen
