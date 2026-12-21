import Gravity.Section27PillowArbitrarySmoothSource
import Gravity.Section27PillowArbitraryMeanTime
import Gravity.Section27TorusTimeEven

/-! Arbitrary source: exact measured mean, weighted centered source,
and one jointly smooth even periodic real solve. The only geometry
input to the zero-mode step is the literal all-integrable doubled
physical area law, not a PDE or a presumed zero mode. -/
namespace SAQG.Full.Gravity.ProductScreen
open SAQG.Gravity.Section27Fourier
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 1350000
local instance pillowGeneralMeasurable : MeasurableSpace FourCoreScreen := borel FourCoreScreen
local instance pillowGeneralBorel : BorelSpace FourCoreScreen := ⟨rfl⟩
local instance pillowGeneralCompact : CompactSpace FourCoreScreen := by
  let : CompactSpace (Icc (-8:ℝ) 8) := isCompact_iff_compactSpace.mp isCompact_Icc
  infer_instance

def actualPillowWeightPlane (x : Plane) : ℝ := actualPillowGlobalWeight (x 0,x 1)

theorem actual_pillow_weight_plane_smooth : ContDiff ℝ ∞ actualPillowWeightPlane := by
  have H : ContDiff ℝ ∞ (fun x : Plane=>(x 0,x 1)) := by fun_prop
  exact actual_pillow_global_weight_smooth.comp H

theorem actual_pillow_weight_plane_periodic : LatticePeriodic actualPillowWeightPlane := by
  have X : Periodic actualPillowWeightPlane (Pi.single (0:Fin 2) 1) := by
    intro x
    unfold actualPillowWeightPlane actualPillowGlobalWeight
    simp only [Pi.add_apply,Pi.single_eq_same,Pi.single_eq_of_ne (by decide : (1:Fin 2)≠0),
      add_zero,pillow_corner_dist_periodic_x]
  have Y : Periodic actualPillowWeightPlane (Pi.single (1:Fin 2) 1) := by
    intro x
    unfold actualPillowWeightPlane actualPillowGlobalWeight
    simp only [Pi.add_apply,Pi.single_eq_same,Pi.single_eq_of_ne (by decide : (0:Fin 2)≠1),
      add_zero,pillow_corner_dist_periodic_y]
  apply latticePeriodic_of_axes
  intro i
  fin_cases i
  · exact X
  · exact Y

theorem actual_pillow_weight_plane_even : Function.Even actualPillowWeightPlane := by
  intro x
  unfold actualPillowWeightPlane actualPillowGlobalWeight
  have T (w : Bool×Bool) : pillowCornerDistSq w ((-x) 0,(-x) 1)=pillowCornerDistSq w (x 0,x 1) :=
    pillow_corner_dist_even w (x 0,x 1)
  simp_rw [T]

def ActualPillowMeasuredAreaTransfer : Prop :=
  ∀ f : FourCoreScreen→ℝ, Integrable f actualFourCoreQuietArea →
    (∫ x in unitSquare,actualPillowWeightPlane x*f (actualPillowPhysicalCover (wrap x)))=
      (2/1024:ℝ)*(∫ p,f p ∂actualFourCoreQuietArea)

private theorem periodicSliceSmooth
    (P : ℝ×FourCoreScreen→ℝ) (I : Set ℝ) (IO : IsOpen I)
    (S : ActualTimeNativeSmooth I P) (t : ℝ) (T : t∈I) :
    ContDiff ℝ ∞ (fun x=>physicalPeriodicReadout P (t,x)) := by
  have D := actual_native_time_smooth_source_lifts_globally P I S
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have N : I ×ˢ (univ : Set Plane)∈𝓝 (t,x) := (IO.prod isOpen_univ).mem_nhds ⟨T,mem_univ _⟩
  exact (D.contDiffAt N).comp x (contDiff_const.prodMk contDiff_id).contDiffAt

theorem actual_native_time_source_continuous_slice
    (P : ℝ×FourCoreScreen→ℝ) (I : Set ℝ) (IO : IsOpen I)
    (S : ActualTimeNativeSmooth I P) (t : ℝ) (T : t∈I) :
    Continuous (fun p=>P (t,p)) := by
  apply actual_pillow_physical_cover_quotient.continuous_iff.mpr
  let f := fun x=>physicalPeriodicReadout P (t,x)
  have p : LatticePeriodic f := fun k x=>physical_periodic_readout_deck_shift P t x k
  have R : (fun y=>P (t,y)) ∘ actualPillowPhysicalCover=descend f := by
    funext z
    obtain ⟨x,rfl⟩ := wrap_surjective z
    rw [descend_wrap f p]
    rfl
  rw [R]
  exact continuous_descend f p (periodicSliceSmooth P I IO S t T).continuous

def actualGeneralPillowRHS (F : ℝ) (P : ℝ×FourCoreScreen→ℝ) (a : SpaceTime) : ℝ :=
  -((physicalPeriodicReadout P a-quietMean actualFourCoreQuietArea (fun p=>P (a.1,p)))/F)*
    actualPillowWeightPlane a.2

theorem actual_native_time_mean_smooth_on_same_measure
    (MP : ActualPillowMeasuredAreaTransfer)
    (P : ℝ×FourCoreScreen→ℝ) (I : Set ℝ) (IO : IsOpen I)
    (S : ActualTimeNativeSmooth I P) :
    ContDiffOn ℝ ∞ (fun t=>quietMean actualFourCoreQuietArea (fun p=>P (t,p))) I := by
  let g : SpaceTime→ℝ := fun a=>actualPillowWeightPlane a.2*physicalPeriodicReadout P a
  have C : ContDiffOn ℝ ∞ g (I ×ˢ (univ : Set Plane)) :=
    (actual_pillow_weight_plane_smooth.comp contDiff_snd).contDiffOn.mul
      (actual_native_time_smooth_source_lifts_globally P I S)
  have L : ∀ t∈I,LatticePeriodic (fun x=>g (t,x)) := by
    intro t _ k x
    change actualPillowWeightPlane (x+lattice k)*physicalPeriodicReadout P (t,x+lattice k)=_
    rw [actual_pillow_weight_plane_periodic k x,physical_periodic_readout_deck_shift P t x k]
  have E : EqOn (fun t=>(∫ x in unitSquare,g (t,x))/
    ((2/1024:ℝ)*quietArea actualFourCoreQuietArea))
    (fun t=>quietMean actualFourCoreQuietArea (fun p=>P (t,p))) I := by
    intro t T
    have D := actual_native_time_source_continuous_slice P I IO S t T
    have M := MP (fun p=>P (t,p)) (D.integrable_of_hasCompactSupport (.of_compactSpace _))
    change (∫ x in unitSquare,g (t,x))/((2/1024:ℝ)*quietArea actualFourCoreQuietArea)=_
    change (∫ x in unitSquare,actualPillowWeightPlane x*P (t,actualPillowPhysicalCover (wrap x)))/
      ((2/1024:ℝ)*quietArea actualFourCoreQuietArea)=_
    rw [M]
    unfold quietMean
    exact mul_div_mul_left _ _ (by norm_num : (2/1024:ℝ)≠0)
  exact ((actual_unit_square_time_average_smoothOn g I IO C L).div_const _).congr E.symm

theorem actual_general_pillow_rhs_joint_smooth
    (MP : ActualPillowMeasuredAreaTransfer) (F : ℝ)
    (P : ℝ×FourCoreScreen→ℝ) (I : Set ℝ) (IO : IsOpen I)
    (S : ActualTimeNativeSmooth I P) :
    ContDiffOn ℝ ∞ (actualGeneralPillowRHS F P) (I ×ˢ (univ : Set Plane)) := by
  have M := actual_native_time_mean_smooth_on_same_measure MP P I IO S
  have T : MapsTo Prod.fst (I ×ˢ (univ : Set Plane)) I := fun _ J=>J.1
  exact (((actual_native_time_smooth_source_lifts_globally P I S).sub
    (M.comp contDiff_fst.contDiffOn T)).div_const F).neg.mul
    (actual_pillow_weight_plane_smooth.comp contDiff_snd).contDiffOn

theorem actual_general_pillow_rhs_periodic (F : ℝ) (P : ℝ×FourCoreScreen→ℝ) (t : ℝ) :
    LatticePeriodic (fun x=>actualGeneralPillowRHS F P (t,x)) := by
  intro k x
  unfold actualGeneralPillowRHS
  dsimp only
  rw [physical_periodic_readout_deck_shift,actual_pillow_weight_plane_periodic]

theorem actual_general_pillow_rhs_even (F : ℝ) (P : ℝ×FourCoreScreen→ℝ) (t : ℝ) :
    Function.Even (fun x=>actualGeneralPillowRHS F P (t,x)) := by
  intro x
  unfold actualGeneralPillowRHS
  dsimp only
  rw [physical_periodic_readout_deck_even,actual_pillow_weight_plane_even]

theorem actual_general_pillow_rhs_zero_mean
    (MP : ActualPillowMeasuredAreaTransfer) (F : ℝ)
    (P : ℝ×FourCoreScreen→ℝ) (I : Set ℝ) (IO : IsOpen I)
    (S : ActualTimeNativeSmooth I P) (t : ℝ) (T : t∈I) :
    (∫ x in unitSquare,actualGeneralPillowRHS F P (t,x))=0 := by
  let a := quietMean actualFourCoreQuietArea (fun p=>P (t,p))
  let W := actualPillowWeightPlane
  let Q := fun x=>physicalPeriodicReadout P (t,x)
  have WC : Continuous W := actual_pillow_weight_plane_smooth.continuous
  have QC : Continuous Q := (periodicSliceSmooth P I IO S t T).continuous
  have PI : Integrable (fun p=>P (t,p)) actualFourCoreQuietArea :=
    (actual_native_time_source_continuous_slice P I IO S t T).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have X : (∫ x in unitSquare,W x*Q x)=(2/1024:ℝ)*(∫ p,P (t,p) ∂actualFourCoreQuietArea) :=
    MP _ PI
  have Y : (∫ x in unitSquare,W x)=(2/1024:ℝ)*quietArea actualFourCoreQuietArea := by
    change (∫ x in unitSquare,actualPillowWeightPlane x)=(2/1024:ℝ)*actualFourCoreQuietArea.real univ
    simpa only [mul_one,integral_const,smul_eq_mul,one_mul] using
      MP (fun _=>1) (integrable_const _)
  have WI : IntegrableOn W unitSquare (volume : Measure Plane) :=
    WC.continuousOn.integrableOn_compact unitSquare_compact
  have QI : IntegrableOn (fun x=>W x*Q x) unitSquare (volume : Measure Plane) :=
    (WC.mul QC).continuousOn.integrableOn_compact unitSquare_compact
  have D : (fun x=>actualGeneralPillowRHS F P (t,x))=
      (fun x=>(a*W x-W x*Q x)/F) := by
    funext x
    change -((Q x-a)/F)*W x=(a*W x-W x*Q x)/F
    ring
  rw [D,integral_div,integral_sub (WI.const_mul a) QI,integral_const_mul,Y,X]
  have K : a*quietArea actualFourCoreQuietArea=(∫ p,P (t,p) ∂actualFourCoreQuietArea) :=
    div_mul_cancel₀ _ actual_four_core_quiet_area_positive.ne'
  rw [←K]
  ring

theorem actual_arbitrary_measure_same_screen_even_fourier
    (MP : ActualPillowMeasuredAreaTransfer) (F : ℝ)
    (P : ℝ×FourCoreScreen→ℝ) (I : Set ℝ) (IO : IsOpen I)
    (S : ActualTimeNativeSmooth I P) :
    ∃ U : SpaceTime→ℝ, ContDiffOn ℝ ∞ U (I ×ˢ (univ : Set Plane)) ∧
      ∀ t∈I, LatticePeriodic (fun x=>U (t,x)) ∧ ContDiff ℝ ∞ (fun x=>U (t,x)) ∧
        Function.Even (fun x=>U (t,x)) ∧
        ∀ x, rectangularLap pillowPeriods (fun y=>U (t,y)) x=actualGeneralPillowRHS F P (t,x) := by
  let R := actualGeneralPillowRHS F P
  have H := actual_general_pillow_rhs_joint_smooth MP F P I IO S
  have L (t : ℝ) (_ : t∈I) := actual_general_pillow_rhs_periodic F P t
  have E (t : ℝ) (_ : t∈I) := actual_general_pillow_rhs_even F P t
  have Z (t : ℝ) (T : t∈I) : meanReal (fun x=>R (t,x))=0 := by
    rw [meanReal_eq_unitSquare _ (L t T)]
    exact actual_general_pillow_rhs_zero_mean MP F P I IO S t T
  have Q := actual_even_real_timeRectangularPoisson_of_Haar R I IO H L Z E pillowPeriods
    (by intro i; norm_num [pillowPeriods])
  exact ⟨_,Q⟩

#print axioms actual_pillow_weight_plane_smooth
#print axioms actual_native_time_source_continuous_slice
#print axioms actual_native_time_mean_smooth_on_same_measure
#print axioms actual_general_pillow_rhs_joint_smooth
#print axioms actual_general_pillow_rhs_zero_mean
#print axioms actual_arbitrary_measure_same_screen_even_fourier
end
end SAQG.Full.Gravity.ProductScreen

