import Gravity.Section08ActualWeakVariations

/-! Real fixed-coordinate spatial metric jets of a true jointly
smooth history. Both derivative indices are the actual partial
derivatives occurring in the chosen scalar-density definition. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 1600000

abbrev HistorySpaceTime := ℝ×Coord

def historySpatialDerivative (a : Fin 4) (f : HistorySpaceTime→ℝ) : HistorySpaceTime→ℝ :=
  fun x=>(fderiv ℝ f x) (0,axis a)

theorem actual_fixed_time_spatial_derivative (f : HistorySpaceTime→ℝ)
    (hf : Differentiable ℝ f) (a : Fin 4) (t : ℝ) (x : Coord) :
    derivativeIn (axis a) (fun y=>f (t,y)) x=historySpatialDerivative a f (t,x) := by
  let e : Coord→HistorySpaceTime := fun y=>(t,y)
  let L : Coord→L[ℝ] HistorySpaceTime :=
    (0 : Coord→L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Coord)
  have E : HasFDerivAt e L x := (hasFDerivAt_const (c:=t) x).prodMk (hasFDerivAt_id x)
  have D := (hf (t,x)).hasFDerivAt.comp x E
  unfold derivativeIn historySpatialDerivative
  change (fderiv ℝ (f ∘ e) x) (axis a)=(fderiv ℝ f (t,x)) (0,axis a)
  rw [D.fderiv]
  rfl

theorem actual_history_space_time_spatial_first_jet
    (G : HistorySpaceTime→MetricComponents) (a i j : Fin 4)
    (reg : ContDiff ℝ 5 (fun p=>G p i j)) :
    ContDiff ℝ 4 (fun p : HistorySpaceTime=>actualFirstSpatialMetricJet (fun x=>G (p.1,x)) p.2 a i j) := by
  let f : HistorySpaceTime→ℝ := fun p=>G p i j
  have H : ContDiff ℝ 4 (historySpatialDerivative a f) :=
    (reg.fderiv_right (by norm_num)).clm_apply contDiff_const
  have E : (fun p : HistorySpaceTime=>actualFirstSpatialMetricJet (fun x=>G (p.1,x)) p.2 a i j)=
      historySpatialDerivative a f := by
    funext p
    exact actual_fixed_time_spatial_derivative f (reg.differentiable (by norm_num)) a p.1 p.2
  rwa [E]

theorem actual_history_space_time_spatial_second_jet
    (G : HistorySpaceTime→MetricComponents) (a b i j : Fin 4)
    (reg : ContDiff ℝ 5 (fun p=>G p i j)) :
    ContDiff ℝ 3 (fun p : HistorySpaceTime=>actualSecondSpatialMetricJet (fun x=>G (p.1,x)) p.2 a b i j) := by
  let f : HistorySpaceTime→ℝ := fun p=>G p i j
  let F := historySpatialDerivative b f
  have H : ContDiff ℝ 4 F := (reg.fderiv_right (by norm_num)).clm_apply contDiff_const
  have J : ContDiff ℝ 3 (historySpatialDerivative a F) :=
    (H.fderiv_right (by norm_num)).clm_apply contDiff_const
  have E : (fun p : HistorySpaceTime=>actualSecondSpatialMetricJet (fun x=>G (p.1,x)) p.2 a b i j)=
      historySpatialDerivative a F := by
    funext p
    have A : derivativeIn (axis b) (fun y=>G (p.1,y) i j)=(fun y=>F (p.1,y)) := by
      funext y
      exact actual_fixed_time_spatial_derivative f (reg.differentiable (by norm_num)) b p.1 y
    change derivativeIn (axis a) (derivativeIn (axis b) (fun y=>G (p.1,y) i j)) p.2=_
    rw [A]
    exact actual_fixed_time_spatial_derivative F (H.differentiable (by norm_num)) a p.1 p.2
  rwa [E]

#print axioms actual_fixed_time_spatial_derivative
#print axioms actual_history_space_time_spatial_first_jet
#print axioms actual_history_space_time_spatial_second_jet
end
end SAQG.Sections.Gravity.ReggeInterpolation
