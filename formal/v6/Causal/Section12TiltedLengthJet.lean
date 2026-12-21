import Causal.Section12TiltWardCoordinates
import Causal.ActualMiddleTurnFirstJet
/-! Transfer all measured jets, including the true tent-pole direction, from
an arbitrary tilted affine ambient cut motion into the frozen-shell 11 slots. -/
namespace SAQG.Causal.FacetTransport
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 520000
structure TiltStep where
  lo : ℝ
  hi : ℝ
  zlo : ℝ
  zhi : ℝ
  Q : ℝ
  ulo : TipDirections
  uhi : TipDirections
namespace TiltStep
def point (D : TiltStep) (t : ℝ) : TentVertex→FlatWardVector
  | .old=>tiltedWardTip D.lo D.zlo D.ulo t | .new=>tiltedWardTip D.hi D.zhi D.uhi t
  | .shell i=>flatWardShell D.Q t i
def sq (D : TiltStep) (t : ℝ) (i j : TentVertex) := flatWardSquaredEdge (D.point t i) (D.point t j)
def table (D : TiltStep) := lateralRegistration D.lo D.hi D.zlo D.zhi
def variation (D : TiltStep) : NorthLengthVariation :=
  let d i j := deriv (fun t=>D.sq t i j) 0
  ![d .old .new,d .old (.shell .E₁),d .old (.shell .E₂),d .old (.shell .E₃),d .old (.shell .U),
    d .old (.shell .V),d .new (.shell .E₁),d .new (.shell .E₂),d .new (.shell .E₃),d .new (.shell .U),
    d .new (.shell .V)]
def frozen (D : TiltStep) (t : ℝ) := northLine D.table D.variation t

theorem point_zero (D : TiltStep) (i : TentVertex) :
    D.point 0 i=lateralPoint D.lo D.hi D.zlo D.zhi i := by
  cases i <;> simp [point,lateralPoint,tiltedWardTip,flatWardShell,lateralCut,heightTangent,northAxis] <;> ext <;> simp

theorem sq_zero (D : TiltStep) (i j : TentVertex) : D.sq 0 i j=referenceVaried D.table i j := by
  unfold sq table
  rw [actual_lateral_length_read,D.point_zero,D.point_zero];rfl

theorem sq_diff (D : TiltStep) (i j : TentVertex) : Differentiable ℝ (fun t=>D.sq t i j) := by
  have F (k : TentVertex) : Differentiable ℝ (fun t=>D.point t k) := by
    cases k <;> unfold point tiltedWardTip flatWardShell <;> fun_prop
  have A:=F i;have B:=F j
  unfold sq flatWardSquaredEdge referenceMetric referenceTiltForm obliqueEuclidean
  fun_prop

private theorem symm (D : TiltStep) (i j : TentVertex) (t : ℝ) : D.sq t i j=D.sq t j i := by
  change middleMetricLinear (D.point t i-D.point t j) (D.point t i-D.point t j)=
    middleMetricLinear (D.point t j-D.point t i) (D.point t j-D.point t i)
  rw [←neg_sub];simp only [map_neg,LinearMap.neg_apply,neg_neg]

private theorem diagonal (D : TiltStep) (i : TentVertex) (t : ℝ) : D.sq t i i=0 := by
  unfold sq flatWardSquaredEdge;rw [sub_self];change middleMetricLinear 0 0=0;simp

theorem variation_reads (D : TiltStep) (i j : TentVertex) :
    northLengthChange D.variation i j=deriv (fun t=>D.sq t i j) 0 := by
  cases i with
  | old =>
    cases j with
    | old => simp [northLengthChange,D.diagonal]
    | new => rfl
    | shell i => cases i <;> rfl
  | new =>
    cases j with
    | old => simp_rw [D.symm .new .old];rfl
    | new => simp [northLengthChange,D.diagonal]
    | shell i => cases i <;> rfl
  | shell i =>
    cases j with
    | old => simp_rw [D.symm (.shell i) .old];cases i <;> rfl
    | new => simp_rw [D.symm (.shell i) .new];cases i <;> rfl
    | shell j => exact (actual_flat_ward_shell_lengths_stationary D.Q i j).deriv.symm

theorem frozen_jet (D : TiltStep) (i j : TentVertex) : MiddleFirstJet (fun t=>D.sq t i j)
    (fun t=>referenceVaried (D.frozen t) i j) := by
  refine ⟨by simpa only [frozen,north_line_zero] using D.sq_zero i j, northLengthChange D.variation i j,?_,reference_length_line_derivative _ _ i j⟩
  rw [D.variation_reads];exact ((D.sq_diff i j) 0).hasDerivAt

end TiltStep
#print axioms TiltStep.point_zero
#print axioms TiltStep.sq_zero
#print axioms TiltStep.variation_reads
#print axioms TiltStep.frozen_jet
end
end SAQG.Causal.FacetTransport
