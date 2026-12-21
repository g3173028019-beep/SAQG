import Causal.Section12NativeFrameSigns
import Causal.Section12UniformMeasuredHessian
/-! All finite tilted-step regularity (five vanishing deficits, strict
interior/exterior, polar and equatorial ambient circuit orientations)
holds in a single as-small-as-desired width neighborhood. -/
namespace SAQG.Causal.FacetTransport
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 490000
structure TiltRegular (D : TiltStep) : Prop where
  closed : ClosedBranchAt D.table
  exterior : ExteriorBranchAt D.table
  flat : ∀ h,closedDefect D.table h=0
  polar : ∀ b,D.polarOriented b 0
  equator : ∀ h,D.eqOriented h 0

abbrev StepArgs:=StarPos×ℝ
def collapsedStep : StepArgs := (((2,0),0),0)
def originalArgs (A : StepArgs) : TiltArgs :=
  ((A.1.1.1,A.1.1.1+A.2),(A.1.1.2-A.1.1.1*A.1.2,A.1.2))

theorem forward_step_table (A : StepArgs) (Q : ℝ) (u v : TipDirections) :
    (forwardTiltStep A.1 A.2 Q u v).table=tReg (originalArgs A) := by
  unfold forwardTiltStep TiltStep.table tReg originalArgs lateralLineRegistration
  congr 1 <;> ring

theorem regular_tilted_step : ∀ᶠ A : StepArgs in 𝓝 collapsedStep,0<A.2→∀ Q : ℝ,∀ u v : TipDirections,
    TiltRegular (forwardTiltStep A.1 A.2 Q u v) := by
  have C : Tendsto originalArgs (𝓝 collapsedStep) (𝓝 tOrigin) := by
    have H : Continuous originalArgs := by unfold originalArgs;fun_prop
    have E : originalArgs collapsedStep=tOrigin := by norm_num [originalArgs,collapsedStep,tOrigin]
    exact E ▸ H.continuousAt
  have V : Tendsto Prod.fst (𝓝 collapsedStep) (𝓝 (((2,0),0):StarPos)) := continuous_fst.continuousAt
  have L : Tendsto (fun A : StepArgs=>(originalArgs A).2) (𝓝 collapsedStep) (𝓝 ((0,0):ℝ×ℝ)) :=
    (show Tendsto Prod.snd (𝓝 tOrigin) (𝓝 ((0,0):ℝ×ℝ)) from continuous_snd.continuousAt).comp C
  filter_upwards [V.eventually native_orient_uniform,C.eventually native_exterior_uniform_near_collapse,
    L.eventually native_closed_branch_uniform_width,L.eventually native_flat_uniform_width] with A S B F X w Q u v
  have W : (originalArgs A).1.1<(originalArgs A).1.2 := by simpa [originalArgs] using w
  have N :=S A.2 Q w u v
  have J :=forward_step_table A Q u v
  exact ⟨J ▸ F _ _ W,J ▸ B W,J ▸ X _ _ W,N.1,N.2⟩

#print axioms forward_step_table
#print axioms regular_tilted_step
end
end SAQG.Causal.FacetTransport
