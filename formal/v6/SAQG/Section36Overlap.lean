import Foundation.GeneratorSquare
import Foundation.PlanarSelfAdjoint
import Mathlib.Analysis.Complex.Trigonometric

/-! The literal logarithmic radial wave-number evolution used for the
conclusion's overlap-only Hamiltonian (main.tex 122–125, 9397–9399).
The planar Fourier chart retains every angular fibre. This does not
identify an independently perturbed contact Hamiltonian with free motion. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace SAQG.Sections.Conclusion
open SAQG.Foundation.AreaHilbert SAQG.Foundation.LogPolar
open SAQG.Foundation.PlanarFourier SAQG.Foundation.PhysicalContactSpectrum
open SAQG.Foundation.PlanarResolvent SAQG.Foundation.MultiplierOperator
open SAQG.Foundation.PlanarSelfAdjoint SAQG.Foundation.GeneratorSquare
set_option autoImplicit false
set_option maxHeartbeats 1200000

def overlapAngle (ħ lam τ : ℝ) (p : ℝ×ℝ) : ℝ := -(τ*lam*(scale*p.1)^2)/ħ
def overlapPhase (ħ lam τ : ℝ) (p : ℝ×ℝ) : ℂ :=
  Complex.exp ((overlapAngle ħ lam τ p:ℂ)*Complex.I)

theorem original_overlap_phase_unit_norm (ħ lam τ : ℝ) (p : ℝ×ℝ) :
    ‖overlapPhase ħ lam τ p‖=1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem overlapPhase_cont (ħ lam τ : ℝ) : Continuous (overlapPhase ħ lam τ) := by
  unfold overlapPhase overlapAngle
  fun_prop

def originalOverlapCylinder (ħ lam τ : ℝ) : CylinderL2 →L[ℂ] CylinderL2 :=
  boundedMul (overlapPhase_cont ħ lam τ).measurable
    (fun p=>(original_overlap_phase_unit_norm ħ lam τ p).le)

def originalOverlapMeeting (ħ lam τ : ℝ) (f : PlanarL2) : PlanarL2 :=
  planeFourier.symm (originalOverlapCylinder ħ lam τ (planeFourier f))

theorem original_overlap_meeting_radial_phase (ħ lam τ : ℝ) (f : PlanarL2) :
    ⇑(planeFourier (originalOverlapMeeting ħ lam τ f)) =ᵐ[cyl]
      fun p => overlapPhase ħ lam τ p*planeFourier f p := by
  rw [originalOverlapMeeting,planeFourier.apply_symm_apply]
  exact boundedMul_coe _ _ _

theorem original_overlap_meeting_norm (ħ lam τ : ℝ) (f : PlanarL2) :
    ‖originalOverlapMeeting ħ lam τ f‖=‖f‖ := by
  rw [←planeFourier.norm_map,←planeFourier.norm_map f]
  apply Lp.norm_eq_norm_of_ae_eq
  filter_upwards [original_overlap_meeting_radial_phase ħ lam τ f] with p hp
  rw [hp,norm_mul,original_overlap_phase_unit_norm,one_mul]

theorem original_overlap_meeting_zero (ħ lam : ℝ) (f : PlanarL2) :
    originalOverlapMeeting ħ lam 0 f=f := by
  apply planeFourier.injective
  apply Lp.ext
  filter_upwards [original_overlap_meeting_radial_phase ħ lam 0 f] with p hp
  rw [hp]
  simp [overlapPhase,overlapAngle]

theorem original_overlap_meeting_composes (ħ lam s t : ℝ) (f : PlanarL2) :
    originalOverlapMeeting ħ lam s (originalOverlapMeeting ħ lam t f)=
      originalOverlapMeeting ħ lam (s+t) f := by
  apply planeFourier.injective
  apply Lp.ext
  filter_upwards [original_overlap_meeting_radial_phase ħ lam s
    (originalOverlapMeeting ħ lam t f),original_overlap_meeting_radial_phase ħ lam t f,
    original_overlap_meeting_radial_phase ħ lam (s+t) f] with p A B C
  rw [A,B,C,←mul_assoc]
  congr 1
  unfold overlapPhase
  rw [←Complex.exp_add,←add_mul,←Complex.ofReal_add]
  congr 2
  unfold overlapAngle
  ring

theorem original_overlap_meeting_every_state_reversible (ħ lam t : ℝ) (f : PlanarL2) :
    originalOverlapMeeting ħ lam (-t) (originalOverlapMeeting ħ lam t f)=f := by
  rw [original_overlap_meeting_composes,neg_add_cancel,original_overlap_meeting_zero]

theorem original_overlap_meeting_preserves_actual_energy_graph (ħ lam t : ℝ)
    (f g : PlanarL2) (G : (f,g)∈canonicalSquareGraph lam 0) :
    (originalOverlapMeeting ħ lam t f,originalOverlapMeeting ħ lam t g)∈canonicalSquareGraph lam 0 := by
  change ∀ᵐ p ∂cyl, planeFourier g p=(squareWeight lam 0 p:ℂ)*planeFourier f p at G
  change ∀ᵐ p ∂cyl, planeFourier (originalOverlapMeeting ħ lam t g) p=
    (squareWeight lam 0 p:ℂ)*planeFourier (originalOverlapMeeting ħ lam t f) p
  filter_upwards [G,original_overlap_meeting_radial_phase ħ lam t f,
    original_overlap_meeting_radial_phase ħ lam t g] with p H F J
  rw [F,J,H]
  ring

theorem original_overlap_bare_energy_is_actual_square (f g : PlanarL2) :
    (f,g)∈canonicalSquareGraph 1 0 ↔
      ∃ h : PlanarL2,(f,h)∈planarDilationGraph ∧ (h,g)∈planarDilationGraph := by
  rw [canonicalSquareGraph]
  simp only [squareWeight,one_mul,add_zero]
  exact planar_dilation_square_graph f g

#print axioms original_overlap_meeting_radial_phase
#print axioms original_overlap_meeting_norm
#print axioms original_overlap_meeting_composes
#print axioms original_overlap_meeting_every_state_reversible
#print axioms original_overlap_meeting_preserves_actual_energy_graph
#print axioms original_overlap_bare_energy_is_actual_square
end SAQG.Sections.Conclusion
