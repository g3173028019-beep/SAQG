import Dynamics.Analytic
import Quantum.DynamicsBridge
import Gravity.ReggeChain
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Original §36 ll. 9369–9382, together with the stated reference calibration
at ll. 1856–1865, 1906–1929. The occupied material port is used literally.
An independently measured line/dual transfer charge may have a finite error;
it is never identified with the ground generator expectation by definition. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval
namespace SAQG.Sections.Conclusion
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Sections.Gravity
set_option autoImplicit false
set_option maxHeartbeats 1400000

def apertureArea (r₁ r₂ : ℝ) : ℝ := Real.pi*(r₂^2-r₁^2)
def radialBoostLever (r₁ r₂ : ℝ) : ℝ := ∫ r in r₁..r₂, r

theorem original_radial_boost_lever (r₁ r₂ : ℝ) :
    radialBoostLever r₁ r₂=apertureArea r₁ r₂/(2*Real.pi) := by
  rw [radialBoostLever,integral_id,apertureArea]
  field_simp [Real.pi_ne_zero]

variable {H T C ι : Type} [DecidableEq H] [Fintype ι]

def conclusionGuideCoupling (S : SpectralPort ι) (M x a b : ℝ) : ℝ :=
  M*guideWorkJ S.dynamics x a b/(4*Real.pi)

def apertureSectorResidual (Q : Mesh (K:=ℝ) (H:=H) (T:=T))
    (S : SpectralPort ι) (M x a b r₁ r₂ : ℝ) : ℝ :=
  Q.charge Q.reference-(M*guideWorkJ S.dynamics x a b)*radialBoostLever r₁ r₂

/-- Connected closure transports the one measured reference gain,
including—not erasing—the finite charge-selection error. -/
theorem original_hinge_charge_residual (Q : Mesh (K:=ℝ) (H:=H) (T:=T))
    (S : SpectralPort ι) (M x a b r₁ r₂ : ℝ) (h : H)
    (A : Q.registeredArea Q.reference=apertureArea r₁ r₂) :
    Q.charge h/(2*Q.registeredArea h) =
      conclusionGuideCoupling S M x a b+
        apertureSectorResidual Q S M x a b r₁ r₂/(2*Q.registeredArea Q.reference) := by
  have E := Q.global_ratio h
  rw [E,Mesh.calibratedGain]
  unfold apertureSectorResidual conclusionGuideCoupling
  rw [original_radial_boost_lever,←A]
  field_simp [Q.areaNe h,Q.areaNe Q.reference,Real.pi_ne_zero]
  ring

theorem original_finite_registered_gain_is_same_F
    (Q : Mesh (K:=ℝ) (H:=H) (T:=T)) (S : SpectralPort ι) (M x a b r₁ r₂ : ℝ)
    (A : Q.registeredArea Q.reference=apertureArea r₁ r₂)
    (E : apertureSectorResidual Q S M x a b r₁ r₂=0) :
    Q.calibratedGain=2*conclusionGuideCoupling S M x a b := by
  have R := original_hinge_charge_residual Q S M x a b r₁ r₂ Q.reference A
  rw [E,zero_div,add_zero] at R
  have H : 2*(Q.charge Q.reference/(2*Q.registeredArea Q.reference))=Q.calibratedGain := by
    unfold Mesh.calibratedGain
    field_simp [Q.areaNe Q.reference]
  rw [←H,R]

/-- Joint §36 central prediction with the long-guide and occupied-sector
matching hypotheses explicit. No freely fitted face coupling or unrelated
response constant occurs. -/
theorem original_conclusion_same_state_pair_hinges_action
    (Q : Mesh (K:=ℝ) (H:=H) (T:=T)) (W : Wedges (K:=ℝ) (H:=H) (C:=C))
    (S : SpectralPort ι) (M x a b δ r₁ r₂ : ℝ) (X : 0≤x) (L : 0≤a) (R : 0≤b)
    (D : 0<δ) (G : ∀ i,δ≤S.mass i^2)
    (A : Q.registeredArea Q.reference=apertureArea r₁ r₂)
    (E : apertureSectorResidual Q S M x a b r₁ r₂=0) :
    let F := conclusionGuideCoupling S M x a b
    HasDerivWithinAt (pairKernelZ S.dynamics M x a b) F (Ioi 0) 0 ∧
    (∀ h,Q.charge h/(2*Q.registeredArea h)=F) ∧
    W.weightedAction Q=2*F*SAQG.Gravity.tot Q.hinges (fun h=>Q.registeredArea h*W.defect h) := by
  intro F
  refine ⟨pair_calibration S.dynamics M x a b δ X L R D (S.dynamics_gap δ G),?_,?_⟩
  · intro h
    rw [original_hinge_charge_residual Q S M x a b r₁ r₂ h A,E,zero_div,add_zero]
  · rw [action_is_regge,original_finite_registered_gain_is_same_F Q S M x a b r₁ r₂ A E]

/-- For a fixed measured aperture, approximate occupied-sector selection is
enough in a limit, uniformly in hinge choice. The material profile stays the
same; no estimate about convergence of an actual thermodynamic family is
inferred from closure. -/
theorem original_aperture_error_tends_to_same_coupling
    {α : Type} (l : Filter α) (S : SpectralPort ι) (M x a b r₁ r₂ : ℝ)
    (Q : α → Mesh (K:=ℝ) (H:=H) (T:=T)) (h : α→H)
    (A : ∀ e,(Q e).registeredArea (Q e).reference=apertureArea r₁ r₂)
    (E : Tendsto (fun e=>apertureSectorResidual (Q e) S M x a b r₁ r₂) l (𝓝 0)) :
    Tendsto (fun e=>(Q e).charge (h e)/(2*(Q e).registeredArea (h e)))
      l (𝓝 (conclusionGuideCoupling S M x a b)) := by
  have J (e : α) :
      (Q e).charge (h e)/(2*(Q e).registeredArea (h e))=
        conclusionGuideCoupling S M x a b+
          apertureSectorResidual (Q e) S M x a b r₁ r₂/(2*apertureArea r₁ r₂) := by
    rw [original_hinge_charge_residual (Q e) S M x a b r₁ r₂ (h e) (A e),A e]
  simp_rw [J]
  simpa only [zero_div,add_zero] using
    (tendsto_const_nhds (x:=conclusionGuideCoupling S M x a b)).add
      (E.div_const (2*apertureArea r₁ r₂))

#print axioms original_radial_boost_lever
#print axioms original_hinge_charge_residual
#print axioms original_finite_registered_gain_is_same_F
#print axioms original_conclusion_same_state_pair_hinges_action
#print axioms original_aperture_error_tends_to_same_coupling
end SAQG.Sections.Conclusion
