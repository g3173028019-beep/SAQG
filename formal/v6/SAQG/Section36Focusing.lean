import SAQG.Section36CommonState
import Gravity.Section27Einstein

/-! The same charge/area value also occurs in the original §27 observed
curvature. This is the actual compact-screen local field equation, not an
assertion that an arbitrary registered metric solves the continuum equations. -/
noncomputable section
namespace SAQG.Sections.Conclusion
open SAQG.Quantum SAQG.Sections.Gravity SAQG.Full.Gravity.ProductScreen
set_option autoImplicit false

variable {H T ι : Type} [DecidableEq H] [Fintype ι]

theorem original_same_occupied_guide_hinge_focusing
    (Q : Mesh (K:=ℝ) (H:=H) (T:=T))
    (S : SpectralPort ι) (M x a b r₁ r₂ : ℝ)
    (A : Q.registeredArea Q.reference=apertureArea r₁ r₂)
    (E : apertureSectorResidual Q S M x a b r₁ r₂=0)
    (D : Fields) (ρ P : Point→ℝ) (p : Point)
    (F₀ : conclusionGuideCoupling S M x a b≠0)
    (quiet : ρ p=2*conclusionGuideCoupling S M x a b*quietGaussian D p)
    (law : fieldEquation D (conclusionGuideCoupling S M x a b) ρ P p 0 0)
    (h : H) :
    contraction (ricci D p) (nullEll D p)=
      (P p/(D.A p.u)^2)*(Q.registeredArea h/Q.charge h) := by
  have Fh := original_hinge_charge_residual Q S M x a b r₁ r₂ h A
  rw [E,zero_div,add_zero] at Fh
  rw [actual_original_focusing D _ ρ P p F₀ quiet law]
  have Qh := (div_eq_iff (mul_ne_zero two_ne_zero (Q.areaNe h))).mp Fh
  rw [Qh]
  field_simp [F₀,Q.areaNe h,(D.A_pos p.u).ne']

#print axioms original_same_occupied_guide_hinge_focusing
end SAQG.Sections.Conclusion
