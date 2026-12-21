import Release.DeSitterJointGreen
import Release.DeSitterSpatialCone

/-! The affine normalization moving an arbitrary initial conformal time
to zero is an actual isometry of the flat de Sitter chart. The momentum
and impulse factors below are derived from the coordinate ODE; the time
shift is not treated as a translation symmetry by itself. -/
namespace SAQG.Release.ConformalScalarKG
open Set
noncomputable section
set_option maxHeartbeats 1000000

def normalizedTime (τ t : ℝ) : ℝ := (t-τ)/(1-τ)

theorem normalized_scale (τ t : ℝ) (hτ : τ<1) (ht : t<1) :
    deSitterScale (normalizedTime τ t) = (1-τ)*deSitterScale t := by
  have hd : (1:ℝ)-τ≠0 := (sub_pos.mpr hτ).ne'
  have ht' : (1:ℝ)-t≠0 := (sub_pos.mpr ht).ne'
  have he : 1-normalizedTime τ t=(1-t)/(1-τ) := by
    unfold normalizedTime
    field_simp
    ring
  rw [deSitterScale,deSitterScale,he,inv_div,div_eq_mul_inv]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem normalized_tangent_metric (τ t dt : ℝ) (dX : E) (hτ : τ<1) (ht : t<1) :
    (deSitterScale (normalizedTime τ t))^2 * (‖((1-τ)⁻¹:ℝ) • dX‖^2-(dt/(1-τ))^2)
      = (deSitterScale t)^2*(‖dX‖^2-dt^2) := by
  have hd : 0<(1:ℝ)-τ := sub_pos.mpr hτ
  rw [normalized_scale τ t hτ ht,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hd.le)]
  field_simp

theorem shifted_mode_initial_values (τ : ℝ) (u v : ℝ→ℝ)
    (h0 : u 0=0) (h1 : v 0=1) :
    (1-τ)*u (normalizedTime τ τ)=0 ∧ v (normalizedTime τ τ)=1 := by
  simp [normalizedTime,h0,h1]

theorem shifted_mode_derivatives (τ t p m : ℝ) (hτ : τ<1) (ht : t<1)
    (u v : ℝ→ℝ)
    (hu : HasDerivAt u (v (normalizedTime τ t)) (normalizedTime τ t))
    (hv : HasDerivAt v (-(((1-τ)*p)^2+(m-2)*(deSitterScale (normalizedTime τ t))^2)*
      u (normalizedTime τ t)) (normalizedTime τ t)) :
    HasDerivAt (fun s => (1-τ)*u (normalizedTime τ s)) (v (normalizedTime τ t)) t ∧
    HasDerivAt (fun s => v (normalizedTime τ s))
      (-(p^2+(m-2)*(deSitterScale t)^2)*((1-τ)*u (normalizedTime τ t))) t := by
  have hd : (1:ℝ)-τ≠0 := (sub_pos.mpr hτ).ne'
  have hη : HasDerivAt (normalizedTime τ) (1/(1-τ)) t :=
    ((hasDerivAt_id t).sub_const τ).div_const (1-τ)
  constructor
  · have H := (hu.comp t hη).const_mul (1-τ)
    change HasDerivAt (fun s => (1-τ)*u (normalizedTime τ s)) _ t at H
    convert H using 1
    field_simp
  · have H := hv.comp t hη
    change HasDerivAt (fun s => v (normalizedTime τ s)) _ t at H
    convert H using 1
    rw [normalized_scale τ t hτ ht]
    field_simp

#print axioms normalized_tangent_metric
#print axioms shifted_mode_derivatives
end
end SAQG.Release.ConformalScalarKG
