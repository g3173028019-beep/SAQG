import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! §18 literal equal-displacement law, in the positive impedances of a single ordered pair.
The unique projected component is characterized by its orthogonal residual;
the two-dimensional component is not an added dynamical spectrum. -/
noncomputable section
namespace SAQG.Full.Dynamics

def fluxProjection (m n : ℝ) (z y : ℝ) : ℝ × ℝ :=
  let A := (Real.sqrt n*z+Real.sqrt m*y)/(m+n)
  (Real.sqrt n*A,Real.sqrt m*A)

private theorem dot_flux_axis_pos (m n : ℝ) (hm : 0<m) (hn : 0<n) :
    (Real.sqrt n)^2+(Real.sqrt m)^2=m+n := by
  rw [Real.sq_sqrt hn.le,Real.sq_sqrt hm.le,add_comm]

theorem fluxProjection_is_orthogonal (m n z y : ℝ) (hm : 0<m) (hn : 0<n) :
    let p := fluxProjection m n z y
    Real.sqrt m*p.1=Real.sqrt n*p.2 ∧
    (z-p.1)*Real.sqrt n+(y-p.2)*Real.sqrt m=0 := by
  intro p
  have hM : m+n ≠ 0 := (add_pos hm hn).ne'
  change _*(_*((_*z+_*y)/(m+n))) = _*(_*((_*z+_*y)/(m+n))) ∧ _
  constructor
  · ring
  · dsimp [p,fluxProjection]
    have h := dot_flux_axis_pos m n hm hn
    field_simp [hM]
    linear_combination -(Real.sqrt n*z+Real.sqrt m*y)*h

theorem fluxProjection_unique (m n z y x w : ℝ) (hm : 0<m) (hn : 0<n)
    (hC : Real.sqrt m*x=Real.sqrt n*w)
    (hO : (z-x)*Real.sqrt n+(y-w)*Real.sqrt m=0) :
    (x,w)=fluxProjection m n z y := by
  let p := fluxProjection m n z y
  obtain ⟨hPC,hPO⟩ := fluxProjection_is_orthogonal m n z y hm hn
  change Real.sqrt m*p.1=Real.sqrt n*p.2 at hPC
  change (z-p.1)*Real.sqrt n+(y-p.2)*Real.sqrt m=0 at hPO
  have hx : (m+n)*(x-p.1)=0 := by
    linear_combination -(Real.sqrt n)*(hO-hPO)+(Real.sqrt m)*(hC-hPC)
      -(x-p.1)*dot_flux_axis_pos m n hm hn
  have hw : (m+n)*(w-p.2)=0 := by
    linear_combination -(Real.sqrt m)*(hO-hPO)-(Real.sqrt n)*(hC-hPC)
      -(w-p.2)*dot_flux_axis_pos m n hm hn
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (add_pos hm hn).ne'))
    (sub_eq_zero.mp ((mul_eq_zero.mp hw).resolve_left (add_pos hm hn).ne'))

theorem fluxProjection_incident_work (m n z : ℝ) (hm : 0<m) (hn : 0<n) :
    let p := fluxProjection m n z 0
    p.1 = n*z/(m+n) ∧ p.1^2+p.2^2 = n*z^2/(m+n) := by
  intro p
  have hM : m+n ≠ 0 := (add_pos hm hn).ne'
  have hNs := Real.sq_sqrt hn.le
  have hMs := Real.sq_sqrt hm.le
  dsimp [p,fluxProjection]
  constructor
  · field_simp [hM]
    linear_combination z*hNs
  · field_simp [hM]
    linear_combination z^2*(m+n)*hNs+z^2*(Real.sqrt n)^2*(hMs+hNs)

theorem fluxReflection_conserves_works (m n z y : ℝ) (hm : 0<m) (hn : 0<n) :
    let p := fluxProjection m n z y
    (2*p.1-z)^2+(2*p.2-y)^2=z^2+y^2 := by
  intro p
  let A := (Real.sqrt n*z+Real.sqrt m*y)/(m+n)
  obtain ⟨_,hO⟩ := fluxProjection_is_orthogonal m n z y hm hn
  change (z-p.1)*Real.sqrt n+(y-p.2)*Real.sqrt m=0 at hO
  have hp₁ : p.1=Real.sqrt n*A := rfl
  have hp₂ : p.2=Real.sqrt m*A := rfl
  rw [hp₁,hp₂] at hO ⊢
  linear_combination -4*A*hO

#print axioms fluxProjection_is_orthogonal
#print axioms fluxProjection_unique
#print axioms fluxProjection_incident_work
#print axioms fluxReflection_conserves_works
end SAQG.Full.Dynamics
