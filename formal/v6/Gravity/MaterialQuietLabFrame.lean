import Gravity.MaterialMovingGram

/-! §9 actual quiet offset frame: the five laboratory columns are
differentiated from the original boosted arc/polar forward field. -/

open Matrix Set Filter
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
noncomputable section
set_option maxHeartbeats 620000

def offsetDirection (v : FieldOffsets) : MovingInput := (0,v)

def quietOffsets (q : Spacetime) (v : FieldOffsets) (t : ℝ) : MovingInput := (q,t • v)

theorem quietOffsets_derivative (q : Spacetime) (v : FieldOffsets) :
    HasDerivAt (quietOffsets q v) (offsetDirection v) 0 := by
  have h := ((hasDerivAt_id (0:ℝ)).smul_const (offsetDirection v)).const_add ((q,0):MovingInput)
  have e : (fun t : ℝ => ((q,0):MovingInput)+id t • offsetDirection v)=quietOffsets q v := by
    funext t
    simp [offsetDirection,quietOffsets]
  rw [e] at h
  simpa only [one_smul] using h

def quietLaboratoryRate (p : ChartParameters) (q : Spacetime) (v : FieldOffsets) : Laboratory :=
  let ell := arcSource p (q,0)
  let y := cy (q,0)
  let Bq := B p.S0 p.d (cx (q,0))
  ![v 0,
    Real.cos ell*v 2-Real.sin ell*v 1,
    Real.sin ell*v 2+Real.cos ell*v 1,
    Real.cos y*v 3-Bq*Real.sin y*v 4,
    Real.sin y*v 3+Bq*Real.cos y*v 4]

theorem actual_laboratory_offset_rate (p : ChartParameters) (q : Spacetime) (v : FieldOffsets)
    (i : Fin 5) : HasDerivAt (fun t => movingLaboratory p (quietOffsets q v t) i)
      (quietLaboratoryRate p q v i) 0 := by
  let ell := arcSource p (q,0)
  let y := cy (q,0)
  let Bq := B p.S0 p.d (cx (q,0))
  have h (a b : ℝ) : HasDerivAt (fun t : ℝ => a+t*b) b 0 := by
    simpa only [id_eq,mul_one,one_mul] using (((hasDerivAt_id (0:ℝ)).mul_const b).const_add a)
  have hR := h 1 (v 2)
  have hℓ := h ell (v 1)
  have hr := h Bq (v 3)
  have hφ := h y (v 4)
  fin_cases i
  · exact h (tSource p (q,0)) (v 0)
  · have H := hR.fun_mul hℓ.cos
    simp only [zero_mul,add_zero] at H
    change HasDerivAt (fun t : ℝ => (1+t*v 2)*Real.cos (ell+t*v 1))
      (v 2*Real.cos ell+1*(-Real.sin ell*v 1)) 0 at H
    change HasDerivAt (fun t : ℝ => (1+t*v 2)*Real.cos (ell+t*v 1))
      (Real.cos ell*v 2-Real.sin ell*v 1) 0
    convert H using 1
    ring
  · have H := (hR.fun_mul hℓ.sin).const_add 2
    simp only [zero_mul,add_zero] at H
    change HasDerivAt (fun t : ℝ => 2+(1+t*v 2)*Real.sin (ell+t*v 1))
      (v 2*Real.sin ell+1*(Real.cos ell*v 1)) 0 at H
    change HasDerivAt (fun t : ℝ => 2+(1+t*v 2)*Real.sin (ell+t*v 1))
      (Real.sin ell*v 2+Real.cos ell*v 1) 0
    convert H using 1
    ring
  · have H := hr.fun_mul hφ.cos
    simp only [zero_mul,add_zero] at H
    change HasDerivAt (fun t : ℝ => (Bq+t*v 3)*Real.cos (y+t*v 4))
      (v 3*Real.cos y+Bq*(-Real.sin y*v 4)) 0 at H
    change HasDerivAt (fun t : ℝ => (Bq+t*v 3)*Real.cos (y+t*v 4))
      (Real.cos y*v 3-Bq*Real.sin y*v 4) 0
    convert H using 1
    ring
  · have H := hr.fun_mul hφ.sin
    simp only [zero_mul,add_zero] at H
    change HasDerivAt (fun t : ℝ => (Bq+t*v 3)*Real.sin (y+t*v 4))
      (v 3*Real.sin y+Bq*(Real.cos y*v 4)) 0 at H
    change HasDerivAt (fun t : ℝ => (Bq+t*v 3)*Real.sin (y+t*v 4))
      (Real.sin y*v 3+Bq*Real.cos y*v 4) 0
    convert H using 1
    ring

theorem actual_quiet_lab_offset_tangent (p : ChartParameters) (q : Spacetime) (v : FieldOffsets)
    (h : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (q,0)) :
    (targetVelocity (movingLaboratory p) (movingU p) (movingInv p)
      (offsetDirection v) (q,0)).1=quietLaboratoryRate p q v := by
  funext i
  have hD := (h.lab i).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (quietOffsets_derivative q v) (by simp [quietOffsets])
  exact hD.unique (actual_laboratory_offset_rate p q v i)

theorem quiet_lab_offset_pair (p : ChartParameters) (q : Spacetime) (v w : FieldOffsets) :
    laboratoryPair (quietLaboratoryRate p q v) (quietLaboratoryRate p q w)=
      -(v 0*w 0)+v 1*w 1+v 2*w 2+v 3*w 3+
        (B p.S0 p.d (cx (q,0)))^2*(v 4*w 4) := by
  unfold laboratoryPair quietLaboratoryRate
  let a := arcSource p (q,0)
  let b := cy (q,0)
  let r := B p.S0 p.d (cx (q,0))
  change -(v 0*w 0)+(Real.cos a*v 2-Real.sin a*v 1)*(Real.cos a*w 2-Real.sin a*w 1)+
    (Real.sin a*v 2+Real.cos a*v 1)*(Real.sin a*w 2+Real.cos a*w 1)+
    (Real.cos b*v 3-r*Real.sin b*v 4)*(Real.cos b*w 3-r*Real.sin b*w 4)+
    (Real.sin b*v 3+r*Real.cos b*v 4)*(Real.sin b*w 3+r*Real.cos b*w 4)=
      -(v 0*w 0)+v 1*w 1+v 2*w 2+v 3*w 3+r^2*(v 4*w 4)
  linear_combination (v 1*w 1+v 2*w 2)*Real.sin_sq_add_cos_sq a+
    (v 3*w 3+r^2*(v 4*w 4))*Real.sin_sq_add_cos_sq b

#print axioms actual_laboratory_offset_rate
#print axioms actual_quiet_lab_offset_tangent
#print axioms quiet_lab_offset_pair

end
end SAQG.Sections.Gravity.MaterialGramConnection

