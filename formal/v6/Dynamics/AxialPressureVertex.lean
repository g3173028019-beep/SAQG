import Dynamics.OrderedUnequalSpinTrace
import Dynamics.PressureLineMoments

/-! §24 physical pressure trace at zero total axial momentum. The scalar
two identical quanta use the normalized symmetrized final state; the
single nonchiral Majorana counts half the Dirac scalar trace. -/
noncomputable section
namespace SAQG.Full.Dynamics.AxialWindow
open PressureLineMoments Matrix

def axialDiracScalarTrace (E k m : ℝ) :=
  (Matrix.trace ((shearDiracSlash E k+(m:ℂ) • (1:Matrix (Fin 2) (Fin 2) ℂ))*
    (shearDiracSlash E (-k)-(m:ℂ) • (1:Matrix (Fin 2) (Fin 2) ℂ)))).re

theorem axialDiracScalarTrace_rest (E k m : ℝ) (h : E^2-k^2=m^2) :
    axialDiracScalarTrace E k m=(2*E)^2-4*m^2 := by
  unfold axialDiracScalarTrace
  simp [Matrix.trace,Fin.sum_univ_two,Matrix.mul_apply,shearDiracSlash,
    Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,Complex.mul_re,
    Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
  nlinarith

theorem actual_aligned_scalar_cut (m s : ℝ) :
    (Real.sqrt 2*m^2)^2/(s*speed (m^2) s)=scalarCut (m^2) s := by
  rw [mul_pow,Real.sq_sqrt (by norm_num)]
  rfl

theorem actual_aligned_majorana_cut (E k m : ℝ) (h : E^2-k^2=m^2)
    (hCut : 4*m^2<(2*E)^2) :
    (m^2*axialDiracScalarTrace E k m/2)/((2*E)^2*speed (m^2) ((2*E)^2))=
      majoranaCut (m^2) ((2*E)^2) := by
  let s := (2*E)^2
  have hS : 0<s := (sq_nonneg m |> mul_nonneg (by norm_num : (0:ℝ)≤4)).trans_lt hCut
  have hV : 0<speed (m^2) s := Real.sqrt_pos.2
    (sub_pos.mpr ((div_lt_one hS).2 hCut))
  have H : s*(speed (m^2) s)^2=s-4*m^2 := by
    unfold speed
    rw [Real.sq_sqrt (sub_nonneg.mpr ((div_le_one hS).2 hCut.le))]
    field_simp [hS.ne']
  rw [axialDiracScalarTrace_rest E k m h]
  change (m^2*(s-4*m^2)/2)/(s*speed (m^2) s)=_
  rw [← H]
  unfold majoranaCut
  change (m^2*(s*speed (m^2) s^2)/2)/(s*speed (m^2) s)=m^2*speed (m^2) s/2
  field_simp [hS.ne',hV.ne']

#print axioms axialDiracScalarTrace_rest
#print axioms actual_aligned_scalar_cut
#print axioms actual_aligned_majorana_cut
end SAQG.Full.Dynamics.AxialWindow
