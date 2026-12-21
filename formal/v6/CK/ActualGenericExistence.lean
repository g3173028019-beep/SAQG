import CK.CoordinateExistenceBridge
import Gravity.MaterialCKAutonomousClassical
/-! Actual finite-dimensional real analytic Cauchy–Kowalevski existence
for a fully nonlinear first-order system with a general analytic Cauchy
germ. No solver or derivative-compatibility premise is assumed. -/
namespace SAQG.AnalyticCK
open scoped Topology
open Filter
noncomputable section
set_option maxHeartbeats 1100000

theorem actual_fully_nonlinear_CK_local_existence
    {X A : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Nontrivial X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [FiniteDimensional ℝ (ClockState X A)]
    (F : Lower X A→A) (a : X→A) (x : X)
    (H : AnalyticAt ℝ a x)
    (N : AnalyticAt ℝ F ((0,x),a x,fderiv ℝ a x)) :
    ∃ U : TX X→A, AnalyticAt ℝ U (0,x) ∧
      ((fun y=>U (0,y)) =ᶠ[𝓝 x] a) ∧ timeDeriv U =ᶠ[𝓝 ((0:ℝ),x)] F ∘ state U := by
  classical
  let ρ:=Fin (Module.finrank ℝ X)
  let κ:=Fin (Module.finrank ℝ (ClockState X A))
  let ex : (ρ→ℝ)≃L[ℝ]X:=(Module.finBasis ℝ X).equivFunL.symm
  let ey : (κ→ℝ)≃L[ℝ]ClockState X A:=(Module.finBasis ℝ (ClockState X A)).equivFunL.symm
  let i : ρ:=⟨0,Module.finrank_pos⟩
  letI : Nonempty κ:=⟨⟨0,Module.finrank_pos⟩⟩
  obtain ⟨SA,BA⟩:=chart_input_analytic ex ey x F a H N
  obtain ⟨SI,BI⟩:=chart_input_ignores_normal ex ey x F a
  obtain ⟨V,VA,V₀,VP⟩:=
    SAQG.Sections.Gravity.MaterialCK.actual_autonomous_coupled_classical_solution
      (t:=none) (i₀:=some i) (by simp) (chartSource ex ey x F a) (chartCoeff ex ey x F a) SA BA SI BI
  exact original_fully_nonlinear_from_Cartesian_autonomous_existence ex ey x F a H N V VA V₀ VP

#print axioms actual_fully_nonlinear_CK_local_existence
end
end SAQG.AnalyticCK
