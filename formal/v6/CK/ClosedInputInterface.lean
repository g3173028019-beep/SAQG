import CK.AutonomousInput
import CK.CommonUpperInput
/-! One exact gate from actual autonomous source functions and analytic
transport coefficients to the checked coupled formal majorant system. -/
namespace SAQG.Sections.Gravity.MaterialCK
open Filter
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 730000
variable {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ] [Nonempty κ]

theorem actual_coupled_analytic_source_extract_and_dominate
    {t i₀ : σ} (it : i₀≠t) (A : κ→((σ⊕κ)→ℝ)→ℝ)
    (B : κ→σ→κ→((σ⊕κ)→ℝ)→ℝ)
    (An : ∀ i,AnalyticAt ℝ (A i) 0)
    (Bn : ∀ i j k,AnalyticAt ℝ (B i j k) 0)
    (Ax : ∀ i x,A i (ignoreCoordinate (Sum.inl t) x)=A i x)
    (Bx : ∀ i j k x,B i j k (ignoreCoordinate (Sum.inl t) x)=B i j k x) :
    ∃ F : CoupledQuasilinearSeries σ κ,∃ C s : ℝ,0<C ∧ 0<s ∧
      (∀ i,(fun x=>A i (s•x)) =ᶠ[𝓝 0] (actualCoordinateMultilinearSeries (F.source i)).sum) ∧
      (∀ i j k,(fun x=>B i j k (s•x)) =ᶠ[𝓝 0] (actualCoordinateMultilinearSeries (F.coefficient i j k)).sum) ∧
      (∀ i d,|MvPowerSeries.coeff d (F.source i)|≤C) ∧
      (∀ i j k d,|MvPowerSeries.coeff d (F.coefficient i j k)|≤C) ∧
      (∀ i,CoeffMajorized (F.source i) ((ckCommonUpper t C).source i)) ∧
      (∀ i j k,CoeffMajorized (F.coefficient i j k) ((ckCommonUpper t C).coefficient i j k)) := by
  let ab : (κ⊕(κ×σ×κ))→((σ⊕κ)→ℝ)→ℝ := Sum.elim A (fun p=>B p.1 p.2.1 p.2.2)
  have abA (a : κ⊕(κ×σ×κ)) : AnalyticAt ℝ (ab a) 0 := by
    cases a with
    | inl j => exact An j
    | inr p => exact Bn p.1 p.2.1 p.2.2
  obtain ⟨P,C,s,C₀,S,U⟩:=normalize_actual_autonomous_family (Sum.inl t) ab abA
  let F : CoupledQuasilinearSeries σ κ := ⟨fun i=>P (Sum.inl i),fun i j k=>P (Sum.inr (i,j,k))⟩
  have E:=common_upper_consumes_normalized_autonomous_input it F C C₀.le
    (fun i=>(U (Sum.inl i)).2.1) (fun i j k=>(U (Sum.inr (i,j,k))).2.1)
    (fun i=>(U (Sum.inl i)).2.2) (fun i j k=>(U (Sum.inr (i,j,k))).2.2)
  refine ⟨F,C,s,C₀,S,?_,?_,(fun i=>(U (Sum.inl i)).2.1),(fun i j k=>(U (Sum.inr (i,j,k))).2.1),E.1,E.2⟩
  · intro i;have W:=(U (Sum.inl i)).1;change (fun x=>A i (ignoreCoordinate (Sum.inl t) (s•x))) =ᶠ[𝓝 0] _ at W
    simpa only [Ax] using W
  · intro i j k;have W:=(U (Sum.inr (i,j,k))).1
    change (fun x=>B i j k (ignoreCoordinate (Sum.inl t) (s•x))) =ᶠ[𝓝 0] _ at W
    simpa only [Bx] using W
#print axioms actual_coupled_analytic_source_extract_and_dominate
end
end SAQG.Sections.Gravity.MaterialCK
