import CK.CoordinateRecovery
/-! Exact adapter from the autonomous finite-coordinate real solver to
the analytic Banach state equations and then to the original fully
nonlinear CK equation with its actual nonzero initial germ. -/
namespace SAQG.AnalyticCK
open Finset Filter Set ContinuousLinearMap
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {ρ κ X A : Type*} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]

private theorem sum_some_only (f : Option ρ→ℝ) :
    (∑ i ∈ (Finset.univ : Finset (Option ρ)).erase none, f i)=∑ i : ρ,f (some i) := by
  have E := Finset.sum_erase_add (s:=(Finset.univ : Finset (Option ρ))) f (Finset.mem_univ none)
  rw [Fintype.sum_option] at E
  linarith

theorem read_translated_input_actual (ex : (ρ→ℝ)≃L[ℝ]X) (ey : (κ→ℝ)≃L[ℝ]ClockState X A) (x : X)
    (V : κ→NativeCoord ρ→ℝ) (q : TX X) :
    translatedArg ex ey x (Sum.elim (centerAxis ex x q) (fun j=>V j (centerAxis ex x q)))=(q,chartHistory ex ey x V q) := by
  apply Prod.ext
  · change decodeAxis ex (centerAxis ex x q)+(0,x)=q
    unfold centerAxis;rw [ContinuousLinearEquiv.apply_symm_apply,sub_add_cancel]
  · change ey (fun j=>V j (centerAxis ex x q))+0=_
    rw [add_zero];rfl

theorem Cartesian_shifted_equation_to_Banach
    (ex : (ρ→ℝ)≃L[ℝ]X) (ey : (κ→ℝ)≃L[ℝ]ClockState X A) (x : X)
    (F : Lower X A→A) (a : X→A) (V : κ→NativeCoord ρ→ℝ) (q : TX X)
    (H : ∀ j,AnalyticAt ℝ (V j) (centerAxis ex x q))
    (P : let v:=centerAxis ex x q;let inp:=Sum.elim v (fun j=>V j v)
      ∀ α, HasDerivAt (fun z=>V α (Function.update v none z))
        (chartSource ex ey x F a α inp + ∑ j∈(Finset.univ : Finset (Option ρ)).erase none,∑ β : κ,
          chartCoeff ex ey x F a α j β inp*curveSlope V v j β) (v none)) :
    timeDeriv (chartHistory ex ey x V) q =
      shiftedSource F a (q,chartHistory ex ey x V q) +
        shiftedCoeff F a (q,chartHistory ex ey x V q) (spaceDeriv (chartHistory ex ey x V) q) := by
  let v:=centerAxis ex x q
  let Y:=chartHistory ex ey x V q
  let inp:=Sum.elim v (fun j=>V j v)
  have Ar : translatedArg ex ey x inp=(q,Y):=read_translated_input_actual ex ey x V q
  rw [chart_history_time_derivative ex ey x V H,chart_history_full_spatial_derivative ex ey x V H]
  apply ey.symm.injective;funext α
  rw [ContinuousLinearEquiv.symm_apply_apply]
  have E := (P α).deriv
  change curveSlope V v none α =
    chartSource ex ey x F a α inp + ∑ j∈(Finset.univ :Finset (Option ρ)).erase none,∑ β : κ,
      chartCoeff ex ey x F a α j β inp*curveSlope V v j β at E
  rw [E,sum_some_only]
  simp only [chartSource,chartCoeff,Ar,map_add,map_sum,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Finset.sum_apply]
  congr 1
  apply Finset.sum_congr rfl;intro j _
  apply Finset.sum_congr rfl;intro β _
  exact mul_comm _ _

theorem original_fully_nonlinear_from_Cartesian_autonomous_existence
    (ex : (ρ→ℝ)≃L[ℝ]X) (ey : (κ→ℝ)≃L[ℝ]ClockState X A) (x : X)
    (F : Lower X A→A) (a : X→A) (A₀ : AnalyticAt ℝ a x)
    (F₀ : AnalyticAt ℝ F ((0,x),a x,fderiv ℝ a x))
    (V : κ→NativeCoord ρ→ℝ) (An : ∀ j,AnalyticAt ℝ (V j) 0)
    (V₀ : ∀ j v,v none=0→V j v=0)
    (P : ∀ᶠ v : NativeCoord ρ in 𝓝 0,
      let inp:=Sum.elim v (fun j=>V j v)
      ∀ α, HasDerivAt (fun z=>V α (Function.update v none z))
        (chartSource ex ey x F a α inp + ∑ j∈(Finset.univ : Finset (Option ρ)).erase none,∑ β : κ,
          chartCoeff ex ey x F a α j β inp*curveSlope V v j β) (v none)) :
    ∃ U : TX X→A,AnalyticAt ℝ U (0,x) ∧
      ((fun y=>U (0,y)) =ᶠ[𝓝 x] a) ∧ timeDeriv U =ᶠ[𝓝 ((0:ℝ),x)] F ∘ state U := by
  let Z:=chartHistory ex ey x V
  have T : Tendsto (centerAxis ex x) (𝓝 ((0:ℝ),x)) (𝓝 (0:NativeCoord ρ)) := by
    have C : Continuous (centerAxis ex x) :=
      (decodeAxis ex).symm.continuous.comp (continuous_id.sub continuous_const)
    simpa only [center_axis_zero] using (C.continuousAt (x:=((0:ℝ),x))).tendsto
  have B : ∀ᶠ v : NativeCoord ρ in 𝓝 0,∀ j,AnalyticAt ℝ (V j) v :=
    Filter.eventually_all.mpr (fun j=>(An j).eventually_analyticAt)
  have W : ∀ᶠ q : TX X in 𝓝 ((0:ℝ),x), timeDeriv Z q=shiftedSource F a (q,Z q)+
      shiftedCoeff F a (q,Z q) (spaceDeriv Z q) := by
    filter_upwards [T.eventually B,T.eventually P] with q h eq
    exact Cartesian_shifted_equation_to_Banach ex ey x F a V q h eq
  have U : AnalyticAt ℝ Z (0,x) := chart_history_analytic ex ey x V (fun j=>by simpa only [center_axis_zero] using An j)
  have C : (fun y=>Z (0,y)) =ᶠ[𝓝 x] fun _=>0 := by
    apply Filter.Eventually.of_forall;intro y
    have E : (fun j=>V j (centerAxis ex x (0,y)))=0 :=
      funext (fun j=>V₀ j _ (center_axis_reads_time ex x (0,y)))
    change ey (fun j=>V j (centerAxis ex x (0,y)))=0;rw [E,map_zero]
  exact nonlinear_solution_from_shifted_history F a Z x A₀ U F₀ W C
#print axioms read_translated_input_actual
#print axioms Cartesian_shifted_equation_to_Banach
#print axioms original_fully_nonlinear_from_Cartesian_autonomous_existence
end
end SAQG.AnalyticCK
