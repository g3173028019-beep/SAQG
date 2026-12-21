import CK.ClockedQuasilinear
/-! Nonzero analytic Cauchy data are not an extra assumption in the
zero-initial-data formal solver. Subtract the exact initial state,
including its actual transverse derivative, then add back. -/
namespace SAQG.AnalyticCK
open ContinuousLinearMap Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 750000
set_option linter.unusedSectionVars false
variable {X A : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]

def initialLift (a : X→A) (x : X) : ClockState X A := (0,a x,fderiv ℝ a x)

theorem initial_lift_analytic {a : X→A} {x : X} (A₀ : AnalyticAt ℝ a x) :
    AnalyticAt ℝ (initialLift a) x :=
  analyticAt_const.prod (A₀.prod A₀.fderiv)

def shiftArg (a : X→A) (q : ClockInput X A) : ClockInput X A :=
  (q.1,q.2+initialLift a q.1.2)
def shiftedSource (F : Lower X A→A) (a : X→A) (q : ClockInput X A) : ClockState X A :=
  qlSource F (shiftArg a q)+qlCoefficient F (shiftArg a q) (fderiv ℝ (initialLift a) q.1.2)
def shiftedCoeff (F : Lower X A→A) (a : X→A) (q : ClockInput X A) :
    (X→L[ℝ]ClockState X A)→L[ℝ]ClockState X A :=
  qlCoefficient F (shiftArg a q)
def restoreInitial (a : X→A) (Z : TX X→ClockState X A) (q : TX X) :=
  Z q+initialLift a q.2

theorem shift_arg_analytic (a : X→A) (q : ClockInput X A) (H : AnalyticAt ℝ a q.1.2) :
    AnalyticAt ℝ (shiftArg a) q := by
  have Q : AnalyticAt ℝ (fun s : ClockInput X A=>s.1.2) q :=
    ((ContinuousLinearMap.snd ℝ ℝ X).comp (ContinuousLinearMap.fst ℝ (TX X) (ClockState X A))).analyticAt q
  have J := AnalyticAt.comp (f:=fun s : ClockInput X A=>s.1.2) (g:=initialLift a) (x:=q) (initial_lift_analytic H) Q
  exact analyticAt_fst.prod (analyticAt_snd.add J)

theorem analytic_clocked_coefficient_applied {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Lower X A→A) {g : E→ClockInput X A} {D : E→(X→L[ℝ] ClockState X A)} {q : E}
    (F₀ : AnalyticAt ℝ F (clockedArg (g q))) (G : AnalyticAt ℝ g q) (H : AnalyticAt ℝ D q) :
    AnalyticAt ℝ (fun s=>qlCoefficient F (g s) (D s)) q := by
  let K : (Lower X A→L[ℝ]A)→L[ℝ](ClockState X A→L[ℝ]A) :=
    (ContinuousLinearMap.compL ℝ (ClockState X A) (Lower X A) A).flip gradInclusion
  let B : (ClockState X A→L[ℝ]A)→L[ℝ](X→L[ℝ]ClockState X A)→L[ℝ]SX X A :=
    ContinuousLinearMap.compL ℝ X (ClockState X A) A
  have V' : AnalyticAt ℝ (fun s : E=>clockedArg (g s)) q :=
    ((clockedArg (X:=X) (A:=A)).analyticAt (g q)).comp G
  have V : AnalyticAt ℝ (fun s=>fderiv ℝ F (clockedArg (g s))) q :=
    AnalyticAt.comp (f:=fun s : E=>clockedArg (g s)) (g:=fderiv ℝ F) (x:=q) F₀.fderiv V' 
  have K₀ : AnalyticAt ℝ (fun s=>K (fderiv ℝ F (clockedArg (g s)))) q :=
    AnalyticAt.comp (f:=fun s=>fderiv ℝ F (clockedArg (g s))) (g:=fun a=>K a)
      (ContinuousLinearMap.analyticAt (𝕜:=ℝ) (E:=Lower X A→L[ℝ]A) (F:=ClockState X A→L[ℝ]A) K _) V
  have Z : AnalyticAt ℝ (fun s=>B (K (fderiv ℝ F (clockedArg (g s)))) (D s)) q :=
    AnalyticAt.comp (f:=fun s=>(K (fderiv ℝ F (clockedArg (g s))),D s))
      (g:=fun z => B z.1 z.2)
      (ContinuousLinearMap.analyticAt_bilinear (𝕜:=ℝ) (E:=ClockState X A→L[ℝ]A)
        (F:=X→L[ℝ]ClockState X A) (G:=SX X A) B _) (K₀.prod H)
  exact AnalyticAt.comp (f:=fun s=>B (K (fderiv ℝ F (clockedArg (g s)))) (D s))
    (g:=⇑(rateOut (X:=X) (A:=A))) (ContinuousLinearMap.analyticAt (𝕜:=ℝ) (E:=SX X A) (F:=ClockState X A) rateOut _) Z

theorem shifted_source_and_coeff_analytic (F : Lower X A→A) (a : X→A) (q : ClockInput X A)
    (A₀ : AnalyticAt ℝ a q.1.2) (F₀ : AnalyticAt ℝ F (clockedArg (shiftArg a q))) :
    AnalyticAt ℝ (shiftedSource F a) q ∧
      ∀ D : X→L[ℝ]ClockState X A,AnalyticAt ℝ (fun s=>shiftedCoeff F a s D) q := by
  have S:=shift_arg_analytic a q A₀
  have J : AnalyticAt ℝ (fun s : ClockInput X A=>fderiv ℝ (initialLift a) s.1.2) q :=
    AnalyticAt.comp (f:=fun s : ClockInput X A=>s.1.2) (g:=fderiv ℝ (initialLift a)) (x:=q)
      ((initial_lift_analytic A₀).fderiv)
      (((ContinuousLinearMap.snd ℝ ℝ X).comp (ContinuousLinearMap.fst ℝ (TX X) (ClockState X A))).analyticAt q)
  exact ⟨((ql_source_analytic F _ F₀).comp S).add (analytic_clocked_coefficient_applied F F₀ S J),
    fun D=>analytic_clocked_coefficient_applied F F₀ S (analyticAt_const (v:=D))⟩

theorem shifted_coeff_ignore_time (F : Lower X A→A) (a : X→A) (s : ClockState X A)
    (t t' : ℝ) (x : X) :
    shiftedSource F a ((t,x),s)=shiftedSource F a ((t',x),s) ∧
    shiftedCoeff F a ((t,x),s)=shiftedCoeff F a ((t',x),s) := ⟨rfl,rfl⟩

theorem restore_initial_actual_derivatives (a : X→A) (Z : TX X→ClockState X A) (q : TX X)
    (A₀ : AnalyticAt ℝ a q.2) (Z₀ : DifferentiableAt ℝ Z q) :
    timeDeriv (restoreInitial a Z) q=timeDeriv Z q ∧
      spaceDeriv (restoreInitial a Z) q=spaceDeriv Z q+fderiv ℝ (initialLift a) q.2 := by
  have H : fderiv ℝ (restoreInitial a Z) q=fderiv ℝ Z q+
      (fderiv ℝ (initialLift a) q.2).comp (ContinuousLinearMap.snd ℝ ℝ X) :=
    (Z₀.hasFDerivAt.add ((initial_lift_analytic A₀).differentiableAt.hasFDerivAt.comp q
      (ContinuousLinearMap.snd ℝ ℝ X).hasFDerivAt)).fderiv
  constructor
  · unfold timeDeriv;rw [H]
    change fderiv ℝ Z q eₜ+fderiv ℝ (initialLift a) q.2 0=fderiv ℝ Z q eₜ
    rw [map_zero,add_zero]
  · unfold spaceDeriv;rw [H,map_add];rfl

theorem real_full_initial_surface_space_jet {U : TX X→A} {x : X} (A₀ : AnalyticAt ℝ U (0,x)) :
    spaceDeriv U (0,x)=fderiv ℝ (fun y=>U (0,y)) x := by
  exact jet_space_cut 0 A₀

/-- Native input may be any analytic initial germ, not just zero. Given a
checked solution of the explicitly re-centered autonomous quasilinear
system, this recovers the original fully nonlinear equation and data. -/
theorem nonlinear_solution_from_shifted_history (F : Lower X A→A) (a : X→A)
    (Z : TX X→ClockState X A) (x : X) (A₀ : AnalyticAt ℝ a x) (Z₀ : AnalyticAt ℝ Z (0,x))
    (F₀ : AnalyticAt ℝ F ((0,x),a x,fderiv ℝ a x))
    (Q : ∀ᶠ q in 𝓝 ((0:ℝ),x),timeDeriv Z q=shiftedSource F a (q,Z q)+
        shiftedCoeff F a (q,Z q) (spaceDeriv Z q))
    (D : (fun y=>Z (0,y)) =ᶠ[𝓝 x] fun _=>0) :
    ∃ U : TX X→A,AnalyticAt ℝ U (0,x) ∧
      ((fun y=>U (0,y)) =ᶠ[𝓝 x] a) ∧
      timeDeriv U =ᶠ[𝓝 ((0:ℝ),x)] F ∘ state U := by
  let Y := restoreInitial a Z
  let τ := fun q=> (Y q).1
  let U := fun q=> (Y q).2.1
  let W := fun q=> (Y q).2.2
  have I₀ : AnalyticAt ℝ (fun q : TX X=>initialLift a q.2) (0,x) :=
    AnalyticAt.comp (f:=fun q : TX X=>q.2) (g:=initialLift a) (x:=((0:ℝ),x))
      (initial_lift_analytic A₀) analyticAt_snd
  have Y₀ : AnalyticAt ℝ Y (0,x) := Z₀.add I₀
  let ty : ClockState X A→L[ℝ]ℝ:=ContinuousLinearMap.fst ℝ _ _
  let uy : ClockState X A→L[ℝ]A:=(ContinuousLinearMap.fst ℝ A (SX X A)).comp
    (ContinuousLinearMap.snd ℝ ℝ (A×SX X A))
  let wy : ClockState X A→L[ℝ]SX X A:=(ContinuousLinearMap.snd ℝ A (SX X A)).comp
    (ContinuousLinearMap.snd ℝ ℝ (A×SX X A))
  have T : AnalyticAt ℝ τ (0,x) := (ty.analyticAt _).comp Y₀
  have A₁ : AnalyticAt ℝ U (0,x) := (uy.analyticAt _).comp Y₀
  have W₀ : AnalyticAt ℝ W (0,x) := (wy.analyticAt _).comp Y₀
  have C (q : TX X) : clockedField τ U W q=Y q := rfl
  have C' : clockedField τ U W=Y:=funext C
  have IN : (fun y=>Y (0,y)) =ᶠ[𝓝 x] initialLift a := by
    filter_upwards [D] with y h
    change Z (0,y)+initialLift a y=_
    rw [h,zero_add]
  have Eτ : (fun y=>τ (0,y)) =ᶠ[𝓝 x] fun _=>0 := IN.mono (fun _ h=>congrArg Prod.fst h)
  have EU : (fun y=>U (0,y)) =ᶠ[𝓝 x] a := IN.mono (fun _ h=>congrArg (fun s : ClockState X A=>s.2.1) h)
  have EW : (fun y=>W (0,y)) =ᶠ[𝓝 x] fun y=>fderiv ℝ a y :=
    IN.mono (fun _ h=>congrArg (fun s : ClockState X A=>s.2.2) h)
  have N : (fun y=>W (0,y)) =ᶠ[𝓝 x] fun y=>spaceDeriv U (0,y) := by
    filter_upwards [EW,EU.eventually_nhds, (continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually A₁.eventually_analyticAt] with y w u h
    change AnalyticAt ℝ U (0,y) at h
    change (fun z=>U (0,z)) =ᶠ[𝓝 y] a at u
    rw [w,real_full_initial_surface_space_jet h,u.fderiv_eq]
  have F₁ : AnalyticAt ℝ F (packLower U W (0,x)) := by
    unfold packLower;rw [EU.eq_of_nhds,EW.eq_of_nhds];exact F₀
  have M : ∀ᶠ q in 𝓝 ((0:ℝ),x),timeDeriv (clockedField τ U W) q=
    qlSource F (q,clockedField τ U W q)+
        qlCoefficient F (q,clockedField τ U W q) (spaceDeriv (clockedField τ U W) q) := by
    filter_upwards [Q,Z₀.eventually_analyticAt,continuous_snd.continuousAt.tendsto.eventually A₀.eventually_analyticAt]
      with q e z h
    rw [C', (restore_initial_actual_derivatives a Z q h z.differentiableAt).1,
      (restore_initial_actual_derivatives a Z q h z.differentiableAt).2,e]
    unfold shiftedSource shiftedCoeff shiftArg
    change _=qlSource F (q,Z q+initialLift a q.2)+qlCoefficient F (q,Z q+initialLift a q.2) _
    rw [map_add];abel
  exact ⟨U,A₁,EU,(original_nonlinear_from_autonomous_quasilinear F τ U W x T A₁ W₀ F₁ M Eτ N).2.2⟩
#print axioms shifted_source_and_coeff_analytic
#print axioms initial_lift_analytic
#print axioms restore_initial_actual_derivatives
#print axioms nonlinear_solution_from_shifted_history
end
end SAQG.AnalyticCK
