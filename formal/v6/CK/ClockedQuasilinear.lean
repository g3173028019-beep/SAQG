import CK.QuasilinearLift
/-! Fully nonlinear CK is reduced to an autonomous *quasilinear* system
by adjoining the actual spatial differential and a coordinate clock.
No spatial derivative appears inside either analytic coefficient field. -/
namespace SAQG.AnalyticCK
open ContinuousLinearMap Filter Set
open scoped Topology
noncomputable section
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {X A : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
abbrev ClockState (X A : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup A] [NormedSpace ℝ A] :=
  ℝ×A×SX X A
abbrev ClockInput (X A : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup A] [NormedSpace ℝ A] :=
  TX X × ClockState X A

def clockedArg : ClockInput X A→L[ℝ]Lower X A where
  toFun q:=((q.2.1,q.1.2),q.2.2)
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

def baseTangent (s : ClockState X A) : X→L[ℝ]Lower X A :=
  (ContinuousLinearMap.inr ℝ ℝ X).prod (s.2.2.prod 0)
def gradInclusion : ClockState X A→L[ℝ]Lower X A where
  toFun y:=(0,0,y.2.2)
  map_add' _ _:=by simp
  map_smul' _ _:=by simp
def rateOut : SX X A→L[ℝ]ClockState X A :=
  (ContinuousLinearMap.inr ℝ ℝ (A×SX X A)).comp (ContinuousLinearMap.inr ℝ A (SX X A))
def qlSource (F : Lower X A→A) (q : ClockInput X A) : ClockState X A :=
  (1,F (clockedArg q),(fderiv ℝ F (clockedArg q)).comp (baseTangent q.2))
def qlCoefficient (F : Lower X A→A) (q : ClockInput X A) : (X→L[ℝ]ClockState X A)→L[ℝ]ClockState X A :=
  (ContinuousLinearMap.compL ℝ X (ClockState X A) A ((fderiv ℝ F (clockedArg q)).comp gradInclusion))
    |> (ContinuousLinearMap.compL ℝ (X→L[ℝ]ClockState X A) (SX X A) (ClockState X A) rateOut)

theorem ql_source_analytic (F : Lower X A→A) (q : ClockInput X A) (H : AnalyticAt ℝ F (clockedArg q)) :
    AnalyticAt ℝ (qlSource F) q := by
  let Wprojection : ClockInput X A→L[ℝ]SX X A :=
    (ContinuousLinearMap.snd ℝ A (SX X A)).comp
      ((ContinuousLinearMap.snd ℝ ℝ (A×SX X A)).comp (ContinuousLinearMap.snd ℝ (TX X) (ClockState X A)))
  let M : SX X A→L[ℝ](X→L[ℝ] Lower X A) :=
    (ContinuousLinearMap.compL ℝ X A (Lower X A)) (stateInclusion : A→L[ℝ]Lower X A)
  let N : X→L[ℝ]Lower X A := (ContinuousLinearMap.inr ℝ ℝ X).prod 0
  have E (s : ClockInput X A) : baseTangent s.2=M (Wprojection s)+N := by
    ext v <;> simp [Wprojection,M,N,baseTangent,stateInclusion]
  have B : AnalyticAt ℝ (fun s : ClockInput X A=>baseTangent s.2) q := by
    simp_rw [E]
    let L : ClockInput X A→L[ℝ](X→L[ℝ] Lower X A):=M.comp Wprojection
    have J : AnalyticAt ℝ (fun s : ClockInput X A=>L s) q :=
      ContinuousLinearMap.analyticAt (𝕜:=ℝ) (E:=ClockInput X A) (F:=X→L[ℝ]Lower X A) L q
    exact J.add analyticAt_const
  have D : AnalyticAt ℝ (fun s : ClockInput X A=>fderiv ℝ F (clockedArg s)) q :=
    H.fderiv.comp ((clockedArg (X:=X) (A:=A)).analyticAt q)
  have J : AnalyticAt ℝ (fun s : ClockInput X A=>F (clockedArg s)) q :=
    H.comp ((clockedArg (X:=X) (A:=A)).analyticAt q)
  let ML : (Lower X A→L[ℝ]A)→L[ℝ](X→L[ℝ]Lower X A)→L[ℝ]SX X A :=
    ContinuousLinearMap.compL ℝ X (Lower X A) A
  have K : AnalyticAt ℝ (fun s : ClockInput X A=>(fderiv ℝ F (clockedArg s)).comp (baseTangent s.2)) q := by
    change AnalyticAt ℝ (fun s : ClockInput X A=>ML (fderiv ℝ F (clockedArg s)) (baseTangent s.2)) q
    exact AnalyticAt.comp (f:=fun s : ClockInput X A=>(fderiv ℝ F (clockedArg s),baseTangent s.2))
      (g:=fun k : (Lower X A→L[ℝ]A)×(X→L[ℝ]Lower X A)=>ML k.1 k.2) (ContinuousLinearMap.analyticAt_bilinear (𝕜:=ℝ) (E:=Lower X A→L[ℝ]A)
        (F:=X→L[ℝ]Lower X A) (G:=SX X A) ML _) (D.prod B)
  exact analyticAt_const.prod (J.prod K)

theorem ql_coefficient_analytic (F : Lower X A→A) (q : ClockInput X A)
    (D : X→L[ℝ]ClockState X A) (H : AnalyticAt ℝ F (clockedArg q)) :
    AnalyticAt ℝ (fun s=>qlCoefficient F s D) q := by
  let K : (Lower X A→L[ℝ]A)→L[ℝ]SX X A :=
    (ContinuousLinearMap.compL ℝ X (Lower X A) A).flip (gradInclusion.comp D)
  have V : AnalyticAt ℝ (fun s : ClockInput X A=>fderiv ℝ F (clockedArg s)) q :=
    H.fderiv.comp ((clockedArg (X:=X) (A:=A)).analyticAt q)
  let L : (Lower X A→L[ℝ]A)→L[ℝ] ClockState X A := rateOut.comp K
  have P : AnalyticAt ℝ (fun a : Lower X A→L[ℝ]A=>L a) (fderiv ℝ F (clockedArg q)):=
    ContinuousLinearMap.analyticAt (𝕜:=ℝ) (E:=Lower X A→L[ℝ]A) (F:=ClockState X A) L _
  exact AnalyticAt.comp (f:=fun s : ClockInput X A=>fderiv ℝ F (clockedArg s)) (g:=fun a : Lower X A→L[ℝ]A=>L a) (x:=q) P V

theorem coefficients_ignore_evolution_variable (F : Lower X A→A) (t t' : ℝ) (x : X) (s : ClockState X A) :
    qlSource F ((t,x),s)=qlSource F ((t',x),s) ∧
    qlCoefficient F ((t,x),s)=qlCoefficient F ((t',x),s) := ⟨rfl,rfl⟩

def clockedField (τ : TX X→ℝ) (U : TX X→A) (W : TX X→SX X A) (z : TX X) : ClockState X A :=
  (τ z,U z,W z)

theorem actual_clocked_components (F : Lower X A→A) {τ : TX X→ℝ} {U : TX X→A} {W : TX X→SX X A}
    {q : TX X} (T : DifferentiableAt ℝ τ q) (U₀ : DifferentiableAt ℝ U q) (W₀ : DifferentiableAt ℝ W q)
    (E : timeDeriv (clockedField τ U W) q=
      qlSource F (q,clockedField τ U W q) +
        qlCoefficient F (q,clockedField τ U W q) (spaceDeriv (clockedField τ U W) q)) :
    timeDeriv τ q=1 ∧
      timeDeriv U q=F (packLower U W q |> fun s=>((τ q,s.1.2),s.2)) ∧
      timeDeriv W q=(fderiv ℝ F ((τ q,q.2),U q,W q)).comp
        ((ContinuousLinearMap.inr ℝ ℝ X).prod ((W q).prod (spaceDeriv W q))) := by
  let Z:=clockedField τ U W
  have D : fderiv ℝ Z q=(fderiv ℝ τ q).prod ((fderiv ℝ U q).prod (fderiv ℝ W q)) :=
    (T.hasFDerivAt.prodMk (U₀.hasFDerivAt.prodMk W₀.hasFDerivAt)).fderiv
  change fderiv ℝ Z q eₜ=qlSource F (q,Z q)+ qlCoefficient F (q,Z q) (spaceDeriv Z q) at E
  rw [D] at E
  have J₀ := congrArg Prod.fst E
  have J₁ := congrArg (fun q : ClockState X A=>q.2.1) E
  change timeDeriv τ q=1+0 at J₀
  change timeDeriv U q=F ((τ q,q.2),U q,W q)+0 at J₁
  refine ⟨by simpa only [add_zero] using J₀,by simpa only [add_zero,packLower] using J₁,?_⟩
  change (fderiv ℝ W q) eₜ=_
  have B:=congrArg (fun q : ClockState X A=>q.2.2) E
  rw [show spaceDeriv Z q=spaceLinear ((fderiv ℝ τ q).prod ((fderiv ℝ U q).prod (fderiv ℝ W q))) by unfold spaceDeriv;rw [D]] at B
  change fderiv ℝ W q eₜ =
    (fderiv ℝ F ((τ q,q.2),U q,W q)).comp (baseTangent (Z q)) +
    (qlCoefficient F (q,Z q) (spaceLinear ((fderiv ℝ τ q).prod ((fderiv ℝ U q).prod (fderiv ℝ W q))))).2.2 at B
  rw [B];ext v
  change (fderiv ℝ F ((τ q,q.2),U q,W q)) ((0,v),W q v,0)+
    (fderiv ℝ F ((τ q,q.2),U q,W q)) (0,0,spaceDeriv W q v)=_
  rw [←map_add]
  simp [Prod.add_def]

theorem original_nonlinear_from_autonomous_quasilinear (F : Lower X A→A)
    (τ : TX X→ℝ) (U : TX X→A) (W : TX X→SX X A) (x : X)
    (T : AnalyticAt ℝ τ (0,x)) (U₀ : AnalyticAt ℝ U (0,x)) (W₀ : AnalyticAt ℝ W (0,x))
    (F₀ : AnalyticAt ℝ F (packLower U W (0,x)))
    (Q : ∀ᶠ q in 𝓝 ((0:ℝ),x),timeDeriv (clockedField τ U W) q=
      qlSource F (q,clockedField τ U W q) +
        qlCoefficient F (q,clockedField τ U W q) (spaceDeriv (clockedField τ U W) q))
    (T₀ : (fun y=>τ (0,y)) =ᶠ[𝓝 x] fun _=>0)
    (D : (fun y=>W (0,y)) =ᶠ[𝓝 x] fun y=>spaceDeriv U (0,y)) :
    (τ =ᶠ[𝓝 ((0:ℝ),x)] Prod.fst) ∧ (W =ᶠ[𝓝 ((0:ℝ),x)] spaceDeriv U) ∧
    timeDeriv U =ᶠ[𝓝 ((0:ℝ),x)] F ∘ state U := by
  have K : ∀ᶠ q in 𝓝 ((0:ℝ),x), timeDeriv τ q=1 ∧
      timeDeriv U q=F ((τ q,q.2),U q,W q) ∧
      timeDeriv W q=(fderiv ℝ F ((τ q,q.2),U q,W q)).comp
        ((ContinuousLinearMap.inr ℝ ℝ X).prod ((W q).prod (spaceDeriv W q))) := by
    filter_upwards [T.eventually_analyticAt,U₀.eventually_analyticAt,W₀.eventually_analyticAt,Q] with z t u w e
    exact actual_clocked_components F t.differentiableAt u.differentiableAt w.differentiableAt e
  have J := autonomous_clock_recovers_coordinate τ x T (K.mono fun _ h=>h.1) T₀
  have V : ∀ᶠ q in 𝓝 ((0:ℝ),x), timeDeriv U q=F (packLower U W q) ∧
    timeDeriv W q=prolongedRight F U W q := by
    filter_upwards [K,J] with q k j;simpa [packLower,prolongedRight,j,Prod.eta] using k.2
  exact ⟨J,enlarged_spatial_jet_recovers_full_nonlinear F U W x U₀ W₀ F₀ (V.mono fun _ h=>h.1) (V.mono fun _ h=>h.2) D⟩
#print axioms ql_source_analytic
#print axioms ql_coefficient_analytic
#print axioms coefficients_ignore_evolution_variable
#print axioms actual_clocked_components
#print axioms original_nonlinear_from_autonomous_quasilinear
end
end SAQG.AnalyticCK
