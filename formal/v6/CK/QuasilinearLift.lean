import CK.Uniqueness
/-! First-order analytic nonlinear CK through a genuine quasilinear
prolongation. D_xU and the internal clock are solved variables, and
their compatibility is proved, not inserted as an existence premise. -/
namespace SAQG.AnalyticCK
open ContinuousLinearMap Set Filter
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
variable {X A : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
abbrev SX (X A : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup A] [NormedSpace ℝ A] := X→L[ℝ]A
abbrev Lower (X A : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup A] [NormedSpace ℝ A] :=
  TX X × A × SX X A

def packLower (U : TX X→A) (W : TX X→SX X A) (z : TX X) : Lower X A :=
  (z,U z,W z)
def stateInclusion : A→L[ℝ]Lower X A :=
  (ContinuousLinearMap.inr ℝ (TX X) (A×SX X A)).comp (ContinuousLinearMap.inl ℝ A (SX X A))
private def Dstates (F : Lower X A→A) (q : Lower X A) : A→L[ℝ]A :=
  (fderiv ℝ F q).comp stateInclusion
def prolongedRight (F : Lower X A→A) (U : TX X→A) (W : TX X→SX X A) (z : TX X) : SX X A :=
  (fderiv ℝ F (packLower U W z)).comp
    ((ContinuousLinearMap.inr ℝ ℝ X).prod ((W z).prod (spaceDeriv W z)))

theorem pack_lower_analytic {U : TX X→A} {W : TX X→SX X A} {q : TX X}
    (A₀ : AnalyticAt ℝ U q) (B₀ : AnalyticAt ℝ W q) : AnalyticAt ℝ (packLower U W) q :=
  analyticAt_id.prod (A₀.prod B₀)

private theorem jet_time_one {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] (f : TX X→B) :
    jet eₜ 1 f=timeDeriv f := by
  funext z
  unfold jet timeDeriv;rw [iteratedFDeriv_one_apply]

theorem commute_physical_time_space {U : TX X→A} {q : TX X}
    (U₀ : AnalyticAt ℝ U q) : timeDeriv (spaceDeriv U) q=spaceDeriv (timeDeriv U) q := by
  ext v
  rw [←jet_time_one (spaceDeriv U),jet_space 1 U₀,jet_time_one U]

def defect (U : TX X→A) (W : TX X→SX X A) (z : TX X) := spaceDeriv U z-W z

def defectRhs (F : Lower X A→A) (U : TX X→A) (W : TX X→SX X A)
    (s : Lower X (SX X A)) : SX X A :=
  (Dstates F (packLower U W s.1)).comp s.2.1

/-- Differentiate the original nonlinear RHS of the enlarged U equation.
Its difference from the prolonged W equation is a zero-source linear
defect equation, not an assumed invariance of the constraint surface. -/
theorem coupled_defect_evolution (F : Lower X A→A) (U : TX X→A) (W : TX X→SX X A) {q : TX X}
    (U₀ : AnalyticAt ℝ U q) (W₀ : AnalyticAt ℝ W q) (H : AnalyticAt ℝ F (packLower U W q))
    (EU : timeDeriv U =ᶠ[𝓝 q] F ∘ packLower U W)
    (EW : timeDeriv W q=prolongedRight F U W q) :
    timeDeriv (defect U W) q = defectRhs F U W (state (defect U W) q) := by
  have D₁ := (spaceDeriv_analytic U₀).differentiableAt
  have D₂ := W₀.differentiableAt
  have J := (D₁.hasFDerivAt.sub D₂.hasFDerivAt).fderiv
  change fderiv ℝ (defect U W) q=fderiv ℝ (spaceDeriv U) q-fderiv ℝ W q at J
  have M : fderiv ℝ (F ∘ packLower U W) q =
      (fderiv ℝ F (packLower U W q)).comp
        ((ContinuousLinearMap.id ℝ _).prod ((fderiv ℝ U q).prod (fderiv ℝ W q))) :=
    (H.differentiableAt.hasFDerivAt.comp q
      ((hasFDerivAt_id q).prodMk (U₀.differentiableAt.hasFDerivAt.prodMk W₀.differentiableAt.hasFDerivAt))).fderiv
  have L : timeDeriv (defect U W) q=timeDeriv (spaceDeriv U) q-timeDeriv W q := by
    unfold timeDeriv;rw [J];rfl
  rw [L,commute_physical_time_space U₀,EW]
  ext v
  change fderiv ℝ (timeDeriv U) q (0,v)-
    fderiv ℝ F (packLower U W q) ((0,v),W q v,spaceDeriv W q v)=
      fderiv ℝ F (packLower U W q) (stateInclusion (spaceDeriv U q v-W q v))
  rw [EU.fderiv_eq,M]
  change fderiv ℝ F (packLower U W q) ((0,v),spaceDeriv U q v,spaceDeriv W q v)-
    fderiv ℝ F (packLower U W q) ((0,v),W q v,spaceDeriv W q v)=_
  rw [←map_sub]
  congr 1
  simp [stateInclusion,Prod.sub_def]

theorem defect_rhs_analytic (F : Lower X A→A) (U : TX X→A) (W : TX X→SX X A)
    {q : TX X} (U₀ : AnalyticAt ℝ U q) (W₀ : AnalyticAt ℝ W q)
    (H : AnalyticAt ℝ F (packLower U W q)) (a : Lower X (SX X A)) (E : a.1=q) :
    AnalyticAt ℝ (defectRhs F U W) a := by
  let K : (Lower X A→L[ℝ]A)→L[ℝ](A→L[ℝ]A) :=
    (ContinuousLinearMap.compL ℝ A (Lower X A) A).flip stateInclusion
  have Q : AnalyticAt ℝ (fun z=>fderiv ℝ F (packLower U W z)) q :=
    H.fderiv.comp (pack_lower_analytic U₀ W₀)
  have V : AnalyticAt ℝ (fun z=>Dstates F (packLower U W z)) q := by
    change AnalyticAt ℝ (fun z=>K (fderiv ℝ F (packLower U W z))) q
    exact (K.analyticAt _).comp Q
  have J : AnalyticAt ℝ (fun z : Lower X (SX X A)=>Dstates F (packLower U W z.1)) a :=
    (E.symm ▸ V).comp analyticAt_fst
  let sndL : Lower X (SX X A)→L[ℝ](SX X A × (X→L[ℝ]SX X A)) := ContinuousLinearMap.snd ℝ _ _
  let fstL : (SX X A × (X→L[ℝ]SX X A))→L[ℝ]SX X A := ContinuousLinearMap.fst ℝ _ _
  have K' : AnalyticAt ℝ (fun z : Lower X (SX X A)=>z.2.1) a := (fstL.comp sndL).analyticAt a
  unfold defectRhs
  exact ((ContinuousLinearMap.compL ℝ X A A).analyticAt_bilinear _).comp (J.prod K')

/-- The enlarged solution's transverse variables agree with D_xU as
germs if they have their true initial restrictions. Hypotheses only
assume a provided solution of the genuinely quasilinear system. -/
theorem enlarged_spatial_jet_recovers_full_nonlinear
    (F : Lower X A→A) (U : TX X→A) (W : TX X→SX X A) (x : X)
    (U₀ : AnalyticAt ℝ U (0,x)) (W₀ : AnalyticAt ℝ W (0,x)) (F₀ : AnalyticAt ℝ F (packLower U W (0,x)))
    (EU : timeDeriv U =ᶠ[𝓝 ((0:ℝ),x)] F ∘ packLower U W)
    (EW : ∀ᶠ z in 𝓝 ((0:ℝ),x),timeDeriv W z=prolongedRight F U W z)
    (H : (fun y=>W (0,y)) =ᶠ[𝓝 x] (fun y=>spaceDeriv U (0,y))) :
    W =ᶠ[𝓝 ((0:ℝ),x)] spaceDeriv U ∧ timeDeriv U =ᶠ[𝓝 ((0:ℝ),x)] F ∘ state U := by
  let D:=defect U W
  have D₀ : AnalyticAt ℝ D (0,x) := (spaceDeriv_analytic U₀).fun_sub W₀
  have Fd : AnalyticAt ℝ (defectRhs F U W) (state D (0,x)) :=
    defect_rhs_analytic F U W U₀ W₀ F₀ _ rfl
  have FF := (pack_lower_analytic U₀ W₀).continuousAt.tendsto.eventually F₀.eventually_analyticAt
  have ED : timeDeriv D =ᶠ[𝓝 ((0:ℝ),x)] defectRhs F U W ∘ state D := by
    filter_upwards [EU.eventually_nhds,EW,FF,U₀.eventually_analyticAt,W₀.eventually_analyticAt] with q eu ew f a b
    exact coupled_defect_evolution F U W a b f eu ew
  let Z : TX X→SX X A := fun _=>0
  have EZ : timeDeriv Z =ᶠ[𝓝 ((0:ℝ),x)] defectRhs F U W ∘ state Z := by
    apply Eventually.of_forall;intro z
    simp [Z,timeDeriv,defectRhs,state]
  have J : (fun y=>D (0,y)) =ᶠ[𝓝 x] (fun y=>Z (0,y)) :=
    H.mono (fun _ h=>sub_eq_zero.mpr h.symm)
  have R := analytic_ck_unique_germ (defectRhs F U W) D Z D₀ analyticAt_const Fd ED EZ J
  have K : W =ᶠ[𝓝 ((0:ℝ),x)] spaceDeriv U :=
    R.mono (fun z e=>(sub_eq_zero.mp e).symm)
  refine ⟨K,?_⟩
  filter_upwards [K,EU] with z k h
  exact h.trans (congrArg (fun w=>F (z,U z,w)) k)

/-- An autonomous clock component with rate one and zero spatial
initial germ recovers actual coordinate time, not an extra free field. -/
theorem autonomous_clock_recovers_coordinate (τ : TX X→ℝ) (x : X)
    (T : AnalyticAt ℝ τ (0,x))
    (E : timeDeriv τ =ᶠ[𝓝 ((0:ℝ),x)] fun _=>1)
    (D : (fun y=>τ (0,y)) =ᶠ[𝓝 x] fun _=>0) :
    τ =ᶠ[𝓝 ((0:ℝ),x)] Prod.fst := by
  let F : Lower X ℝ→ℝ := fun _=>1
  exact analytic_ck_unique_germ F τ Prod.fst T analyticAt_fst analyticAt_const E
    (Eventually.of_forall fun z=>by
      change fderiv ℝ (ContinuousLinearMap.fst ℝ ℝ X) z (1,0)=1
      rw [(ContinuousLinearMap.fst ℝ ℝ X).fderiv];rfl) D
#print axioms commute_physical_time_space
#print axioms coupled_defect_evolution
#print axioms enlarged_spatial_jet_recovers_full_nonlinear
#print axioms autonomous_clock_recovers_coordinate
end
end SAQG.AnalyticCK
