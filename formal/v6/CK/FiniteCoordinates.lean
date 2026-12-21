import CK.InitialShift
import CK.AutonomousInput
/-! Finite real coordinate bridge for the autonomous evaluator. The
direction obtained by updating exactly one coordinate is the actual
Fréchet derivative in that coordinate, and the finite transport sum is
the genuinely reassembled derivative, not formal bookkeeping. -/
namespace SAQG.AnalyticCK
open ContinuousLinearMap Filter Set Finset
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 1900000
set_option linter.unusedSectionVars false
variable {ρ κ X A : Type*} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
abbrev NativeCoord (ρ : Type*) := Option ρ→ℝ
abbrev NativeArg (ρ κ : Type*) := (Option ρ⊕κ)→ℝ

def decodeAxis (ex : (ρ→ℝ)≃L[ℝ]X) : NativeCoord ρ≃L[ℝ]TX X where
  toLinearEquiv :=
    { toFun := fun v=>(v none,ex (fun i=>v (some i)))
      invFun := fun q=>Option.elim' q.1 (ex.symm q.2)
      left_inv := by intro v;funext i;cases i <;> simp
      right_inv := by intro q;apply Prod.ext;rfl;change ex (ex.symm q.2)=q.2;exact ex.apply_symm_apply q.2
      map_add' := by intro u v;apply Prod.ext;rfl;change ex ((fun i=>u (some i))+(fun i=>v (some i)))=_;rw [map_add];rfl
      map_smul' := by intro r v;apply Prod.ext;rfl;change ex (r•(fun i=>v (some i)))=_;rw [map_smul];rfl }
  continuous_toFun := (continuous_apply _).prodMk (ex.continuous.comp (continuous_pi fun _=>continuous_apply _))
  continuous_invFun := by
    apply continuous_pi;intro i
    cases i with
    | none => exact continuous_fst
    | some i => exact (continuous_apply i).comp (ex.symm.continuous.comp continuous_snd)

def splitArg (ex : (ρ→ℝ)≃L[ℝ]X) (ey : (κ→ℝ)≃L[ℝ]ClockState X A) :
    NativeArg ρ κ→L[ℝ]ClockInput X A :=
  ((decodeAxis ex).toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i=>ContinuousLinearMap.proj (Sum.inl i))).prod
      (ey.toContinuousLinearMap.comp (ContinuousLinearMap.pi fun i=>ContinuousLinearMap.proj (Sum.inr i)))

def atom (ex : (ρ→ℝ)≃L[ℝ]X) (ey : (κ→ℝ)≃L[ℝ]ClockState X A) (i : ρ) (j : κ) :
    X→L[ℝ]ClockState X A :=
  ((ContinuousLinearMap.proj i).comp ex.symm.toContinuousLinearMap).smulRight (ey (Pi.single j 1))

def translatedArg (ex : (ρ→ℝ)≃L[ℝ]X) (ey : (κ→ℝ)≃L[ℝ]ClockState X A) (x : X)
    (v : NativeArg ρ κ) : ClockInput X A :=
  splitArg ex ey v+((0,x),0)

def chartSource (ex : (ρ→ℝ)≃L[ℝ]X) (ey : (κ→ℝ)≃L[ℝ]ClockState X A) (x : X)
    (F : Lower X A→A) (a : X→A) (j : κ) (v : NativeArg ρ κ) : ℝ :=
  ey.symm (shiftedSource F a (translatedArg ex ey x v)) j
def chartCoeff (ex : (ρ→ℝ)≃L[ℝ]X) (ey : (κ→ℝ)≃L[ℝ]ClockState X A) (x : X)
    (F : Lower X A→A) (a : X→A) (j : κ) (i : Option ρ) (k : κ) (v : NativeArg ρ κ) : ℝ :=
  match i with
  | none => 0
  | some i => ey.symm (shiftedCoeff F a (translatedArg ex ey x v) (atom ex ey i k)) j

private theorem chart_arg_analytic (ex : (ρ→ℝ)≃L[ℝ]X) (ey : (κ→ℝ)≃L[ℝ]ClockState X A) (x : X) :
    AnalyticAt ℝ (translatedArg ex ey x) 0 :=
  ((splitArg ex ey).analyticAt 0).add analyticAt_const

private theorem translated_zero (ex : (ρ→ℝ)≃L[ℝ]X) (ey : (κ→ℝ)≃L[ℝ]ClockState X A) (x : X) :
    translatedArg ex ey x 0=((0,x),0) := by simp [translatedArg]

theorem chart_input_analytic (ex : (ρ→ℝ)≃L[ℝ]X) (ey : (κ→ℝ)≃L[ℝ]ClockState X A) (x : X)
    (F : Lower X A→A) (a : X→A) (A₀ : AnalyticAt ℝ a x)
    (F₀ : AnalyticAt ℝ F ((0,x),a x,fderiv ℝ a x)) :
    (∀ j,AnalyticAt ℝ (chartSource ex ey x F a j) 0) ∧
    ∀ j i k,AnalyticAt ℝ (chartCoeff ex ey x F a j i k) 0 := by
  let q:=translatedArg ex ey x (0:NativeArg ρ κ)
  have Q := translated_zero ex ey x
  have I : clockedArg (shiftArg a q)=((0,x),a x,fderiv ℝ a x) := by
    unfold q;rw [Q];simp [shiftArg,clockedArg,initialLift,Prod.add_def]
  have Ax : AnalyticAt ℝ a q.1.2 := by simpa [q,Q] using A₀
  have M:=shifted_source_and_coeff_analytic F a q Ax (I.symm ▸ F₀)
  have Z:=chart_arg_analytic ex ey x
  let proj (j : κ) : ClockState X A→L[ℝ]ℝ :=
    (ContinuousLinearMap.proj j).comp ey.symm.toContinuousLinearMap
  constructor
  · intro j
    have N : AnalyticAt ℝ (fun v=>shiftedSource F a (translatedArg ex ey x v)) 0 := AnalyticAt.comp (f:=translatedArg ex ey x) (g:=shiftedSource F a) (x:=0) M.1 Z
    exact AnalyticAt.comp (f:=fun v=>shiftedSource F a (translatedArg ex ey x v))
      (g:=fun b=>proj j b) (x:=0) ((proj j).analyticAt _) N
  · intro j i k
    cases i with
    | none => exact analyticAt_const
    | some i =>
      have N : AnalyticAt ℝ (fun v=>shiftedCoeff F a (translatedArg ex ey x v) (atom ex ey i k)) 0 :=
        AnalyticAt.comp (f:=translatedArg ex ey x) (g:=fun q=>shiftedCoeff F a q (atom ex ey i k)) (x:=0) (M.2 (atom ex ey i k)) Z
      exact AnalyticAt.comp (f:=fun v=>shiftedCoeff F a (translatedArg ex ey x v) (atom ex ey i k))
        (g:=fun b=>proj j b) (x:=0) ((proj j).analyticAt _) N

private theorem chart_arg_ignore (ex : (ρ→ℝ)≃L[ℝ]X) (ey : (κ→ℝ)≃L[ℝ]ClockState X A) (x : X)
    (v : NativeArg ρ κ) :
    (translatedArg ex ey x (SAQG.Sections.Gravity.MaterialCK.ignoreCoordinate (Sum.inl none) v)).1.2 =
      (translatedArg ex ey x v).1.2 ∧
    (translatedArg ex ey x (SAQG.Sections.Gravity.MaterialCK.ignoreCoordinate (Sum.inl none) v)).2 =
      (translatedArg ex ey x v).2 := by
  let K : NativeArg ρ κ→L[ℝ]NativeArg ρ κ:=
    SAQG.Sections.Gravity.MaterialCK.ignoreCoordinate (Sum.inl (none : Option ρ))
  have S (i : Sum (Option ρ) κ) (H : i≠Sum.inl none) : K v i=v i := by
    change (if i=Sum.inl none then (0:(NativeArg ρ κ)→L[ℝ]ℝ) else ContinuousLinearMap.proj i) v=v i
    rw [if_neg H];rfl
  constructor
  · change ex (fun i=>K v (Sum.inl (some i)))+x=ex (fun i=>v (Sum.inl (some i)))+x
    congr 2
  · change ey (fun i=>K v (Sum.inr i))+0=ey (fun i=>v (Sum.inr i))+0
    congr 2

theorem chart_input_ignores_normal (ex : (ρ→ℝ)≃L[ℝ]X) (ey : (κ→ℝ)≃L[ℝ]ClockState X A) (x : X)
    (F : Lower X A→A) (a : X→A) :
    (∀ j v,chartSource ex ey x F a j (SAQG.Sections.Gravity.MaterialCK.ignoreCoordinate (Sum.inl none) v)=
      chartSource ex ey x F a j v) ∧
    ∀ j i k v,chartCoeff ex ey x F a j i k (SAQG.Sections.Gravity.MaterialCK.ignoreCoordinate (Sum.inl none) v)=
      chartCoeff ex ey x F a j i k v := by
  have Q (v : NativeArg ρ κ) :
      let q:=translatedArg ex ey x (SAQG.Sections.Gravity.MaterialCK.ignoreCoordinate (Sum.inl none) v)
      let r:=translatedArg ex ey x v
      shiftedSource F a q=shiftedSource F a r ∧ shiftedCoeff F a q=shiftedCoeff F a r := by
    intro q r
    have ⟨D,E⟩:=chart_arg_ignore ex ey x v
    have L : q=((q.1.1,r.1.2),r.2):=Prod.ext (Prod.ext rfl D) E
    have R := shifted_coeff_ignore_time F a r.2 q.1.1 r.1.1 r.1.2
    rw [L]
    exact R
  refine ⟨?_,?_⟩
  · intro j v
    exact congrArg (fun s=>ey.symm s j) (Q v).1
  · intro j i k v
    cases i with
    | none => rfl
    | some i =>
      exact congrArg (fun L : (X→L[ℝ]ClockState X A)→L[ℝ]ClockState X A=>ey.symm (L (atom ex ey i k)) j) (Q v).2

/-- Relate an actual coordinate-axis derivative to the Fréchet derivative. -/
theorem ordinary_axis_derivative {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι→ℝ)→ℝ} {v : ι→ℝ} (H : DifferentiableAt ℝ f v) (i : ι) :
    deriv (fun z=>f (Function.update v i z)) (v i)=fderiv ℝ f v (Pi.single i 1) := by
  let L : ℝ→L[ℝ](ι→ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single i 1)
  have J (z : ℝ) : Function.update v i z = L z+Function.update v i 0 := by
    funext j;by_cases E : j=i
    · subst j; simp [L,Pi.single_apply]
    · simp [Function.update_of_ne E,L,Pi.single_apply,E]
  have K : HasFDerivAt (fun z=>Function.update v i z) L (v i) := by
    have H' := L.hasFDerivAt (x:=v i) |>.add_const (Function.update v i 0)
    rw [funext J]; exact H'
  have M : Function.update v i (v i)=v := Function.update_eq_self i v
  have Q := ((M.symm ▸ H.hasFDerivAt).comp (v i) K).hasDerivAt.deriv
  rw [M] at Q
  change deriv (fun z=>f (Function.update v i z)) (v i)=fderiv ℝ f v (L 1) at Q
  simpa [L] using Q

#print axioms chart_input_analytic
#print axioms chart_input_ignores_normal
#print axioms ordinary_axis_derivative
end
end SAQG.AnalyticCK
