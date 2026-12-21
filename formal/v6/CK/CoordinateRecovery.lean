import CK.FiniteCoordinates
/-! Pull a finite Cartesian quasilinear solution back to the actual
Banach coordinate chart, with literal coordinate-basis derivatives. -/
namespace SAQG.AnalyticCK
open ContinuousLinearMap Filter Set Finset
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 1850000
set_option linter.unusedSectionVars false
variable {ρ κ X A : Type*} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]

def centerAxis (ex : (ρ→ℝ)≃L[ℝ]X) (x : X) (q : TX X) : NativeCoord ρ :=
  (decodeAxis ex).symm (q-(0,x))

def chartHistory (ex : (ρ→ℝ)≃L[ℝ]X) (ey : (κ→ℝ)≃L[ℝ]ClockState X A) (x : X)
    (V : κ→NativeCoord ρ→ℝ) (q : TX X) : ClockState X A :=
  ey (fun j=>V j (centerAxis ex x q))

def curveSlope (V : κ→NativeCoord ρ→ℝ) (v : NativeCoord ρ) (i : Option ρ) (j : κ) :=
  deriv (fun s=>V j (Function.update v i s)) (v i)

theorem center_axis_reads_time (ex : (ρ→ℝ)≃L[ℝ]X) (x : X) (q : TX X) :
    centerAxis ex x q none=q.1 := by change q.1-0=q.1;rw [sub_zero]
theorem center_axis_zero (ex : (ρ→ℝ)≃L[ℝ]X) (x : X) : centerAxis ex x (0,x)=0 := by simp [centerAxis]

theorem chart_history_analytic (ex : (ρ→ℝ)≃L[ℝ]X) (ey : (κ→ℝ)≃L[ℝ]ClockState X A) (x : X)
    (V : κ→NativeCoord ρ→ℝ) {q : TX X} (H : ∀ j,AnalyticAt ℝ (V j) (centerAxis ex x q)) :
    AnalyticAt ℝ (chartHistory ex ey x V) q := by
  let I := (decodeAxis ex).symm.toContinuousLinearMap
  have E : AnalyticAt ℝ (centerAxis ex x) q := by
    have J : AnalyticAt ℝ (fun s : TX X=>s-(0,x)) q := analyticAt_id.sub analyticAt_const
    exact (I.analyticAt _).comp J
  have R : AnalyticAt ℝ (fun z=>fun j=>V j z) (centerAxis ex x q):=AnalyticAt.pi H
  exact AnalyticAt.comp (f:=fun z=>fun j=>V j (centerAxis ex x z)) (g:=⇑ey)
    (ey.analyticAt _) (AnalyticAt.comp (f:=centerAxis ex x) (g:=fun a=>fun j=>V j a) R E)

private theorem finite_basis_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι→ℝ) :
    (∑ i, v i • Pi.single i 1)=v := by
  funext i;simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ H;simp [Ne.symm H]
  · simp

private theorem decode_evolution_basis (ex : (ρ→ℝ)≃L[ℝ]X) :
    (decodeAxis ex).symm eₜ=Pi.single none 1 := by
  apply (decodeAxis ex).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  apply Prod.ext
  · simp [decodeAxis,eₜ]
  · change (0:X)=ex (fun i=>(Pi.single none (1:ℝ) : NativeCoord ρ) (some i))
    have E : (fun i : ρ=>(Pi.single (none : Option ρ) (1:ℝ) : NativeCoord ρ) (some i))=0 := by funext i;simp
    rw [E,map_zero]

private theorem decode_transverse_basis (ex : (ρ→ℝ)≃L[ℝ]X) (i : ρ) :
    (decodeAxis ex).symm ((0:ℝ),ex (Pi.single i 1))=Pi.single (some i) 1 := by
  apply (decodeAxis ex).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  apply Prod.ext
  · change (0:ℝ)=(Pi.single (some i) 1 : NativeCoord ρ) none
    simp
  · change ex (Pi.single i 1)=ex (fun j=>(Pi.single (some i) 1 : NativeCoord ρ) (some j))
    congr 1;funext j;simp [Pi.single_apply]

private theorem history_full_derivative (ex : (ρ→ℝ)≃L[ℝ]X) (ey : (κ→ℝ)≃L[ℝ]ClockState X A) (x : X)
    (V : κ→NativeCoord ρ→ℝ) {q : TX X} (H : ∀ j,AnalyticAt ℝ (V j) (centerAxis ex x q)) :
    fderiv ℝ (chartHistory ex ey x V) q=
      (ey.toContinuousLinearMap.comp (fderiv ℝ (fun z=>fun j=>V j z) (centerAxis ex x q))).comp
        (decodeAxis ex).symm.toContinuousLinearMap := by
  let L := (decodeAxis ex).symm.toContinuousLinearMap
  have I : HasFDerivAt (centerAxis ex x) L q :=
    L.hasFDerivAt.comp q ((hasFDerivAt_id q).sub_const _)
  have J : DifferentiableAt ℝ (fun z=>fun j=>V j z) (centerAxis ex x q) := (AnalyticAt.pi H).differentiableAt
  have K := ey.toContinuousLinearMap.hasFDerivAt.comp q (J.hasFDerivAt.comp q I)
  rw [ContinuousLinearMap.comp_assoc]
  exact K.fderiv

private theorem history_deriv_one_axis (V : κ→NativeCoord ρ→ℝ) (v : NativeCoord ρ)
    (H : ∀ j,AnalyticAt ℝ (V j) v) (i : Option ρ) :
    fderiv ℝ (fun z=>fun j=>V j z) v (Pi.single i 1)=(fun j=>curveSlope V v i j) := by
  funext j
  have D := (AnalyticAt.pi H).differentiableAt
  have E : fderiv ℝ (V j) v =
      (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : κ=>ℝ) j).comp (fderiv ℝ (fun z=>fun j=>V j z) v) :=
    ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : κ=>ℝ) j).hasFDerivAt.comp v D.hasFDerivAt).fderiv
  rw [curveSlope, ordinary_axis_derivative (H j).differentiableAt i,E];rfl

theorem chart_history_time_derivative (ex : (ρ→ℝ)≃L[ℝ]X) (ey : (κ→ℝ)≃L[ℝ]ClockState X A) (x : X)
    (V : κ→NativeCoord ρ→ℝ) {q : TX X} (H : ∀ j,AnalyticAt ℝ (V j) (centerAxis ex x q)) :
    timeDeriv (chartHistory ex ey x V) q=ey (fun j=>curveSlope V (centerAxis ex x q) none j) := by
  unfold timeDeriv;rw [history_full_derivative ex ey x V H]
  change ey (fderiv ℝ (fun z=>fun j=>V j z) (centerAxis ex x q) ((decodeAxis ex).symm eₜ))=_
  rw [decode_evolution_basis,history_deriv_one_axis V _ H]

private theorem history_transverse_axis_derivative (ex : (ρ→ℝ)≃L[ℝ]X) (ey : (κ→ℝ)≃L[ℝ]ClockState X A) (x : X)
    (V : κ→NativeCoord ρ→ℝ) {q : TX X} (H : ∀ j,AnalyticAt ℝ (V j) (centerAxis ex x q)) (i : ρ) :
    spaceDeriv (chartHistory ex ey x V) q (ex (Pi.single i 1))=
      ey (fun j=>curveSlope V (centerAxis ex x q) (some i) j) := by
  change fderiv ℝ (chartHistory ex ey x V) q (0,ex (Pi.single i 1))=_
  rw [history_full_derivative ex ey x V H]
  change ey (fderiv ℝ (fun z=>fun j=>V j z) (centerAxis ex x q) ((decodeAxis ex).symm (0,ex (Pi.single i 1))))=_
  rw [decode_transverse_basis,history_deriv_one_axis V _ H]

theorem chart_history_full_spatial_derivative (ex : (ρ→ℝ)≃L[ℝ]X) (ey : (κ→ℝ)≃L[ℝ]ClockState X A) (x : X)
    (V : κ→NativeCoord ρ→ℝ) {q : TX X} (H : ∀ j,AnalyticAt ℝ (V j) (centerAxis ex x q)) :
    spaceDeriv (chartHistory ex ey x V) q=
      ∑ i : ρ,∑ j : κ, curveSlope V (centerAxis ex x q) (some i) j • atom ex ey i j := by
  let g:=spaceDeriv (chartHistory ex ey x V) q
  let w := fun i j=>curveSlope V (centerAxis ex x q) (some i) j
  apply ContinuousLinearMap.ext;intro d
  have exB : d=∑ i : ρ,(ex.symm d i)•ex (Pi.single i 1) := by
    conv_lhs => rw [←ex.apply_symm_apply d,←finite_basis_sum (ex.symm d)]
    rw [map_sum];simp only [map_smul]
  have H' (i : ρ) : g (ex (Pi.single i 1))=∑ j : κ,w i j•ey (Pi.single j 1) := by
    rw [show g (ex (Pi.single i 1))=ey (w i) from history_transverse_axis_derivative ex ey x V H i]
    conv_lhs => rw [←finite_basis_sum (w i)]
    rw [map_sum];simp only [map_smul]
  calc
    _=g (∑ i : ρ,(ex.symm d i)•ex (Pi.single i 1)) := congrArg g exB
    _=∑ i : ρ,(ex.symm d i)•(∑ j : κ,w i j•ey (Pi.single j 1)) := by rw [map_sum];simp only [map_smul,H']
    _=_ := by
      let Ev := ContinuousLinearMap.apply ℝ (ClockState X A) d
      change _=Ev (∑ i : ρ,∑ j : κ,w i j • atom ex ey i j)
      simp only [map_sum,map_smul,smul_sum]
      apply Finset.sum_congr rfl;intro i _
      apply Finset.sum_congr rfl;intro j _
      change (ex.symm d i)•(w i j•ey (Pi.single j 1))=w i j•((ex.symm d i)•ey (Pi.single j 1))
      exact smul_comm _ _ _

#print axioms chart_history_analytic
#print axioms chart_history_time_derivative
#print axioms chart_history_full_spatial_derivative
end
end SAQG.AnalyticCK
