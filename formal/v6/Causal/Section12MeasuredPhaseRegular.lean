import Causal.ActualWardConstraintDomains
import Causal.Section12NativeDomain
/-! A concrete regular inherited anchor convention: native second length
derivatives and endpoint lifts, rather than an assumed differentiable phase. -/
namespace SAQG.Causal.FacetTransport
open Filter
open scoped Topology BigOperators Matrix
noncomputable section
set_option maxHeartbeats 660000
def midpointRef (p : ℝ):=(1+p)/2
def measuredH (c : ℝ) (α : RegisteredOpenHinge→ℝ) (p : ℝ) :=
  actualHeightHessian c α (heightRegistration (midpointRef p) p)
def phaseBlock (c : ℝ) (α : RegisteredOpenHinge→ℝ) (p : ℝ) (r : Bool) (i j : Fin 5) :=
  wardSchurPair (measuredH c α p) (wardEnd r (if r then p else midpointRef p) (coordinateImpulse i))
    (wardEnd true p (coordinateImpulse j))
def regularG (c : ℝ) (α : RegisteredOpenHinge→ℝ) (q : CutCoordinates) (p : ℝ) :=
  (bilinearCut (phaseBlock c α p true) q q+phaseBlock c α p false 4 4*(q 4)^2)/2
def constantCutAnchors (f : ShellEdge→ℝ) (a : Bool→Fin 3→ℝ) : ActualCutAnchorData :=
  ⟨fun _=>f,fun _ _=>a⟩
def constantStepAngles (f : ShellEdge→ℝ) (a : Bool→Fin 3→ℝ) := (constantCutAnchors f a).step 0 0

theorem regular_read (f : ShellEdge→ℝ) (a : Bool→Fin 3→ℝ) (p c : ℝ) (L : 1<p) (R : p<3) (q : CutCoordinates) :
    (constantCutAnchors f a).cutPhase p c L R q=regularG c (constantStepAngles f a) q p := by
  have K : (constantCutAnchors f a).step (midpointRef p) p=constantStepAngles f a := by
    funext i;cases i <;> rfl
  unfold ActualCutAnchorData.cutPhase ActualCutAnchorData.matrix
  change outgoingPhase (actualWardStepMatrix (midpointRef p) p c _ _ _ ((constantCutAnchors f a).step (midpointRef p) p)) q=_
  rw [K];rfl

private theorem lift_smooth (r : Bool) (z : CutCoordinates) : Differentiable ℝ (fun p=>wardEnd r p z) := by
  apply differentiable_pi.mpr;intro i
  cases r <;> fin_cases i <;>
    simp [wardEnd,wardEndData,wardLeg,tipDifferential,cutTipCovector,wardTip] <;> fun_prop

private theorem lengths_differentiable : Differentiable ℝ (fun p=>heightRegistration (midpointRef p) p) := by
  have m : Differentiable ℝ midpointRef := by unfold midpointRef;fun_prop
  have U (i : TentVertex) : Differentiable ℝ (fun p=>realHeightPoint (midpointRef p) p i) := by
    cases i <;> dsimp only [realHeightPoint] <;> fun_prop
  have F (i j : TentVertex) : Differentiable ℝ (fun p=>realHeightSq (midpointRef p) p i j-(referenceSquared ℚ i j:ℝ)) := by
    let u:=fun p=>realHeightPoint (midpointRef p) p i
    let v:=fun p=>realHeightPoint (midpointRef p) p j
    let d:=fun p : ℝ=>((u p).1-(v p).1,(u p).2.1-(v p).2.1,
      (u p).2.2.1-(v p).2.2.1,(u p).2.2.2-(v p).2.2.2)
    have U₁ : Differentiable ℝ u:=U i
    have V₁ : Differentiable ℝ v:=U j
    have D : Differentiable ℝ d :=
      (U₁.fst.sub V₁.fst).prodMk ((U₁.snd.fst.sub V₁.snd.fst).prodMk
        ((U₁.snd.snd.fst.sub V₁.snd.snd.fst).prodMk (U₁.snd.snd.snd.sub V₁.snd.snd.snd)))
    have M : Differentiable ℝ (fun w : ℝ×ℝ×ℝ×ℝ=>referenceMetric w w) := by
      unfold referenceMetric referenceTiltForm obliqueEuclidean;fun_prop
    exact (M.comp D).sub_const _
  apply differentiable_pi.mpr;intro n
  fin_cases n
  exacts [F .old .new,F .old (.shell .E₁),F .old (.shell .E₂),F .old (.shell .E₃),F .old (.shell .U),F .old (.shell .V),
    F .new (.shell .E₁),F .new (.shell .E₂),F .new (.shell .E₃),F .new (.shell .U),F .new (.shell .V)]

theorem regular_measured_cut_phase {p c : ℝ} (L : 1<p) (R : p<3) (hc : 0<c) (α : RegisteredOpenHinge→ℝ) (q : CutCoordinates) :
    DifferentiableAt ℝ (regularG c α q) p := by
  let r:=midpointRef p
  have X : 1≤r := by dsimp [r,midpointRef];linarith
  have W : r<p := by dsimp [r,midpointRef];linarith
  let d:=heightRegistration r p
  have B:=actual_all_height_exterior_branch X W R.le
  have S:=actual_registered_total_smooth 3 d (actual_all_height_closed_branch W) B c α
  have A : DifferentiableAt ℝ (measuredH c α) p :=
    (((S.fderiv_right (m:=2) (by norm_num)).fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)).comp p (lengths_differentiable p)
  have h₀ : actualHeightControl false 0=northPoleImpulse := chron_control_zero (heightMarkSpan false)
  have P : actualHeightHessian c α d (actualHeightControl false 0) northPoleImpulse=actualAllHeightPoleRow r p c 0 := by
    rw [actual_height_hessian_reads_directional c α _ (actual_all_height_closed_branch W) B];exact exact_actual_all_height_pole_rows W B false c α 0
  rw [h₀] at P
  have NZ : measuredH c α p northPoleImpulse northPoleImpulse≠0 := by
    change actualHeightHessian c α d _ _≠0;rw [P];exact (actual_all_height_pole_negative r p c (by linarith) W hc).ne
  have m : Differentiable ℝ midpointRef := by unfold midpointRef;fun_prop
  have k (r₁ : Bool) (i j : Fin 5) : DifferentiableAt ℝ (fun p=>phaseBlock c α p r₁ i j) p := by
    have u : DifferentiableAt ℝ (fun p=>wardEnd r₁ (if r₁ then p else midpointRef p) (coordinateImpulse i)) p := by
      cases r₁
      · exact (lift_smooth false _).differentiableAt.comp _ (m _)
      · exact (lift_smooth true _).differentiableAt
    have v:= (lift_smooth true (coordinateImpulse j)) p
    have const : DifferentiableAt ℝ (fun _ : ℝ=>northPoleImpulse) p := differentiableAt_const _
    exact ((A.clm_apply u).clm_apply v).sub ((((A.clm_apply u).clm_apply const).mul ((A.clm_apply const).clm_apply v)).div ((A.clm_apply const).clm_apply const) NZ)
  unfold regularG bilinearCut
  apply DifferentiableAt.div_const;apply DifferentiableAt.add
  · apply DifferentiableAt.fun_sum;intro i _
    apply DifferentiableAt.fun_sum;intro j _
    exact ((k true i j).const_mul _).mul_const _
  · exact (k false 4 4).mul_const _
theorem measured_cut_dress_derivative {p c h : ℝ} (L : 1<p) (R : p<3) (hc : 0<c) (H : h≠0)
    (α : RegisteredOpenHinge→ℝ) (q : CutCoordinates) {u : ℂ} {f : ℝ→ℂ} (W : HasDerivAt f u p) :
    let G:=regularG c α q;let χ:=fun t=>Complex.exp (Complex.I*(G t:ℂ)/h)
    (-Complex.I)*h*deriv (fun t=>χ t*f t) p-((deriv G p:ℝ):ℂ)*(χ p*f p)=χ p*(-Complex.I*h*u) :=
  SAQG.Causal.Section12.moving_phase_height_deriv H (regular_measured_cut_phase L R hc α q).hasDerivAt W
#print axioms regular_read
#print axioms regular_measured_cut_phase
#print axioms measured_cut_dress_derivative
end
end SAQG.Causal.FacetTransport
