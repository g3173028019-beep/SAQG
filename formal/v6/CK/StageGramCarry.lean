import CK.Uniqueness
import Gravity.MaterialGramResiduals
/-! Integrate the actual source Gram rows through one spatial or
temporal Cauchy stage. The initial position/velocity rows fix the
integration constants and the genuine full target curvature appears
in the spatial residual equation. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.AnalyticCK SAQG.Quantum.CompactReference
open Filter Set ContinuousLinearMap
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1750000
set_option linter.unusedSectionVars false
variable {P I : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P] [Nonempty I]

def stageSpatialDir (v : P) : TX P := (0,v)

private theorem analytic_induced_gram_at (κ : ℝ) {F : TX P→Laboratory} {U C : TX P→M3}
    {q : TX P} (h : AnalyticFieldAt F U C q) (u v : TX P) :
    AnalyticAt ℝ (inducedGram κ F U C u v) q :=
  targetPair_analytic κ (targetVelocity_analytic h.lab h.compact h.inverse u)
    (targetVelocity_analytic h.lab h.compact h.inverse v)

private theorem analytic_partial_at {f : TX P→ℝ} {q : TX P} (h : AnalyticAt ℝ f q) (d : TX P) :
    AnalyticAt ℝ (scalarPartial f d) q :=
  ((ContinuousLinearMap.apply ℝ ℝ d).analyticAt _).comp h.fderiv

private theorem normal_line_derivative {f : TX P→ℝ} {t : ℝ} {x : P} (H : DifferentiableAt ℝ f (t,x)) :
    HasDerivAt (fun r=>f (r,x)) (scalarPartial f eₜ (t,x)) t :=
  (H.hasFDerivAt.comp t (hasFDerivAt_prodMk_left t x)).hasDerivAt

private theorem tangential_trace_derivative {f g : TX P→ℝ} {x : P}
    (F : DifferentiableAt ℝ f (0,x)) (G : DifferentiableAt ℝ g (0,x))
    (E : (fun y=>f (0,y))=ᶠ[𝓝 x]fun y=>g (0,y)) (v : P) :
    scalarPartial f (stageSpatialDir v) (0,x)=scalarPartial g (stageSpatialDir v) (0,x) := by
  let L : P→L[ℝ]TX P:=ContinuousLinearMap.inr ℝ ℝ P
  have Df := (F.hasFDerivAt.comp x L.hasFDerivAt).fderiv
  have Dg := (G.hasFDerivAt.comp x L.hasFDerivAt).fderiv
  have J : (fderiv ℝ f (0,x)).comp L=(fderiv ℝ g (0,x)).comp L :=
    Df.symm.trans ((E.fderiv_eq (𝕜:=ℝ)).trans Dg)
  exact congrArg (fun M : P→L[ℝ]ℝ=>M v) J

theorem original_spatial_gram_first_Cauchy_rate_from_launch
    (κ : ℝ) {F : TX P→Laboratory} {U C : TX P→M3} (g : TX P→TX P→TX P→ℝ)
    (x i j : P) (H : AnalyticFieldAt F U C (0,x))
    (HI : AnalyticAt ℝ (g eₜ (stageSpatialDir i)) (0,x))
    (HJ : AnalyticAt ℝ (g eₜ (stageSpatialDir j)) (0,x))
    (EI : (fun y=>inducedGram κ F U C eₜ (stageSpatialDir i) (0,y))=ᶠ[𝓝 x]
      fun y=>g eₜ (stageSpatialDir i) (0,y))
    (EJ : (fun y=>inducedGram κ F U C eₜ (stageSpatialDir j) (0,y))=ᶠ[𝓝 x]
      fun y=>g eₜ (stageSpatialDir j) (0,y))
    (L : 2*targetPair κ (targetVelocity F U C eₜ (0,x)) (secondForm F U C (stageSpatialDir i) (stageSpatialDir j) (0,x))=
      scalarPartial (g eₜ (stageSpatialDir j)) (stageSpatialDir i) (0,x)+
      scalarPartial (g eₜ (stageSpatialDir i)) (stageSpatialDir j) (0,x)-
      scalarPartial (g (stageSpatialDir i) (stageSpatialDir j)) eₜ (0,x)) :
    scalarPartial (inducedGram κ F U C (stageSpatialDir i) (stageSpatialDir j)) eₜ (0,x)=
      scalarPartial (g (stageSpatialDir i) (stageSpatialDir j)) eₜ (0,x) := by
  have A:=initial_spatial_Gram_rows κ H eₜ (stageSpatialDir i) (stageSpatialDir j)
  rw [tangential_trace_derivative (analytic_induced_gram_at κ H eₜ (stageSpatialDir i)).differentiableAt HI.differentiableAt EI j,
    tangential_trace_derivative (analytic_induced_gram_at κ H eₜ (stageSpatialDir j)).differentiableAt HJ.differentiableAt EJ i] at A
  linarith only [A,L]

theorem original_actual_gram_stage_carries_metric
    (κ : ℝ) (F : TX P→Laboratory) (U C : TX P→M3) (g : TX P→TX P→TX P→ℝ)
    (a b : ℝ) (S : Set P) (z : (0:ℝ)∈Ioo a b) (O : IsOpen S) (u : I→P)
    (HF : ∀ q∈Ioo a b×ˢ S,AnalyticFieldAt F U C q)
    (HG : ∀ i j,AnalyticOnNhd ℝ (g i j) (Ioo a b×ˢ S))
    (L : ∀ q∈Ioo a b×ˢ S,targetPair κ (secondForm F U C eₜ eₜ q) (targetVelocity F U C eₜ q)=
      scalarPartial (g eₜ eₜ) eₜ q/2)
    (M : ∀ q∈Ioo a b×ˢ S,∀ i,targetPair κ (secondForm F U C eₜ eₜ q) (targetVelocity F U C (stageSpatialDir (u i)) q)=
      prescribedAi g eₜ (stageSpatialDir (u i)) q)
    (R : ∀ q∈Ioo a b×ˢ S,∀ i j,
      let d:=fun i=>stageSpatialDir (u i)
      let X:=targetVelocity F U C
      let B:=secondForm F U C
      2*targetPair κ (B eₜ eₜ q) (B (d i) (d j) q)=
        scalarPartial (prescribedAi g eₜ (d j)) (d i) q+
        scalarPartial (prescribedAi g eₜ (d i)) (d j) q-
        scalarPartial (scalarPartial (g (d i) (d j)) eₜ) eₜ q+
        2*targetPair κ (B eₜ (d i) q) (B eₜ (d j) q)+
        2*targetPair κ (targetCurvature (X eₜ q) (X (d i) q) (X eₜ q)) (X (d j) q))
    (L0 : ∀ x∈S,inducedGram κ F U C eₜ eₜ (0,x)=g eₜ eₜ (0,x))
    (M0 : ∀ x∈S,∀ i,inducedGram κ F U C eₜ (stageSpatialDir (u i)) (0,x)=g eₜ (stageSpatialDir (u i)) (0,x))
    (R0 : ∀ x∈S,∀ i j,inducedGram κ F U C (stageSpatialDir (u i)) (stageSpatialDir (u j)) (0,x)=
      g (stageSpatialDir (u i)) (stageSpatialDir (u j)) (0,x))
    (R1 : ∀ x∈S,∀ i j,
      scalarPartial (inducedGram κ F U C (stageSpatialDir (u i)) (stageSpatialDir (u j))) eₜ (0,x)=
      scalarPartial (g (stageSpatialDir (u i)) (stageSpatialDir (u j))) eₜ (0,x)) :
    Set.EqOn (inducedGram κ F U C eₜ eₜ) (g eₜ eₜ) (Ioo a b×ˢ S) ∧
    (∀ i,Set.EqOn (inducedGram κ F U C eₜ (stageSpatialDir (u i))) (g eₜ (stageSpatialDir (u i))) (Ioo a b×ˢ S)) ∧
    ∀ i j,Set.EqOn (inducedGram κ F U C (stageSpatialDir (u i)) (stageSpatialDir (u j)))
      (g (stageSpatialDir (u i)) (stageSpatialDir (u j))) (Ioo a b×ˢ S) := by
  let E:=Ioo a b×ˢS
  let d:=fun i=>stageSpatialDir (u i)
  let res:=gramResidual κ F U C g
  have ana (s i : TX P) (q : TX P) (hq : q∈E) : AnalyticAt ℝ (res s i) q :=
    (analytic_induced_gram_at κ (HF q hq) s i).sub (HG s i q hq)
  have first (q : TX P) (hq : q∈E) (i : I) :
      scalarPartial (res eₜ eₜ) eₜ q=0 ∧ scalarPartial (res eₜ (d i)) eₜ q=
        scalarPartial (res eₜ eₜ) (d i) q/2 :=
    true_time_mixed_residuals κ (HF q hq) g eₜ (d i)
      (HG _ _ q hq).differentiableAt (HG _ _ q hq).differentiableAt (L q hq) (M q hq i)
  have Slope (s i : TX P) (x : P) (hx : x∈S) (t : ℝ) (ht : t∈Ioo a b) :
      HasDerivAt (fun r=>res s i (r,x)) (scalarPartial (res s i) eₜ (t,x)) t :=
    normal_line_derivative (ana s i (t,x) ⟨ht,hx⟩).differentiableAt
  have Ad (s i : TX P) (x : P) (hx : x∈S) : DifferentiableOn ℝ (fun t=>res s i (t,x)) (Ioo a b) :=
    fun t ht=>(Slope s i x hx t ht).differentiableAt.differentiableWithinAt
  have hss : Set.EqOn (inducedGram κ F U C eₜ eₜ) (g eₜ eₜ) E := by
    intro q hq;rcases q with ⟨t,x⟩
    have B := recover_zero_from_first_deriv z (Ad eₜ eₜ x hq.2)
      (fun r hr=>(Slope eₜ eₜ x hq.2 r hr).deriv.trans ((first (r,x) ⟨hr,hq.2⟩ (Classical.choice ‹Nonempty I›)).1))
      (show res eₜ eₜ (0,x)=0 from sub_eq_zero.mpr (L0 x hq.2))
    exact sub_eq_zero.mp (B hq.1)
  have hp (q : TX P) (hq : q∈E) : E∈𝓝 q := (isOpen_Ioo.prod O).mem_nhds hq
  have qss (q : TX P) (hq : q∈E) : res eₜ eₜ=ᶠ[𝓝 q]fun _=>0 :=
    mem_of_superset (hp q hq) (fun t ht=>sub_eq_zero.mpr (hss ht))
  have hsi (i : I) : Set.EqOn (inducedGram κ F U C eₜ (d i)) (g eₜ (d i)) E := by
    intro q hq;rcases q with ⟨t,x⟩
    have Z (r : ℝ) (hr : r∈Ioo a b) : deriv (fun t=>res eₜ (d i) (t,x)) r=0 := by
      rw [(Slope eₜ (d i) x hq.2 r hr).deriv,(first (r,x) ⟨hr,hq.2⟩ i).2]
      unfold scalarPartial
      rw [(qss (r,x) ⟨hr,hq.2⟩).fderiv_eq (𝕜:=ℝ),fderiv_const_apply]
      simp
    have B:=recover_zero_from_first_deriv z (Ad eₜ (d i) x hq.2) Z
      (show res eₜ (d i) (0,x)=0 from sub_eq_zero.mpr (M0 x hq.2 i))
    exact sub_eq_zero.mp (B hq.1)
  refine ⟨hss,hsi,?_⟩
  intro i j q hq
  rcases q with ⟨t,x⟩
  let f := fun r=>res (d i) (d j) (r,x)
  have E1 (r : ℝ) (hr : r∈Ioo a b) : deriv f r=scalarPartial (res (d i) (d j)) eₜ (r,x) :=
    (Slope (d i) (d j) x hq.2 r hr).deriv
  have DJ (r : ℝ) (hr : r∈Ioo a b) : HasDerivAt (deriv f)
      (scalarPartial (scalarPartial (res (d i) (d j)) eₜ) eₜ (r,x)) r :=
    (normal_line_derivative (analytic_partial_at (ana _ _ (r,x) ⟨hr,hq.2⟩) eₜ).differentiableAt).congr_of_eventuallyEq
      (mem_of_superset (isOpen_Ioo.mem_nhds hr) (fun r hr=>E1 r hr))
  have St (r : ℝ) (hr : r∈Ioo a b) : deriv (deriv f) r=0 := by
    rw [(DJ r hr).deriv]
    exact true_spatial_residual_second κ (HF (r,x) ⟨hr,hq.2⟩) g eₜ (d i) (d j)
      (HG _ _ (r,x) ⟨hr,hq.2⟩) (mem_of_superset (hp (r,x) ⟨hr,hq.2⟩) (fun _ h=>hss h))
      (mem_of_superset (hp (r,x) ⟨hr,hq.2⟩) (fun _ h=>hsi i h)) (mem_of_superset (hp (r,x) ⟨hr,hq.2⟩) (fun _ h=>hsi j h))
      (R (r,x) ⟨hr,hq.2⟩ i j)
  have rF : deriv f 0=0 := by
    rw [E1 0 z]
    unfold res gramResidual scalarPartial
    have Q := congrArg (fun T : TX P→L[ℝ]ℝ=>T eₜ)
      (fderiv_fun_sub (analytic_induced_gram_at κ (HF (0,x) ⟨z,hq.2⟩) (d i) (d j)).differentiableAt
      (HG (d i) (d j) (0,x) ⟨z,hq.2⟩).differentiableAt)
    rw [Q]
    exact sub_eq_zero.mpr (R1 x hq.2 i j)
  have Cu := recover_zero_from_second_deriv z (Ad (d i) (d j) x hq.2)
    (fun r hr=>(DJ r hr).differentiableAt.differentiableWithinAt) St
    (show f 0=0 from sub_eq_zero.mpr (R0 x hq.2 i j)) rF
  exact sub_eq_zero.mp (Cu hq.1)

#print axioms original_spatial_gram_first_Cauchy_rate_from_launch
#print axioms original_actual_gram_stage_carries_metric
end
end SAQG.Sections.Gravity.MaterialGramConnection
