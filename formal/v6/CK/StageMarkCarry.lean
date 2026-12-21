import CK.ActualHistoryMark
import Mathlib.Analysis.Calculus.Deriv.Shift
/-! Recover the actual mark across an original Cauchy strip. Both
integration constants are expressed in physical data: prior mark and
the prescribed two first-variation launch rows. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Sections.Gravity.MaterialSecondJets
open Filter Set Matrix ContinuousLinearMap
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]

def historyMarkAngularPartial (h : TX P→ℝ) (y : TX P) (q : TX P) : ℝ :=
  deriv (fun r=>h (straight q y r)) 0

def actualHistoryMarkP (p : ChartParameters) (X : TX P→MovingInput)
    (_s y : TX P) (q : TX P) (a : MovingInput) : ℝ :=
  covectorP (movingActualMark p) (X q,readPartial X y q) a

def actualHistoryMarkQ (p : ChartParameters) (X : TX P→MovingInput)
    (s y : TX P) (q : TX P) (a : MovingInput) : ℝ :=
  localJetQ (movingActualMark p) (actualHistoryAngularLower X y s q) a

def actualHistoryMarkL (p : ChartParameters) (X : TX P→MovingInput)
    (s y : TX P) (q : TX P) : ℝ :=
  localJetRemainder (movingActualMark p) (fun a=>decodedConnectionCorrection p a.1 a.2)
    (actualHistoryAngularLower X y s q)

theorem original_actual_mark_first_Cauchy_rate_from_launch
    (p : ChartParameters) (X : TX P→MovingInput) (x y : P) (b₀ : TX P→ℝ)
    (H : AnalyticAt ℝ X (0,x))
    (M : AnalyticAt ℝ (movingActualMark p) (X (0,x),readPartial X (stageSpatialDir y) (0,x)))
    (L : (fun r=>actualHistoryMarkP p X eₜ (stageSpatialDir y)
          (straight (0,x) (stageSpatialDir y) r) (readPartial X eₜ (straight (0,x) (stageSpatialDir y) r)))
        =ᶠ[𝓝 (0:ℝ)]fun r=>b₀ (straight (0,x) (stageSpatialDir y) r))
    (Q : actualHistoryMarkQ p X eₜ (stageSpatialDir y) (0,x) (readPartial X eₜ (0,x))=
        -historyMarkAngularPartial b₀ (stageSpatialDir y) (0,x)) :
    HasDerivAt (fun t=>actualHistoryMark p X (stageSpatialDir y) (t,x)) 0 0 := by
  have S:=actual_history_mark_first_normal_formula p X (0,x) eₜ (stageSpatialDir y) H M
  change HasDerivAt (fun t=>actualHistoryMark p X (stageSpatialDir y) (straight (0,x) eₜ t))
    (actualHistoryMarkQ p X eₜ (stageSpatialDir y) (0,x) (readPartial X eₜ (0,x))+
      deriv (fun r=>actualHistoryMarkP p X eₜ (stageSpatialDir y)
        (straight (0,x) (stageSpatialDir y) r) (readPartial X eₜ (straight (0,x) (stageSpatialDir y) r))) 0) 0 at S
  rw [L.deriv_eq,Q] at S
  simpa only [historyMarkAngularPartial,neg_add_cancel,straight,Prod.add_def,Prod.smul_def,eₜ,smul_eq_mul,mul_one,smul_zero,
    zero_add,add_zero] using S

theorem original_actual_mark_stage_carries_zero_mark
    (p : ChartParameters) (X : TX P→MovingInput) (y : P) (b₀ b₁ : TX P→ℝ)
    (a b : ℝ) (S : Set P) (Z : (0:ℝ)∈Ioo a b) (O : IsOpen S)
    (H : AnalyticOnNhd ℝ X (Ioo a b×ˢS))
    (M : ∀ q∈Ioo a b×ˢS,AnalyticAt ℝ (movingActualMark p) (X q,readPartial X (stageSpatialDir y) q))
    (A : ∀ q∈Ioo a b×ˢS,AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (X q))
    (D : ∀ q∈Ioo a b×ˢS,(offsetDecodedMatrix p (X q)).det≠0)
    (P1 : ∀ q∈Ioo a b×ˢS, actualHistoryMarkP p X eₜ (stageSpatialDir y) q (actualCoordinateCovariantAccel p X eₜ q)=b₁ q)
    (Q1 : ∀ q∈Ioo a b×ˢS, actualHistoryMarkQ p X eₜ (stageSpatialDir y) q (actualCoordinateCovariantAccel p X eₜ q)=
      -historyMarkAngularPartial b₁ (stageSpatialDir y) q-actualHistoryMarkL p X eₜ (stageSpatialDir y) q)
    (P0 : ∀ x∈S,actualHistoryMarkP p X eₜ (stageSpatialDir y) (0,x) (readPartial X eₜ (0,x))=b₀ (0,x))
    (Q0 : ∀ x∈S,actualHistoryMarkQ p X eₜ (stageSpatialDir y) (0,x) (readPartial X eₜ (0,x))=
      -historyMarkAngularPartial b₀ (stageSpatialDir y) (0,x))
    (M0 : ∀ x∈S,actualHistoryMark p X (stageSpatialDir y) (0,x)=0) :
    Set.EqOn (actualHistoryMark p X (stageSpatialDir y)) (fun _=>0) (Ioo a b×ˢS) := by
  let d:=stageSpatialDir y
  intro q hq
  rcases q with ⟨t,x⟩
  let f : ℝ→ℝ:=fun r=>actualHistoryMark p X d (r,x)
  have Norm (s r : ℝ) : straight (s,x) eₜ r=(r+s,x) := by
    simp [straight,eₜ,Prod.add_def,Prod.smul_def,add_comm]
  have F (q : TX P) (hq : q∈Ioo a b×ˢS) : ∀ᶠ r in 𝓝 (0:ℝ),straight q d r∈Ioo a b×ˢS := by
    have C : Continuous (straight q d) := continuous_const.add (continuous_id.smul continuous_const)
    have h0 : straight q d (0:ℝ) ∈ Ioo a b×ˢS := by simpa only [straight,zero_smul,add_zero] using hq
    exact (C.continuousAt (x:=0)).preimage_mem_nhds ((isOpen_Ioo.prod O).mem_nhds h0)
  have Ini : HasDerivAt f 0 0 := by
    apply original_actual_mark_first_Cauchy_rate_from_launch p X x y b₀ (H (0,x) ⟨Z,hq.2⟩) (M (0,x) ⟨Z,hq.2⟩) _ (Q0 x hq.2)
    filter_upwards [F (0,x) ⟨Z,hq.2⟩] with r hr
    have E : straight (0,x) d r=(0,x+r • y) := by simp [straight,d,stageSpatialDir,Prod.add_def,Prod.smul_def]
    rw [E]
    exact P0 _ (E ▸ hr).2
  have hDD (s : ℝ) (hs : s∈Ioo a b) : HasDerivAt (deriv f) 0 s := by
    let q : TX P:=(s,x)
    have J : q∈Ioo a b×ˢS:=⟨hs,hq.2⟩
    have flux : (fun r=>actualHistoryMarkP p X eₜ d (straight q d r)
        (actualCoordinateCovariantAccel p X eₜ (straight q d r)))=ᶠ[𝓝 (0:ℝ)]fun r=>b₁ (straight q d r) :=
      (F q J).mono fun r hr=>P1 _ hr
    have G:=actual_history_mark_second_normal_formula p X q eₜ d (H q J) (M q J) (A q J) (D q J)
    change HasDerivAt (deriv (fun r=>actualHistoryMark p X d (straight q eₜ r)))
      (actualHistoryMarkQ p X eₜ d q (actualCoordinateCovariantAccel p X eₜ q)+
        deriv (fun r=>actualHistoryMarkP p X eₜ d (straight q d r)
          (actualCoordinateCovariantAccel p X eₜ (straight q d r))) 0+actualHistoryMarkL p X eₜ d q) 0 at G
    rw [flux.deriv_eq,Q1 q J] at G
    have n : (fun r=>actualHistoryMark p X d (straight q eₜ r))=(fun r=>f (r+s)) := funext (fun r=>congrArg (actualHistoryMark p X d) (Norm s r))
    rw [n] at G
    simp only [historyMarkAngularPartial] at G
    have R : HasDerivAt (fun r=>deriv f (r+s)) 0 0 := by
      have E := funext (deriv_comp_add_const f s)
      rw [E] at G
      convert G using 1; ring
    have R' : HasDerivAt (fun r=>deriv f (r+s)) 0 (s+(-s)) := by simpa only [add_neg_cancel] using R
    have T:=R'.comp_add_const s (-s)
    convert T using 1
    next => funext r;rw [add_assoc,neg_add_cancel,add_zero]
  have dF (s : ℝ) (hs : s∈Ioo a b) : DifferentiableAt ℝ f s := by
    let K : ℝ→TX P:=fun r=>(r,x)
    have KH : AnalyticAt ℝ K s := analyticAt_id.prod analyticAt_const
    have T : AnalyticAt ℝ (fun r=>(X (K r),readPartial X d (K r))) s :=
      ((H (s,x) ⟨hs,hq.2⟩).comp (f:=K) KH).prod ((original_ck_partial_analytic (H (s,x) ⟨hs,hq.2⟩) d).comp (f:=K) KH)
    exact ((M (s,x) ⟨hs,hq.2⟩).comp (f:=fun r=>(X (K r),readPartial X d (K r))) T).differentiableAt
  exact recover_zero_from_second_deriv Z (fun r hr=>(dF r hr).differentiableWithinAt)
    (fun r hr=>(hDD r hr).differentiableAt.differentiableWithinAt) (fun r hr=>(hDD r hr).deriv)
    (M0 x hq.2) Ini.deriv hq.1

#print axioms original_actual_mark_first_Cauchy_rate_from_launch
#print axioms original_actual_mark_stage_carries_zero_mark
end
end SAQG.Sections.Gravity.MaterialExterior
