import Gravity.Section09MovingCompactCollars

/-! Every finite directional slot in the direct common regular window
is an evaluation of a classical Fréchet derivative of order at most four.
The compact-open tests really are C⁴ tests in smooth section charts. -/
noncomputable section
open Set Filter Function
open scoped Topology ContDiff Matrix.Norms.Operator
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 1200
namespace SAQG.Sections.Gravity.MaterialGramConnection.Moving9.Site

variable {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem directional_jet_is_iteratedFrechet (d : Fin 4→H) (r : ℕ)
    (w : Fin r→Fin 5) :
    ∃ n≤r, ∃ v : Fin n→H, ∀ (f : H→E) {O : Set H}
      (_ : IsOpen O) (_ : ContDiffOn ℝ ∞ f O) (q : H), q∈O →
      actualCorrectionDirectionalJet d r f q w = iteratedFDeriv ℝ n f q v := by
  induction r with
  | zero => exact ⟨0,le_rfl,fun i=>Fin.elim0 i,fun _ _ _ _ _ _=>rfl⟩
  | succ r ih =>
    obtain ⟨n,nr,v,V⟩ := ih (Fin.tail w)
    cases wd : w 0 using Fin.cases with
    | zero =>
      refine ⟨n,nr.trans (Nat.le_succ _),v,?_⟩
      intro f O hO sf q hq
      simpa only [actualCorrectionDirectionalJet,wd,Fin.cases_zero] using V f hO sf q hq
    | succ i =>
      refine ⟨n+1,Nat.succ_le_succ nr,Fin.cons (d i) v,?_⟩
      intro f O hO sf q hq
      have ev : (fun x=>actualCorrectionDirectionalJet d r f x (Fin.tail w)) =ᶠ[𝓝 q]
          (fun x=>iteratedFDeriv ℝ n f x v) :=
        (show ∀ᶠ x in 𝓝 q,x∈O from hO.mem_nhds hq).mono fun x hx=> V f hO sf x hx
      have D := ((sf q hq).contDiffAt (hO.mem_nhds hq)).differentiableAt_iteratedFDeriv
        (m:=n) (by simp : (n:ℕ∞ω)<∞)
      rw [actualCorrectionDirectionalJet,wd,Fin.cases_succ,
        ev.fderiv_eq,D.iteratedFDeriv_succ_apply_left']
      simp

def physicalFrechetObservation (L : Site H) (n : ℕ) {K O : Set H}
    (hK : K⊆O) (hO : IsOpen O) (X : ContDiffOn ℝ ∞ L.X O) (R : ContDiffOn ℝ ∞ L.R O) :
    C(K,ContinuousMultilinearMap ℝ (fun _ : Fin n=>H) CorrectionProfileBase) :=
  ⟨fun x=>iteratedFDeriv ℝ n (fun y=>(L.X y,L.R y)) x,
    continuousOn_iff_continuous_domRestrict.mp
      ((ContinuousOn.continuousOn_iteratedFDeriv (X.prodMk R) hO (by simp)).mono hK)⟩

/-- The genuine directional ring observation is continuous in the usual
chartwise compact-open C⁴ topology, not a special extra joint continuity
assumption on the corrected coefficients. This proof uses the actual C⁴
readings of (X,R), which are unaffected by restricting to the admissible
twisted-section subspace. -/
theorem original_actual_physical_jet_continuous_from_C4
    {B : Type*} [TopologicalSpace B] (L : B→Site H)
    (d : Fin 4→H) (sameD : ∀ b,(L b).d=d)
    {K O : Set H} (kc : IsCompact K) (hK : K⊆O) (hO : IsOpen O)
    (X : ∀ b,ContDiffOn ℝ ∞ (L b).X O) (R : ∀ b,ContDiffOn ℝ ∞ (L b).R O)
    (classicalC4 : ∀ n≤4,Continuous (fun b=>(L b).physicalFrechetObservation n hK hO (X b) (R b))) :
    Continuous (fun b=>(L b).physicalFourthJetOn hK hO (X b) (R b)) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp kc
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply continuous_pi
  intro w
  obtain ⟨n,n4,v,V⟩ := directional_jet_is_iteratedFrechet (E:=CorrectionProfileBase) d 4 w
  have eval : Continuous (fun z : B×K =>
      (L z.1).physicalFrechetObservation n hK hO (X z.1) (R z.1) z.2) :=
    continuous_eval.comp (((classicalC4 n n4).comp continuous_fst).prodMk continuous_snd)
  have F := (continuous_eval_const v).comp eval
  convert F using 1
  funext z
  change actualCorrectionDirectionalJet (L z.1).d 4
    (fun y=>((L z.1).X y,(L z.1).R y)) z.2 w = _
  rw [sameD z.1]
  exact V _ hO ((X z.1).prodMk (R z.1)) z.2 (hK z.2.2)

#print axioms directional_jet_is_iteratedFrechet
#print axioms original_actual_physical_jet_continuous_from_C4
end SAQG.Sections.Gravity.MaterialGramConnection.Moving9.Site
