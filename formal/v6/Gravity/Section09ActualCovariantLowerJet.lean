import Gravity.Section09ActualCutJetOperators
import Gravity.MaterialGramConnection

/-! Actual covariant lower B-readouts on the visited open initial cut.
A transverse derivative costs no temporal jet, a temporal derivative
costs one. Thus all second derivatives required on the mixed/spatial
Cramer matrix match under the actual Cauchy agreement through order 3,
whereas B_tt can change at second temporal order. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.AnalyticCK SAQG.Quantum.CompactReference SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.MaterialSecondJets
open Set
open scoped ContDiff Matrix.Norms.Operator
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1250000
variable {W A : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]

inductive MaterialCutDir (W : Type*)
  | temporal : MaterialCutDir W
  | spatial : W→MaterialCutDir W

def MaterialCutDir.coord : MaterialCutDir W→TX W
  | .temporal => eₜ
  | .spatial v => (0,v)

def MaterialCutDir.timeCost : MaterialCutDir W→ℕ
  | .temporal => 1
  | .spatial _ => 0

theorem MaterialSameCutJets.restrictOrder {S : Set W} {F G : TX W→A} {n m : ℕ}
    (low : MaterialSameCutJets S F G n) (le : m≤n) :
    MaterialSameCutJets S F G m :=
  fun k h x hx=>low k (h.trans le) x hx

theorem MaterialSameCutJets.physicalPartial {S : Set W} (OS : IsOpen S)
    {F G : TX W→A} {n : ℕ} (d : MaterialCutDir W)
    (low : MaterialSameCutJets S F G (n+d.timeCost))
    (aF : ∀ x∈S,AnalyticAt ℝ F (0,x)) (aG : ∀ x∈S,AnalyticAt ℝ G (0,x)) :
    MaterialSameCutJets S (fun x=>fderiv ℝ F x d.coord) (fun x=>fderiv ℝ G x d.coord) n := by
  cases d with
  | temporal => exact low.temporal aF aG
  | spatial v => exact low.spatial OS v aF aG

private theorem partialAnalytic {F : TX W→A} {q : TX W} (a : AnalyticAt ℝ F q)
    (d : TX W) : AnalyticAt ℝ (fun x=>fderiv ℝ F x d) q :=
  (ContinuousLinearMap.applyₗ A (RingHom.id ℝ) d).analyticAt _ |>.comp a.fderiv

theorem original_actual_lie_rate_lower_cut_jets {S : Set W} (OS : IsOpen S) (n : ℕ)
    (U Ui V Vi : TX W→M3) (d : MaterialCutDir W)
    (u : MaterialSameCutJets S U V (n+d.timeCost))
    (iu : MaterialSameCutJets S Ui Vi n)
    (aU : ∀ x∈S,AnalyticAt ℝ U (0,x)) (aUi : ∀ x∈S,AnalyticAt ℝ Ui (0,x))
    (aV : ∀ x∈S,AnalyticAt ℝ V (0,x)) (aVi : ∀ x∈S,AnalyticAt ℝ Vi (0,x)) :
    MaterialSameCutJets S (lieRate U Ui d.coord) (lieRate V Vi d.coord) n := by
  have h := iu.prod (u.physicalPartial OS d aU aV) aUi aVi
    (fun x hx=>partialAnalytic (aU x hx) d.coord) (fun x hx=>partialAnalytic (aV x hx) d.coord)
  exact h.comp (fun z : M3×M3=>z.1*z.2)
    (fun x hx=>(aUi x hx).prod (partialAnalytic (aU x hx) d.coord))
    (fun x hx=>(aVi x hx).prod (partialAnalytic (aV x hx) d.coord))
    (fun _ _=>analyticAt_fst.mul analyticAt_snd)

theorem original_actual_spatial_lab_B_lower_cut_jets {S : Set W} (OS : IsOpen S) (n : ℕ)
    (F G : TX W→Laboratory) (U Ui V Vi : TX W→M3) (a b : MaterialCutDir W) (i : Fin 5)
    (f : MaterialSameCutJets S (fun q=>F q i) (fun q=>G q i) ((n+a.timeCost)+b.timeCost))
    (aF : ∀ x∈S,AnalyticAt ℝ (fun q=>F q i) (0,x))
    (aG : ∀ x∈S,AnalyticAt ℝ (fun q=>G q i) (0,x)) :
    MaterialSameCutJets S (fun q=>(secondForm F U Ui a.coord b.coord q).1 i)
      (fun q=>(secondForm G V Vi a.coord b.coord q).1 i) n :=
  (f.physicalPartial OS b aF aG).physicalPartial OS a
    (fun x hx=>partialAnalytic (aF x hx) b.coord)
    (fun x hx=>partialAnalytic (aG x hx) b.coord)

private theorem compactCovRate_analytic_native :
    ∀ z : M3×(M3×M3),AnalyticAt ℝ (fun z : M3×(M3×M3)=>
      compactCovRate z.1 z.2.1 z.2.2) z := by
  intro z
  have j : AnalyticAt ℝ (Prod.fst : M3×(M3×M3)→M3) z := analyticAt_fst
  have v : AnalyticAt ℝ (fun p : M3×(M3×M3)=>p.2.1) z := analyticAt_fst.comp analyticAt_snd
  have dv : AnalyticAt ℝ (fun p : M3×(M3×M3)=>p.2.2) z := analyticAt_snd.comp analyticAt_snd
  exact dv.add ((analyticAt_const (v:=(1/2:ℝ))).smul ((j.mul v).sub (v.mul j)))

theorem original_actual_compact_B_lower_cut_jets {S : Set W} (OS : IsOpen S) (n : ℕ)
    (F G : TX W→Laboratory) (U Ui V Vi : TX W→M3) (a b : MaterialCutDir W)
    (u : MaterialSameCutJets S U V ((n+a.timeCost)+b.timeCost))
    (iu : MaterialSameCutJets S Ui Vi ((n+a.timeCost)+b.timeCost))
    (aU : ∀ x∈S,AnalyticAt ℝ U (0,x)) (aUi : ∀ x∈S,AnalyticAt ℝ Ui (0,x))
    (aV : ∀ x∈S,AnalyticAt ℝ V (0,x)) (aVi : ∀ x∈S,AnalyticAt ℝ Vi (0,x)) :
    MaterialSameCutJets S (fun q=>(secondForm F U Ui a.coord b.coord q).2)
      (fun q=>(secondForm G V Vi a.coord b.coord q).2) n := by
  have LA (r : MaterialCutDir W) (x : W) (hx : x∈S) :
      AnalyticAt ℝ (lieRate U Ui r.coord) (0,x) := lieRate_analytic (aU x hx) (aUi x hx) r.coord
  have LB (r : MaterialCutDir W) (x : W) (hx : x∈S) :
      AnalyticAt ℝ (lieRate V Vi r.coord) (0,x) := lieRate_analytic (aV x hx) (aVi x hx) r.coord
  have rA := original_actual_lie_rate_lower_cut_jets OS n U Ui V Vi a
    (u.restrictOrder (Nat.le_add_right _ _)) (iu.restrictOrder (by omega)) aU aUi aV aVi
  have rB := original_actual_lie_rate_lower_cut_jets OS (n+a.timeCost) U Ui V Vi b
    u (iu.restrictOrder (Nat.le_add_right _ _)) aU aUi aV aVi
  have dB := rB.physicalPartial OS a (LA b) (LB b)
  have P := (rB.restrictOrder (Nat.le_add_right _ _)).prod dB (LA b) (LB b)
    (fun x hx=>partialAnalytic (LA b x hx) a.coord) (fun x hx=>partialAnalytic (LB b x hx) a.coord)
  have Q := rA.prod P (LA a) (LB a)
    (fun x hx=>(LA b x hx).prod (partialAnalytic (LA b x hx) a.coord))
    (fun x hx=>(LB b x hx).prod (partialAnalytic (LB b x hx) a.coord))
  exact Q.comp (fun z : M3×(M3×M3)=>compactCovRate z.1 z.2.1 z.2.2)
    (fun x hx=>(LA a x hx).prod ((LA b x hx).prod (partialAnalytic (LA b x hx) a.coord)))
    (fun x hx=>(LB a x hx).prod ((LB b x hx).prod (partialAnalytic (LB b x hx) a.coord)))
    (fun _ _=>compactCovRate_analytic_native _)

#print axioms original_actual_lie_rate_lower_cut_jets
#print axioms original_actual_spatial_lab_B_lower_cut_jets
#print axioms original_actual_compact_B_lower_cut_jets
end
end SAQG.Sections.Gravity.MaterialGramConnection
