import Gravity.Section09NativeCramerFourthJoin
import Gravity.Section09ActualPairedCutJets

/-! All lower Cramer row jets follow from the actual analytic fields on the
open initial cut. The carried physical normal gauge is also evaluated at
its same lower jet, explicitly, rather than identifying arbitrary frames. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.AnalyticCK SAQG.Quantum.CompactReference
open Set
open scoped ContDiff Matrix.Norms.Operator
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

def fourthCoordinate (v : Fin 3→W) : Fin 4→MaterialCutDir W :=
  Fin.cases .temporal (fun i=>.spatial (v i))

def fourthBasis (v : Fin 3→W) (i : Fin 4) : TX W := (fourthCoordinate v i).coord

structure MaterialFourthLowerCut (S T : MaterialFourthHistoryFields (TX W)) (K : Set W) : Prop where
  FS : ∀ x∈K,AnalyticFieldAt S.F S.U S.Ui (0,x)
  FT : ∀ x∈K,AnalyticFieldAt T.F T.U T.Ui (0,x)
  NS : ∀ (i : Fin 9) (x : W),x∈K→AnalyticTangent (fun q=>S.N q i) (0,x)
  NT : ∀ (i : Fin 9) (x : W),x∈K→AnalyticTangent (fun q=>T.N q i) (0,x)
  F : ∀ i,MaterialSameCutJets K (fun q=>T.F q i) (fun q=>S.F q i) 3
  U : MaterialSameCutJets K T.U S.U 3
  Ui : MaterialSameCutJets K T.Ui S.Ui 3
  N : ∀ i,MaterialSameCutJets K (fun q=>T.N q i) (fun q=>S.N q i) 2

private theorem fourth_coordinate_cost (v : Fin 3→W) (a : Fin 4) :
    (fourthCoordinate v a).timeCost=(if a=0 then 1 else 0) := by
  induction a using Fin.cases with
  | zero => rfl
  | succ k => simp [fourthCoordinate,MaterialCutDir.timeCost]

private theorem fourth_pair_cost (v : Fin 3→W) (i : Fin 9) :
    (fourthCoordinate v (materialNineMetricPair i).1).timeCost+
      (fourthCoordinate v (materialNineMetricPair i).2).timeCost≤1 := by
  simp only [fourth_coordinate_cost]
  fin_cases i <;> decide

private theorem fourth_off_time_cost (v : Fin 3→W) (a b : Fin 4) (h : a≠0 ∨ b≠0) :
    (fourthCoordinate v a).timeCost+(fourthCoordinate v b).timeCost≤1 := by
  simp only [fourth_coordinate_cost]
  rcases h with h|h
  · rw [ite_eq_right h,zero_add]; split <;> decide
  · rw [ite_eq_right h,add_zero]; split <;> decide

private theorem fourth_basis_cost (v : Fin 3→W) (a : Fin 4) :
    (fourthCoordinate v a).timeCost≤1 := by
  rw [fourth_coordinate_cost]
  split <;> decide

private theorem fourth_lower_pair (S T : MaterialFourthHistoryFields (TX W)) {K : Set W}
    (OK : IsOpen K) (L : MaterialFourthLowerCut S T K) (κ : ℝ)
    (a b : MaterialCutDir W) (j : Fin 9) (r : ℕ)
    (hN : r≤2) (hB : r+a.timeCost+b.timeCost≤3) :
    MaterialSameCutJets K
      (fun q=> -2*targetPair κ (T.N q j) (secondForm T.F T.U T.Ui a.coord b.coord q))
      (fun q=> -2*targetPair κ (S.N q j) (secondForm S.F S.U S.Ui a.coord b.coord q)) r :=
  original_actual_pairing_lower_cut_jets κ ((L.N j).restrictOrder hN)
    (original_actual_B_lower_cut_jets OK r T.F S.F T.U T.Ui S.U S.Ui a b
      (fun i=>(L.F i).restrictOrder hB) (L.U.restrictOrder hB) (L.Ui.restrictOrder hB) L.FT L.FS)
    (L.NT j) (L.NS j)
    (fun x hx=>secondForm_analytic (L.FT x hx).lab (L.FT x hx).compact (L.FT x hx).inverse a.coord b.coord)
    (fun x hx=>secondForm_analytic (L.FS x hx).lab (L.FS x hx).compact (L.FS x hx).inverse a.coord b.coord)

theorem original_actual_native_lower_matrix_cut (S T : MaterialFourthHistoryFields (TX W))
    {K : Set W} (OK : IsOpen K) (L : MaterialFourthLowerCut S T K) (κ : ℝ) (v : Fin 3→W) (i j : Fin 9) :
    MaterialSameCutJets K (fun q=>T.normalM κ (fourthBasis v) q i j)
      (fun q=>S.normalM κ (fourthBasis v) q i j) 2 := by
  have C := fourth_pair_cost v i
  exact fourth_lower_pair S T OK L κ (fourthCoordinate v (materialNineMetricPair i).1)
    (fourthCoordinate v (materialNineMetricPair i).2) j 2 le_rfl (by omega)

theorem original_actual_native_lower_time_row_cut (S T : MaterialFourthHistoryFields (TX W))
    {K : Set W} (OK : IsOpen K) (L : MaterialFourthLowerCut S T K) (κ : ℝ) (v : Fin 3→W) (j : Fin 9) :
    MaterialSameCutJets K (fun q=>T.normalTT κ (fourthBasis v) q j)
      (fun q=>S.normalTT κ (fourthBasis v) q j) 1 :=
  fourth_lower_pair S T OK L κ .temporal .temporal j 1 (by decide) (by change (1:ℕ)+1+1≤3; decide)

theorem native_normalM_analytic (S : MaterialFourthHistoryFields (TX W)) (κ : ℝ)
    (d : Fin 4→TX W) (q : TX W) (FS : AnalyticFieldAt S.F S.U S.Ui q)
    (i j : Fin 9) (NS : AnalyticTangent (fun p=>S.N p j) q) :
    AnalyticAt ℝ (fun p=>S.normalM κ d p i j) q :=
  (analyticAt_const (v:=(-2:ℝ))).mul (targetPair_analytic κ NS
    (secondForm_analytic FS.lab FS.compact FS.inverse
      (d (materialNineMetricPair i).1) (d (materialNineMetricPair i).2)))

theorem native_normalTT_analytic (S : MaterialFourthHistoryFields (TX W)) (κ : ℝ)
    (d : Fin 4→TX W) (q : TX W) (FS : AnalyticFieldAt S.F S.U S.Ui q)
    (j : Fin 9) (NS : AnalyticTangent (fun p=>S.N p j) q) :
    AnalyticAt ℝ (fun p=>S.normalTT κ d p j) q :=
  (analyticAt_const (v:=(-2:ℝ))).mul (targetPair_analytic κ NS
    (secondForm_analytic FS.lab FS.compact FS.inverse (d 0) (d 0)))

private theorem native_arbitrary_first_partial {K : Set W} (OK : IsOpen K)
    {f g : TX W→ℝ} (aF : ∀ x∈K,AnalyticAt ℝ f (0,x))
    (aG : ∀ x∈K,AnalyticAt ℝ g (0,x)) (L : MaterialSameCutJets K f g 1)
    (x : W) (hx : x∈K) (v : TX W) : scalarPartial f v (0,x)=scalarPartial g v (0,x) := by
  have T := original_actual_cut_partial_agreement OK (.temporal : MaterialCutDir W) aF aG L hx
  have P := original_actual_cut_partial_agreement OK (.spatial v.2) aF aG
    (L.restrictOrder (by decide : (0:ℕ)≤1)) hx
  have A : v=v.1 • eₜ + (0,v.2) := by
    apply Prod.ext
    · change v.1=v.1*1+0
      ring
    · change v.2=v.1 • (0:W)+v.2
      simp
  change fderiv ℝ f (0,x) eₜ=fderiv ℝ g (0,x) eₜ at T
  change fderiv ℝ f (0,x) (0,v.2)=fderiv ℝ g (0,x) (0,v.2) at P
  change fderiv ℝ f (0,x) v=fderiv ℝ g (0,x) v
  exact (congrArg (fderiv ℝ f (0,x)) A).trans
    ((show fderiv ℝ f (0,x) (v.1 • eₜ + (0,v.2))=
      fderiv ℝ g (0,x) (v.1 • eₜ + (0,v.2)) by rw [map_add,map_add,map_smul,map_smul,T,P]).trans
      (congrArg (fderiv ℝ g (0,x)) A).symm)

theorem original_actual_native_lower_Cramer_rows (S T : MaterialFourthHistoryFields (TX W))
    {K : Set W} (OK : IsOpen K) (L : MaterialFourthLowerCut S T K)
    (κ : ℝ) (v : Fin 3→W) (x : W) (hx : x∈K) :
    let d := fourthBasis v
    let q : TX W := (0,x)
    (T.normalM κ d q=S.normalM κ d q) ∧ (T.normalTT κ d q=S.normalTT κ d q) ∧
    (∀ (w : TX W) i j,scalarPartial (fun p=>T.normalM κ d p i j) w q=
      scalarPartial (fun p=>S.normalM κ d p i j) w q) ∧
    (∀ (w : TX W) j,scalarPartial (fun p=>T.normalTT κ d p j) w q=
      scalarPartial (fun p=>S.normalTT κ d p j) w q) ∧
    (∀ a b i j,materialD₂ (fun p=>T.normalM κ d p i j) (d a) (d b) q=
      materialD₂ (fun p=>S.normalM κ d p i j) (d a) (d b) q) ∧
    (∀ a b, a≠0 ∨ b≠0 → ∀ j,materialD₂ (fun p=>T.normalTT κ d p j) (d a) (d b) q=
      materialD₂ (fun p=>S.normalTT κ d p j) (d a) (d b) q) := by
  intro d q
  have m (i j : Fin 9) := original_actual_native_lower_matrix_cut S T OK L κ v i j
  have t (j : Fin 9) := original_actual_native_lower_time_row_cut S T OK L κ v j
  have AM (i j : Fin 9) (y : W) (hy : y∈K) := native_normalM_analytic T κ d (0,y) (L.FT y hy) i j (L.NT j y hy)
  have BM (i j : Fin 9) (y : W) (hy : y∈K) := native_normalM_analytic S κ d (0,y) (L.FS y hy) i j (L.NS j y hy)
  have AT (j : Fin 9) (y : W) (hy : y∈K) := native_normalTT_analytic T κ d (0,y) (L.FT y hy) j (L.NT j y hy)
  have BT (j : Fin 9) (y : W) (hy : y∈K) := native_normalTT_analytic S κ d (0,y) (L.FS y hy) j (L.NS j y hy)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact funext (fun i=>funext (fun j=>m i j 0 (by decide) x hx))
  · exact funext (fun j=>t j 0 (by decide) x hx)
  · exact fun w i j=>native_arbitrary_first_partial OK (AM i j) (BM i j) ((m i j).restrictOrder (by decide)) x hx w
  · exact fun w j=>native_arbitrary_first_partial OK (AT j) (BT j) (t j) x hx w
  · intro a b i j
    have A := fourth_basis_cost v a
    have B := fourth_basis_cost v b
    exact original_actual_cut_second_partial_agreement OK (fourthCoordinate v a) (fourthCoordinate v b)
      (AM i j) (BM i j) ((m i j).restrictOrder (by omega)) hx
  · intro a b H j
    exact original_actual_cut_second_partial_agreement OK (fourthCoordinate v a) (fourthCoordinate v b)
      (AT j) (BT j) ((t j).restrictOrder (fourth_off_time_cost v a b H)) hx

#print axioms original_actual_native_lower_matrix_cut
#print axioms original_actual_native_lower_time_row_cut
#print axioms original_actual_native_lower_Cramer_rows
end
end SAQG.Sections.Gravity.MaterialGramConnection
