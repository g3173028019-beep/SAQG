import Gravity.Section09ActualCorrectionFixedKernel

/-! Using the same native directional jet after a genuine finite-dimensional
chart re-expression. In particular a lifted local angle can enter a fixed
smooth reconstruction (e.g. the seam untwisting) without becoming a
periodic unknown or a derivative estimate hypothesis. -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace SAQG.Sections.Gravity.MaterialGramConnection

variable {H E F : Type*}
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def correctionNativeChartJet (B : E→F) :
    (r : ℕ)→CorrectionJet E r→CorrectionJet F r
  | 0,J,_ => B (J (fun _=>0))
  | r+1,J,j => Fin.cases
      (correctionNativeChartJet B r (correctionJetValue J) (Fin.tail j))
      (fun i=>correctionDifferentiateOuter (fun a=>correctionNativeChartJet B r a (Fin.tail j)) i J)
      (j 0)

def correctionNativeChartJetDomain (D : Set E) : (r : ℕ)→Set (CorrectionJet E r)
  | 0 => (fun J=>J (fun _=>0)) ⁻¹' D
  | r+1 => correctionJetValue ⁻¹' correctionNativeChartJetDomain D r

theorem original_native_chart_jet_domain_open (D : Set E) (hD : IsOpen D) (r : ℕ) :
    IsOpen (correctionNativeChartJetDomain D r) := by
  induction r with
  | zero =>
    exact hD.preimage (contDiff_apply (n:=∞) ℝ (fun _ : Fin 0→Fin 5=>E) (fun _=>0)).continuous
  | succ r ih =>
    exact ih.preimage (correction_jet_value_smooth r).continuous

theorem original_native_chart_jet_smooth (B : E→F) {D : Set E}
    (hD : IsOpen D) (sB : ContDiffOn ℝ ∞ B D) (r : ℕ) :
    ContDiffOn ℝ ∞ (correctionNativeChartJet B r) (correctionNativeChartJetDomain D r) := by
  induction r with
  | zero =>
    apply contDiffOn_pi.mpr
    intro _
    exact sB.comp (contDiff_apply ℝ (fun _ : Fin 0→Fin 5=>E) (fun _=>0)).contDiffOn
      (fun _ ha=>ha)
  | succ r ih =>
    apply contDiffOn_pi.mpr
    intro j
    let Y := fun a=>correctionNativeChartJet B r a (Fin.tail j)
    have S : ContDiffOn ℝ ∞ Y (correctionNativeChartJetDomain D r) := contDiffOn_pi.mp ih _
    unfold correctionNativeChartJet
    cases hj : j 0 using Fin.cases with
    | zero =>
      simp only [hj,Fin.cases_zero]
      change ContDiffOn ℝ ∞ (Y ∘ correctionJetValue) (correctionNativeChartJetDomain D (r+1))
      exact S.comp
        (correction_jet_value_smooth r).contDiffOn
        (show MapsTo correctionJetValue (correctionNativeChartJetDomain D (r+1))
          (correctionNativeChartJetDomain D r) from fun _ h=>h)
    | succ i =>
      simp only [hj,Fin.cases_succ]
      change ContDiffOn ℝ ∞ (correctionDifferentiateOuter Y i) (correctionJetValue ⁻¹' correctionNativeChartJetDomain D r)
      exact original_correction_differentiate_outer_smooth r Y i
        (original_native_chart_jet_domain_open D hD r) S

theorem original_actual_native_chart_jet_domain (d : Fin 4→H) (X : H→E)
    {D : Set E} {O : Set H} (inside : MapsTo X O D) (r : ℕ) :
    MapsTo (actualCorrectionDirectionalJet d r X) O (correctionNativeChartJetDomain D r) := by
  induction r with
  | zero => exact fun _ hq=>inside hq
  | succ r ih =>
    intro q hq
    change correctionJetValue (actualCorrectionDirectionalJet d (r+1) X q)∈
      correctionNativeChartJetDomain D r
    rw [original_actual_directional_jet_value]
    exact ih hq

theorem original_actual_native_chart_jet_exact (d : Fin 4→H)
    (X : H→E) (Y : H→F) (B : E→F) {D : Set E} {O : Set H}
    (hD : IsOpen D) (sB : ContDiffOn ℝ ∞ B D)
    (hO : IsOpen O) (sX : ContDiffOn ℝ ∞ X O) (inside : MapsTo X O D)
    (value : EqOn Y (B ∘ X) O) (r : ℕ) :
    EqOn (actualCorrectionDirectionalJet d r Y)
      (correctionNativeChartJet B r ∘ actualCorrectionDirectionalJet d r X) O := by
  induction r with
  | zero =>
    intro q hq
    funext _
    exact value hq
  | succ r ih =>
    intro q hq
    funext j
    let J := actualCorrectionDirectionalJet d (r+1) X q
    let wr := Fin.tail j
    let Yj := fun a=>correctionNativeChartJet B r a wr
    cases hj : j 0 using Fin.cases with
    | zero =>
      simp only [Function.comp_apply,actualCorrectionDirectionalJet,correctionNativeChartJet,hj,Fin.cases_zero]
      have Xv := original_actual_directional_jet_value d X r q
      change actualCorrectionDirectionalJet d r Y q wr=Yj (correctionJetValue J)
      rw [show correctionJetValue J=actualCorrectionDirectionalJet d r X q from Xv]
      exact congrFun (ih hq) wr
    | succ i =>
      simp only [Function.comp_apply,actualCorrectionDirectionalJet,correctionNativeChartJet,hj,Fin.cases_succ]
      change fderiv ℝ (fun x=>actualCorrectionDirectionalJet d r Y x wr) q (d i)=
        correctionDifferentiateOuter Yj i J
      have S : ContDiffOn ℝ ∞ Yj (correctionNativeChartJetDomain D r) :=
        contDiffOn_pi.mp (original_native_chart_jet_smooth B hD sB r) _
      have Q := original_actual_native_chart_jet_domain d X inside r hq
      have B' := (S _ Q).contDiffAt ((original_native_chart_jet_domain_open D hD r).mem_nhds Q)
      exact (original_actual_correction_finite_jet_chain d X r i Yj _ hO sX
        (fun _ hq=>congrFun (ih hq) wr) hq (B'.differentiableAt (by simp))).symm

open FixedCorrectionKernel

def FixedCorrectionKernel.throughChart {r : ℕ} (K : FixedCorrectionKernel F r)
    (B : E→F) (D : Set E) (hD : IsOpen D) (sB : ContDiffOn ℝ ∞ B D) :
    FixedCorrectionKernel E r := by
  let V := correctionNativeChartJet B r
  let O := correctionNativeChartJetDomain D r
  have hO := original_native_chart_jet_domain_open D hD r
  have S := original_native_chart_jet_smooth B hD sB r
  exact ⟨K.read ∘ V,O ∩ V ⁻¹' K.domain,
    S.continuousOn.isOpen_inter_preimage hO K.open_domain,
    K.smooth.comp (S.mono inter_subset_left) (fun _ h=>h.2)⟩

theorem FixedCorrectionKernel.throughChart_registers {r : ℕ} (K : FixedCorrectionKernel F r)
    (B : E→F) {D : Set E} (hD : IsOpen D) (sB : ContDiffOn ℝ ∞ B D)
    {d : Fin 4→H} {X : H→E} {Y : H→F} {O : Set H} {f : H→ℝ}
    (hO : IsOpen O) (sX : ContDiffOn ℝ ∞ X O) (inside : MapsTo X O D)
    (value : EqOn Y (B ∘ X) O) (R : K.Registers d Y O f) :
    (K.throughChart B D hD sB).Registers d X O f := by
  have E := original_actual_native_chart_jet_exact d X Y B hD sB hO sX inside value r
  have I := original_actual_native_chart_jet_domain d X inside r
  refine ⟨?_,?_⟩
  · intro q hq
    refine ⟨I hq,?_⟩
    change correctionNativeChartJet B r (actualCorrectionDirectionalJet d r X q)∈K.domain
    rw [←show actualCorrectionDirectionalJet d r Y q=
      correctionNativeChartJet B r (actualCorrectionDirectionalJet d r X q) from E hq]
    exact R.1 hq
  · intro q hq
    change f q=K.read (correctionNativeChartJet B r (actualCorrectionDirectionalJet d r X q))
    rw [←show actualCorrectionDirectionalJet d r Y q=
      correctionNativeChartJet B r (actualCorrectionDirectionalJet d r X q) from E hq]
    exact R.2 hq

#print axioms original_actual_native_chart_jet_exact
#print axioms FixedCorrectionKernel.throughChart_registers
end SAQG.Sections.Gravity.MaterialGramConnection
