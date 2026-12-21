import Gravity.MaterialActualMetricRightInverseSupport
import Gravity.MaterialSmoothCofactorArray

/-! The very same explicit metric test is smooth from smooth
coefficients and the measured strict geometric minors. Its own
differentiability is derived rather than added as a premise. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Matrix Set Filter
open scoped Matrix Matrix.Norms.Operator Topology BigOperators ContDiff
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def SmoothMaterialTangent (Y : H→Tangent) (q : H) : Prop :=
  (∀ i,ContDiffAt ℝ ∞ (fun x=>(Y x).1 i) q) ∧ ContDiffAt ℝ ∞ (fun x=>(Y x).2) q

theorem AnalyticTangent.smoothMaterialTangent {Y : H→Tangent} {q : H} (h : AnalyticTangent Y q) :
    SmoothMaterialTangent Y q :=
  ⟨fun i=>(h.1 i).contDiffAt.of_le le_top,h.2.contDiffAt.of_le le_top⟩

theorem SmoothMaterialTangent.differentiableMaterialTest {Y : H→Tangent} {q : H}
    (h : SmoothMaterialTangent Y q) : DifferentiableMaterialTest Y q :=
  ⟨fun i=>(h.1 i).differentiableAt (by simp),h.2.differentiableAt (by simp)⟩

private theorem smoothScaledTangentSum {n : Type*} [Fintype n]
    (a : H→n→ℝ) (V : n→H→Tangent) (q : H)
    (ha : ∀ j,ContDiffAt ℝ ∞ (fun x=>a x j) q)
    (hV : ∀ j,SmoothMaterialTangent (V j) q) :
    SmoothMaterialTangent (fun x=>∑ j,a x j • V j x) q := by
  refine ⟨fun i=>?_,?_⟩
  · have eq : (fun x : H=>(∑ j,a x j • V j x).1 i)=
        fun x=>∑ j,a x j*(V j x).1 i := by
      funext x
      let L : Tangent→ₗ[ℝ]ℝ := (LinearMap.proj i).comp (LinearMap.fst ℝ Laboratory M3)
      change L (∑ j,a x j • V j x)=_
      rw [map_sum]
      exact Finset.sum_congr rfl (fun j _=>L.map_smul (a x j) (V j x))
    rw [eq]
    exact ContDiffAt.sum (s:=Finset.univ) (fun j _=>(ha j).mul ((hV j).1 i))
  · have eq : (fun x : H=>(∑ j,a x j • V j x).2)=
        fun x=>∑ j,a x j • (V j x).2 := by
      funext x
      let L : Tangent→ₗ[ℝ]M3 := LinearMap.snd ℝ Laboratory M3
      change L (∑ j,a x j • V j x)=_
      rw [map_sum]
      exact Finset.sum_congr rfl (fun j _=>L.map_smul (a x j) (V j x))
    rw [eq]
    exact ContDiffAt.sum (s:=Finset.univ) (fun j _=>(ha j).smul ((hV j).2))

theorem actualMaterialGram_smooth_rows
    (κ : ℝ) {F : H→Laboratory} {U Ui : H→M3} {q : H}
    (h : AnalyticFieldAt F U Ui q) (d : Fin 4→H) :
    MaterialSmoothRows (actualMaterialGramArray κ F U Ui d) q := by
  intro i j
  exact (targetPair_analytic κ (targetVelocity_analytic h.lab h.compact h.inverse (d i))
    (targetVelocity_analytic h.lab h.compact h.inverse (d j))).contDiffAt.of_le le_top

private theorem smoothFirstKind
    (κ : ℝ) {F : H→Laboratory} {U Ui : H→M3} {q : H}
    (h : AnalyticFieldAt F U Ui q) (d : Fin 4→H) (k i j : Fin 4) :
    ContDiffAt ℝ ∞ (materialFirstKind κ F U Ui (d k) (d i) (d j)) q := by
  let M := actualMaterialGramArray κ F U Ui d
  have G := actualMaterialGram_smooth_rows κ h d
  have A := original_material_smooth_scalar_partial (G k j) (d i)
  have B := original_material_smooth_scalar_partial (G k i) (d j)
  have C := original_material_smooth_scalar_partial (G i j) (d k)
  exact ((A.add B).sub C).div_const 2

theorem original_actual_raised_symbols_smooth
    (κ : ℝ) {F : H→Laboratory} {U Ui : H→M3} {q : H}
    (h : AnalyticFieldAt F U Ui q) (d : Fin 4→H)
    (hg : (actualMaterialGramArray κ F U Ui d q).det≠0) :
    ∀ k i j,ContDiffAt ℝ ∞ (fun x=>actualMaterialRaisedSymbols κ F U Ui d x k i j) q := by
  have D := (actualMaterialGram_smooth_rows κ h d).inv hg
  intro k i j
  unfold actualMaterialRaisedSymbols
  exact ContDiffAt.sum (s:=Finset.univ) (fun ℓ _=>(D ℓ k).mul (smoothFirstKind κ h d ℓ i j))

private theorem smoothTiedTangentVariation
    (κ : ℝ) {F : H→Laboratory} {U Ui : H→M3} {q : H}
    (h : AnalyticFieldAt F U Ui q) (d : Fin 4→H) (ξ : H→Fin 4→ℝ)
    (hξ : ∀ i,ContDiffAt ℝ ∞ (fun x=>ξ x i) q) (i j : Fin 4) :
    ContDiffAt ℝ ∞ (materialTangentMetricVariation κ F U Ui d ξ i j) q := by
  have G := actualMaterialGram_smooth_rows κ h d
  have L (a : Fin 4) : ContDiffAt ℝ ∞ (loweredMaterialDisplacement κ F U Ui d ξ a) q := by
    unfold loweredMaterialDisplacement
    exact ContDiffAt.sum (s:=Finset.univ) (fun k _=>(hξ k).mul (G k a))
  have Q :
      ContDiffAt ℝ ∞ (fun x=>∑ k,ξ x k*materialFirstKind κ F U Ui (d k) (d i) (d j) x) q :=
    ContDiffAt.sum (s:=Finset.univ) (fun k _=>(hξ k).mul (smoothFirstKind κ h d k i j))
  exact ((original_material_smooth_scalar_partial (L j) (d i)).add
    (original_material_smooth_scalar_partial (L i) (d j))).sub (contDiffAt_const.mul Q)

private theorem smoothNormalCorrection
    (κ : ℝ) {F : H→Laboratory} {U Ui : H→M3} {q : H}
    (hF : AnalyticFieldAt F U Ui q) (d : Fin 4→H) (N : H→Fin 9→Tangent)
    (ξ : H→Fin 4→ℝ) (h : H→MaterialSmallMatrix)
    (hn : ∀ i,AnalyticTangent (fun x=>N x i) q)
    (hξ : ∀ i,ContDiffAt ℝ ∞ (fun x=>ξ x i) q)
    (hS : MaterialSmoothRows h q)
    (hr : (actualMaterialNineNormalMatrix κ F U Ui q d (N q)).det≠0) :
    SmoothMaterialTangent (actualMaterialGeometricNormalCorrection κ F U Ui d N ξ h) q := by
  let M := fun x=>actualMaterialNineNormalMatrix κ F U Ui x d (N x)
  have ms : MaterialSmoothRows M q := by
    intro i j
    have hB := secondForm_analytic hF.lab hF.compact hF.inverse
      (d (materialNineMetricPair i).1) (d (materialNineMetricPair i).2)
    change ContDiffAt ℝ ∞ (fun x=>-2*targetPair κ (N x j) (secondForm F U Ui
      (d (materialNineMetricPair i).1) (d (materialNineMetricPair i).2) x)) q
    exact contDiffAt_const.mul ((targetPair_analytic κ (hn j) hB).contDiffAt.of_le le_top)
  let R := fun x i=>h x (materialNineMetricPair i).1 (materialNineMetricPair i).2 -
    materialTangentMetricVariation κ F U Ui d ξ (materialNineMetricPair i).1 (materialNineMetricPair i).2 x
  have rs (i : Fin 9) : ContDiffAt ℝ ∞ (fun x=>R x i) q :=
    (hS _ _).sub (smoothTiedTangentVariation κ hF d ξ hξ _ _)
  change SmoothMaterialTangent (fun x=>∑ k,((M x)⁻¹ *ᵥ R x) k • N x k) q
  exact smoothScaledTangentSum _ (fun k x=>N x k) q ((ms.inv hr).mulVec rs)
    (fun k=>(hn k).smoothMaterialTangent)

theorem original_actual_local_metric_test_is_smooth
    (κ : ℝ) {F : H→Laboratory} {U Ui : H→M3} {q : H}
    (hF : AnalyticFieldAt F U Ui q) (d : Fin 4→H) (N : H→Fin 9→Tangent)
    (C h : H→MaterialSmallMatrix)
    (hN : ∀ i,AnalyticTangent (fun x=>N x i) q)
    (hC : MaterialSmoothRows C q) (hH : MaterialSmoothRows h q)
    (hC0 : (C q).det≠0) (hG : (actualMaterialGramArray κ F U Ui d q).det≠0)
    (hr : (actualMaterialNineNormalMatrix κ F U Ui q d (N q)).det≠0)
    (hCurl : let Γ := actualMaterialRaisedSymbols κ F U Ui d
      materialCurlSquare (d 0) (fun i=>d i.succ)
        (fun x=>actualMaterialDensityOmega d C Γ x 0)
        (fun i x=>actualMaterialDensityOmega d C Γ x i.succ) q≠0) :
    SmoothMaterialTangent (actualMaterialLocalMetricTest κ F U Ui d N C h) q := by
  let Γ := actualMaterialRaisedSymbols κ F U Ui d
  let f := actualMaterialPrescribedHalfTrace C h
  let X := actualMaterialScalarLift d C Γ f
  let ξ := actualMaterialRaisedTangent κ F U Ui d X
  have hf : ContDiffAt ℝ ∞ f q := by
    unfold f actualMaterialPrescribedHalfTrace
    apply ContDiffAt.div_const
    exact ContDiffAt.sum (s:=Finset.univ) (fun i _=>ContDiffAt.sum (s:=Finset.univ)
      (fun j _=>(hC i j).mul (hH i j)))
  have hX : ∀ i,ContDiffAt ℝ ∞ (fun x=>X x i) q :=
    original_actual_smooth_material_scalar_lift d C Γ f q hC hC0
      (original_actual_raised_symbols_smooth κ hF d hG) hf hCurl
  have hξ : ∀ i,ContDiffAt ℝ ∞ (fun x=>ξ x i) q :=
    ((actualMaterialGram_smooth_rows κ hF d).inv hG).mulVec hX
  let Ax := fun x=>∑ k,ξ x k • targetVelocity F U Ui (d k) x
  let Nor := actualMaterialGeometricNormalCorrection κ F U Ui d N ξ h
  have hAx : SmoothMaterialTangent Ax q :=
    smoothScaledTangentSum ξ _ q hξ (fun k=>
      (targetVelocity_analytic hF.lab hF.compact hF.inverse (d k)).smoothMaterialTangent)
  have hNor : SmoothMaterialTangent Nor q := smoothNormalCorrection κ hF d N ξ h hN hξ hH hr
  exact ⟨fun i=>(hAx.1 i).add (hNor.1 i),hAx.2.add hNor.2⟩

#print axioms actualMaterialGram_smooth_rows
#print axioms original_actual_raised_symbols_smooth
#print axioms original_actual_local_metric_test_is_smooth
end SAQG.Sections.Gravity.MaterialGramConnection
