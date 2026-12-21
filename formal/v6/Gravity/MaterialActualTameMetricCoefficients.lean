import Gravity.MaterialActualTameMetricExpression

/-! Smoothness of the actual coefficient list, including the genuine
C cofactor, underlying induced Gram and normal pivot, and protected
curl ratio. Every condition is on the same open physical tube. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Matrix Filter
open scoped BigOperators Topology ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open MaterialLinearExpression

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def actualMetricCurlDenominator (d : Fin 4→H) (C : H→MaterialSmallMatrix)
    (Γ : MaterialSymbols H) (q : H) : ℝ :=
  let Ω := actualMaterialDensityOmega d C Γ
  materialCurlSquare (d 0) (fun j=>d j.succ)
    (fun x=>Ω x 0) (fun j x=>Ω x j.succ) q

structure ActualMetricExpressionCoefficientData
    (κ : ℝ) (F : H→Laboratory) (U Ui : H→M3) (d : Fin 4→H)
    (N : H→Fin 9→Tangent) (C : H→MaterialSmallMatrix) (ell : Tangent→L[ℝ]ℝ)
    (O : Set H) : Prop where
  trace : ∀ i j, ContDiffOn ℝ ∞ (fun x=>C x i j) O
  invC : ∀ i j, ContDiffOn ℝ ∞ (fun x=>(C x)⁻¹ i j) O
  invGram : ∀ i j, ContDiffOn ℝ ∞ (fun x=>(actualMaterialGramArray κ F U Ui d x)⁻¹ i j) O
  invNormal : ∀ i j, ContDiffOn ℝ ∞ (fun x=>(actualMaterialNineNormalMatrix κ F U Ui x d (N x))⁻¹ i j) O
  Γ : ∀ k i j, ContDiffOn ℝ ∞ (fun x=>actualMaterialRaisedSymbols κ F U Ui d x k i j) O
  density : ∀ i, ContDiffOn ℝ ∞ (fun x=>actualMaterialDensityOmega d C (actualMaterialRaisedSymbols κ F U Ui d) x i) O
  ratio : ∀ i, ContDiffOn ℝ ∞ (actualMetricCurlRatio d C (actualMaterialRaisedSymbols κ F U Ui d) i) O
  tangentFrame : ∀ i, ContDiffOn ℝ ∞ (fun x=>ell (targetVelocity F U Ui (d i) x)) O
  normalFrame : ∀ i, ContDiffOn ℝ ∞ (fun x=>ell (N x i)) O

theorem actualMetricExpression_coefficients_smooth
    (κ : ℝ) (F : H→Laboratory) (U Ui : H→M3) (d : Fin 4→H)
    (N : H→Fin 9→Tangent) (C : H→MaterialSmallMatrix) (ell : Tangent→L[ℝ]ℝ)
    (O : Set H) (A : ActualMetricExpressionCoefficientData κ F U Ui d N C ell O) :
    SmoothCoefficients O (actualMetricScalarLiftExpression κ F U Ui d N C ell) := by
  let Γ := actualMaterialRaisedSymbols κ F U Ui d
  have t : SmoothCoefficients O (actualMetricTraceExpression C) :=
    ⟨contDiffOn_const,smoothCoefficients_finSum _ _ _ (fun i=>
      smoothCoefficients_finSum _ _ _ (fun j=>⟨A.trace i j,True.intro⟩))⟩
  have p (i : Fin 3) : SmoothCoefficients O (.scale (actualMetricCurlRatio d C Γ i)
      (actualMetricTraceExpression C)) := ⟨A.ratio i,t⟩
  have W (i : Fin 4) : SmoothCoefficients O (actualMetricCurrentExpression d C Γ i) := by
    cases i using Fin.cases with
    | zero => exact smoothCoefficients_finSum _ _ _ (fun j=>⟨p j,⟨A.density j.succ,p j⟩⟩)
    | succ j => exact ⟨contDiffOn_const,⟨p j,⟨A.density 0,p j⟩⟩⟩
  have X (i : Fin 4) : SmoothCoefficients O (actualMetricLoweredExpression d C Γ i) :=
    smoothCoefficients_finSum _ _ _ (fun j=>⟨A.invC i j,W j⟩)
  have Xt (i j : Fin 4) : SmoothCoefficients O (actualMetricCovariantExpression d C Γ i j) :=
    ⟨X j,⟨contDiffOn_const,smoothCoefficients_finSum _ _ _ (fun l=>⟨A.Γ l i j,X l⟩)⟩⟩
  have R (i : Fin 9) : SmoothCoefficients O (actualMetricResidualExpression d C Γ i) :=
    ⟨True.intro,⟨contDiffOn_const,⟨Xt _ _,Xt _ _⟩⟩⟩
  refine ⟨smoothCoefficients_finSum _ _ _ (fun i=>⟨A.tangentFrame i,?_⟩),
    smoothCoefficients_finSum _ _ _ (fun i=>⟨A.normalFrame i,?_⟩)⟩
  · exact smoothCoefficients_finSum _ _ _ (fun j=>⟨A.invGram i j,X j⟩)
  · exact smoothCoefficients_finSum _ _ _ (fun j=>⟨A.invNormal i j,R j⟩)

private theorem material_analytic_tangent_comp
    (ell : Tangent→L[ℝ]ℝ) {E : H→Tangent} {q : H} (h : AnalyticTangent E q) :
    ContDiffAt ℝ ∞ (fun x=>ell (E x)) q := by
  have h₁ : AnalyticAt ℝ (fun x=>(E x).1) q := analyticAt_pi_iff.2 h.1
  have hE : AnalyticAt ℝ E q := h₁.prod h.2
  exact ((ell.analyticAt _).comp hE).contDiffAt.of_le le_top

theorem original_computed_metric_expression_coefficients
    (κ : ℝ) (F : H→Laboratory) (U Ui : H→M3) (d : Fin 4→H)
    (N : H→Fin 9→Tangent) (ell : Tangent→L[ℝ]ℝ) (O : Set H)
    (aF : ∀ q∈O,AnalyticFieldAt F U Ui q)
    (aN : ∀ q∈O,∀ i,AnalyticTangent (fun x=>N x i) q)
    (gRank : ∀ q∈O,(actualMaterialGramArray κ F U Ui d q).det≠0)
    (nRank : ∀ q∈O,(actualMaterialNineNormalMatrix κ F U Ui q d (N q)).det≠0) :
    let C := fun x=>actualMaterialMissingArray κ F U Ui x d (N x)
    (∀ q∈O,(C q).det≠0) →
    (∀ q∈O,actualMetricCurlDenominator d C (actualMaterialRaisedSymbols κ F U Ui d) q≠0) →
    ActualMetricExpressionCoefficientData κ F U Ui d N C ell O := by
  intro C cRank curl
  let g := actualMaterialGramArray κ F U Ui d
  let M := fun x=>actualMaterialNineNormalMatrix κ F U Ui x d (N x)
  let Γ := actualMaterialRaisedSymbols κ F U Ui d
  let Ω := actualMaterialDensityOmega d C Γ
  have hC (q : H) (hq : q∈O) : MaterialSmoothRows C q :=
    original_actual_computed_C_is_smooth κ (aF q hq) d N (aN q hq) (nRank q hq)
  have hg (q : H) (hq : q∈O) : MaterialSmoothRows g q := by
    intro i j
    have hqF := aF q hq
    exact ((targetPair_analytic κ (targetVelocity_analytic hqF.lab hqF.compact hqF.inverse (d i))
      (targetVelocity_analytic hqF.lab hqF.compact hqF.inverse (d j))).contDiffAt.of_le le_top)
  have hM (q : H) (hq : q∈O) : MaterialSmoothRows M q := by
    intro i j
    have hqF := aF q hq
    have B := secondForm_analytic hqF.lab hqF.compact hqF.inverse
      (d (materialNineMetricPair i).1) (d (materialNineMetricPair i).2)
    change ContDiffAt ℝ ∞ (fun x=>-2*targetPair κ (N x j)
      (secondForm F U Ui (d (materialNineMetricPair i).1) (d (materialNineMetricPair i).2) x)) q
    exact contDiffAt_const.mul ((targetPair_analytic κ (aN q hq j) B).contDiffAt.of_le le_top)
  have hΓ (q : H) (hq : q∈O) :=
    original_actual_raised_symbols_smooth κ (aF q hq) d (gRank q hq)
  have hΩ (q : H) (hq : q∈O) :=
    original_actual_smooth_material_density_Omega d C Γ q (hC q hq) (cRank q hq) (hΓ q hq)
  refine ⟨fun i j q hq=>(hC q hq i j).contDiffWithinAt,
    fun i j q hq=>((hC q hq).inv (cRank q hq) i j).contDiffWithinAt,
    fun i j q hq=>((hg q hq).inv (gRank q hq) i j).contDiffWithinAt,
    fun i j q hq=>((hM q hq).inv (nRank q hq) i j).contDiffWithinAt,
    fun k i j q hq=>(hΓ q hq k i j).contDiffWithinAt,
    fun i q hq=>(hΩ q hq i).contDiffWithinAt,?_,?_,?_⟩
  · intro i q hq
    have A (j : Fin 3) : ContDiffAt ℝ ∞
        (materialActualCurl (d 0) (d j.succ) (fun x=>Ω x 0) (fun x=>Ω x j.succ)) q :=
      (original_material_smooth_scalar_partial (hΩ q hq j.succ) (d 0)).sub
      (original_material_smooth_scalar_partial (hΩ q hq 0) (d j.succ))
    have den : ContDiffAt ℝ ∞ (actualMetricCurlDenominator d C Γ) q :=
      ContDiffAt.sum (s:=Finset.univ) (fun j _=>(A j).pow 2)
    exact ((A i).div den (curl q hq)).contDiffWithinAt
  · intro i q hq
    have hqF := aF q hq
    exact (material_analytic_tangent_comp ell
       (targetVelocity_analytic hqF.lab hqF.compact hqF.inverse (d i))).contDiffWithinAt
  · intro i q hq
    exact (material_analytic_tangent_comp ell (aN q hq i)).contDiffWithinAt

#print axioms actualMetricExpression_coefficients_smooth
#print axioms original_computed_metric_expression_coefficients
end SAQG.Sections.Gravity.MaterialGramConnection
