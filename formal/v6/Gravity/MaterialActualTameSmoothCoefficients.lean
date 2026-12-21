import Gravity.MaterialActualTameMetricOpen

/-! The finite coefficient estimate does not require analytic
backgrounds: the actual coefficient functions are smooth from the
literal C∞ native field and regular finite cofactor margins. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
open Matrix Set Filter
open scoped BigOperators Topology ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.MaterialSecondJets

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

structure MaterialSmoothFieldAt (F : H→Laboratory) (U Ui : H→M3) (q : H) : Prop where
  lab : ∀ i,ContDiffAt ℝ ∞ (fun x=>F x i) q
  compact : ContDiffAt ℝ ∞ U q
  inverse : ContDiffAt ℝ ∞ Ui q

private theorem cInf_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : H→E} {q : H} (h : ContDiffAt ℝ ∞ W q) (d : H) :
    ContDiffAt ℝ ∞ (fun x=>fderiv ℝ W x d) q :=
  (h.fderiv_right (by simp)).clm_apply contDiffAt_const

theorem material_smooth_target_velocity {F : H→Laboratory} {U Ui : H→M3} {q : H}
    (h : MaterialSmoothFieldAt F U Ui q) (d : H) :
    SmoothMaterialTangent (targetVelocity F U Ui d) q :=
  ⟨fun i=>cInf_fderiv_apply (h.lab i) d,h.inverse.mul (cInf_fderiv_apply h.compact d)⟩

theorem material_smooth_covariant {U Ui : H→M3} {V : H→Tangent} {q : H}
    (hU : ContDiffAt ℝ ∞ U q) (hUi : ContDiffAt ℝ ∞ Ui q)
    (hV : SmoothMaterialTangent V q) (d : H) :
    SmoothMaterialTangent (covariant U Ui V d) q := by
  refine ⟨fun i=>cInf_fderiv_apply (hV.1 i) d,?_⟩
  have J : ContDiffAt ℝ ∞ (lieRate U Ui d) q := hUi.mul (cInf_fderiv_apply hU d)
  exact (cInf_fderiv_apply hV.2 d).add
    ((contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : H=>(1/2:ℝ)) q).smul
      ((J.mul hV.2).sub (hV.2.mul J)))

theorem material_smooth_second_form {F : H→Laboratory} {U Ui : H→M3} {q : H}
    (h : MaterialSmoothFieldAt F U Ui q) (i j : H) :
    SmoothMaterialTangent (secondForm F U Ui i j) q :=
  material_smooth_covariant h.compact h.inverse (material_smooth_target_velocity h j) i

private def materialTameTrace (κ : ℝ) : M3→L[ℝ]ℝ :=
  (-κ) • (Complex.reCLM.comp (Matrix.traceLinearMap (Fin 3) ℝ ℂ).toContinuousLinearMap)

theorem material_smooth_target_pair (κ : ℝ) {V W : H→Tangent} {q : H}
    (hV : SmoothMaterialTangent V q) (hW : SmoothMaterialTangent W q) :
    ContDiffAt ℝ ∞ (fun x=>targetPair κ (V x) (W x)) q := by
  have P := (materialTameTrace κ).contDiff.contDiffAt.comp q (hV.2.mul hW.2)
  exact ((((((hV.1 0).mul (hW.1 0)).neg.add ((hV.1 1).mul (hW.1 1))).add
    ((hV.1 2).mul (hW.1 2))).add ((hV.1 3).mul (hW.1 3))).add ((hV.1 4).mul (hW.1 4))).add P

private theorem material_smooth_linear_read (ell : Tangent→L[ℝ]ℝ) {V : H→Tangent} {q : H}
    (hV : SmoothMaterialTangent V q) : ContDiffAt ℝ ∞ (fun x=>ell (V x)) q := by
  have e : ContDiffAt ℝ ∞ V q := (contDiffAt_pi.2 hV.1).prodMk hV.2
  exact ell.contDiff.contDiffAt.comp q e

theorem original_smooth_computed_metric_expression_coefficients
    (κ : ℝ) (F : H→Laboratory) (U Ui : H→M3) (d : Fin 4→H)
    (N : H→Fin 9→Tangent) (ell : Tangent→L[ℝ]ℝ) (O : Set H)
    (aF : ∀ q∈O,MaterialSmoothFieldAt F U Ui q)
    (aN : ∀ q∈O,∀ i,SmoothMaterialTangent (fun x=>N x i) q)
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
  have hg (q : H) (hq : q∈O) : MaterialSmoothRows g q := by
    intro i j
    exact material_smooth_target_pair κ (material_smooth_target_velocity (aF q hq) (d i))
      (material_smooth_target_velocity (aF q hq) (d j))
  have hB (q : H) (hq : q∈O) (a b : Fin 4) (j : Fin 9) :
      ContDiffAt ℝ ∞ (fun x=>actualMaterialNormalTensor κ F U Ui x d (N x j) a b) q :=
    contDiffAt_const.mul (material_smooth_target_pair κ (aN q hq j)
      (material_smooth_second_form (aF q hq) (d a) (d b)))
  have hM (q : H) (hq : q∈O) : MaterialSmoothRows M q := fun i j=>hB q hq _ _ j
  have hC (q : H) (hq : q∈O) : MaterialSmoothRows C q := by
    let w := fun x=>actualMaterialMissingWeights κ F U Ui x d (N x)
    have hw (j : Fin 9) : ContDiffAt ℝ ∞ (fun x=>w x j) q := by
      change ContDiffAt ℝ ∞ (fun x=>-(∑ i,(actualMaterialNormalTensor κ F U Ui x d (N x i) 0 0)*
        ((M x)⁻¹) i j)) q
      exact (ContDiffAt.sum (s:=Finset.univ)
        (fun i _=>(hB q hq 0 0 i).mul ((hM q hq).inv (nRank q hq) i j))).neg
    exact materialNineSymmetricCoefficients_smooth w q hw
  have hΓ (q : H) (hq : q∈O) (k i j : Fin 4) : ContDiffAt ℝ ∞ (fun x=>Γ x k i j) q := by
    have first (l : Fin 4) :
        ContDiffAt ℝ ∞ (materialFirstKind κ F U Ui (d l) (d i) (d j)) q := by
      exact (((original_material_smooth_scalar_partial (hg q hq l j) (d i)).add
        (original_material_smooth_scalar_partial (hg q hq l i) (d j))).sub
        (original_material_smooth_scalar_partial (hg q hq i j) (d l))).div_const 2
    exact ContDiffAt.sum (s:=Finset.univ)
      (fun l _=>((hg q hq).inv (gRank q hq) l k).mul (first l))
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
  · exact fun i q hq=>(material_smooth_linear_read ell
      (material_smooth_target_velocity (aF q hq) (d i))).contDiffWithinAt
  · exact fun i q hq=>(material_smooth_linear_read ell (aN q hq i)).contDiffWithinAt

#print axioms original_smooth_computed_metric_expression_coefficients
end SAQG.Sections.Gravity.MaterialGramConnection
