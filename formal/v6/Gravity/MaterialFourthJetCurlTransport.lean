import Gravity.MaterialCurlExceptionalCurve
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! SAQG §9 ll.2783–2795: exact finite transport from the normalized
time row of the actual residual to its three spatial curl components.
The restriction of C⁻¹ to time-zero changes is injective after dropping
the time component, with no extra Schur-complement assumption. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Filter Function Matrix
open scoped Matrix
namespace SAQG.Sections.Gravity.MaterialCurl

abbrev CurlResidual := Matrix (Fin 4) (Fin 4) ℝ
abbrev MixedNormalResponse := Matrix (Fin 3) (Fin 3) ℝ

def embedSpatial : SpatialCurl →ₗ[ℝ] (Fin 4→ℝ) where
  toFun v := Fin.cases 0 v
  map_add' a b := by ext i; cases i using Fin.cases <;> simp
  map_smul' c v := by ext i; cases i using Fin.cases <;> simp

def projectSpatial : (Fin 4→ℝ) →ₗ[ℝ] SpatialCurl where
  toFun v i := v i.succ
  map_add' _a _b := rfl
  map_smul' _c _v := rfl

@[simp] theorem embedSpatial_zero_index (x : SpatialCurl) : embedSpatial x 0=0 := rfl
@[simp] theorem embedSpatial_succ_index (x : SpatialCurl) (i : Fin 3) :
    embedSpatial x i.succ=x i := rfl

private theorem embedSpatial_injective : Function.Injective embedSpatial := by
  intro x y h
  funext i
  exact congrFun h i.succ

theorem actual_curl_projected_residual_inverse_injective
    (C : CurlResidual) (hC : C.det≠0) (time : C 0 0=1) :
    Function.Injective (fun v : SpatialCurl=>projectSpatial (C⁻¹ *ᵥ embedSpatial v)) := by
  intro u v e
  let p := C⁻¹ *ᵥ embedSpatial u
  let q := C⁻¹ *ᵥ embedSpatial v
  have ep : C *ᵥ p=embedSpatial u := by
    rw [show p=C⁻¹ *ᵥ embedSpatial u from rfl,mulVec_mulVec,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hC),one_mulVec]
  have eq : C *ᵥ q=embedSpatial v := by
    rw [show q=C⁻¹ *ᵥ embedSpatial v from rfl,mulVec_mulVec,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hC),one_mulVec]
  have hs (i : Fin 3) : p i.succ=q i.succ := congrFun e i
  have e0 : p 0=q 0 := by
    have a := congrFun ep 0
    have b := congrFun eq 0
    simp only [Matrix.mulVec,dotProduct,embedSpatial_zero_index] at a b
    rw [Fin.sum_univ_succ,time,one_mul] at a b
    have he : (∑ i : Fin 3,C 0 i.succ*p i.succ)=(∑ i : Fin 3,C 0 i.succ*q i.succ) :=
      Finset.sum_congr rfl (fun i _=>congrArg (C 0 i.succ*·) (hs i))
    rw [he] at a
    linarith only [a,b]
  have all : p=q := by
    funext i
    cases i using Fin.cases
    · exact e0
    · exact hs _
  exact embedSpatial_injective (ep.symm.trans (all ▸ eq))

/-- The two measured fourth-jet controls first change the three mixed
coefficients by -D⁻¹ projection /2, and then the spatial curl by minus
the spatial part of C⁻¹. -/
def actualFourthJetCurlLinear (C : CurlResidual) (D : MixedNormalResponse)
    (J : RingControls →ₗ[ℝ] SpatialCurl) : RingControls →ₗ[ℝ] SpatialCurl :=
  - (projectSpatial.comp (C⁻¹).mulVecLin |>.comp
      (embedSpatial.comp ((-(1/2):ℝ) • ((D⁻¹).mulVecLin.comp J))))

def actualFourthJetCurlMatrix (C : CurlResidual) (D : MixedNormalResponse)
    (J : RingControls→ₗ[ℝ]SpatialCurl) : CurlResponse :=
  LinearMap.toMatrix' (actualFourthJetCurlLinear C D J)

theorem actual_fourth_jet_curl_matrix_evaluate
    (C : CurlResidual) (D : MixedNormalResponse) (J : RingControls→ₗ[ℝ]SpatialCurl)
    (τ : RingControls) :
    actualFourthJetCurlMatrix C D J *ᵥ τ =
      -projectSpatial (C⁻¹ *ᵥ embedSpatial ((-(1/2):ℝ) • (D⁻¹ *ᵥ J τ))) := by
  rw [actualFourthJetCurlMatrix,LinearMap.toMatrix'_mulVec]
  rfl

theorem actual_fourth_jet_curl_has_rank_two
    (C : CurlResidual) (D : MixedNormalResponse) (J : RingControls→ₗ[ℝ]SpatialCurl)
    (hC : C.det≠0) (hD : D.det≠0) (time : C 0 0=1) (hJ : Function.Injective J) :
    Function.Injective (actualFourthJetCurlMatrix C D J).mulVec := by
  intro u v h
  rw [actual_fourth_jet_curl_matrix_evaluate,actual_fourth_jet_curl_matrix_evaluate] at h
  have P := actual_curl_projected_residual_inverse_injective C hC time (neg_injective h)
  have Q : D⁻¹ *ᵥ J u=D⁻¹ *ᵥ J v := by
    funext i
    have E := congrFun P i
    change (-(1/2):ℝ)*(D⁻¹ *ᵥ J u) i = (-(1/2):ℝ)*(D⁻¹ *ᵥ J v) i at E
    exact mul_left_cancel₀ (by norm_num) E
  apply hJ
  have R := congrArg (fun z=>D *ᵥ z) Q
  simp only [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hD),one_mulVec] at R
  exact R

/-- The actual curl difference follows from the two differentiated
normal equations. The Cauchy construction still has to exhibit the
fourth-jet data giving these differentiated equations. -/
theorem original_fourth_jet_curl_response_from_differentiated_rows
    (C : CurlResidual) (D : MixedNormalResponse) (J : RingControls→ₗ[ℝ]SpatialCurl)
    (hD : D.det≠0) (τ : RingControls) (deltaC : Fin 4→ℝ) (deltaF : SpatialCurl)
    (time : deltaC 0=0)
    (normal : (2:ℝ) • (D *ᵥ projectSpatial deltaC)+J τ=0)
    (curl : deltaF= -projectSpatial (C⁻¹ *ᵥ deltaC)) :
    deltaF=actualFourthJetCurlMatrix C D J *ᵥ τ := by
  have D0 : D *ᵥ projectSpatial deltaC = (-(1/2):ℝ) • J τ := by
    funext i
    have h := congrFun normal i
    change (2:ℝ)*(D *ᵥ projectSpatial deltaC) i+J τ i=0 at h
    change (D *ᵥ projectSpatial deltaC) i=(-(1/2):ℝ)*J τ i
    linarith only [h]
  have check : D *ᵥ ((-(1/2):ℝ) • (D⁻¹ *ᵥ J τ)) = (-(1/2):ℝ) • J τ := by
    rw [mulVec_smul,mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hD),one_mulVec]
  have P := Matrix.mulVec_injective_of_det_ne_zero hD (D0.trans check.symm)
  have R : deltaC=embedSpatial ((-(1/2):ℝ) • (D⁻¹ *ᵥ J τ)) := by
    funext i
    cases i using Fin.cases
    · exact time
    · exact congrFun P _
  rw [curl,R,actual_fourth_jet_curl_matrix_evaluate]

#print axioms actual_curl_projected_residual_inverse_injective
#print axioms actual_fourth_jet_curl_matrix_evaluate
#print axioms actual_fourth_jet_curl_has_rank_two
#print axioms original_fourth_jet_curl_response_from_differentiated_rows
end SAQG.Sections.Gravity.MaterialCurl
