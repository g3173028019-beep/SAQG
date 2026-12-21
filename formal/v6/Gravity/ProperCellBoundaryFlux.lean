import Gravity.LorentzCellFacetFlux

/-! Physical invariant-volume Stokes on lower and cap facets of one
four-dimensional Lorentz Regge simplex. A cap is a properly rebased
lower facet, and its proper measure is independent of the projection
omission. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes Matrix
open scoped BigOperators ContDiff
noncomputable section
set_option maxHeartbeats 800000

def insertZeroCLM {n : ℕ} (k : Fin (n+1)) : Ref n →L[ℝ] Ref (n+1) :=
  (show Ref n →ₗ[ℝ] Ref (n+1) from
    { toFun := fun y => k.insertNth 0 y
      map_add' := fun x y => by
        funext i
        exact Fin.succAboveCases k (by simp [Pi.add_apply]) (fun j => by simp [Pi.add_apply]) i
      map_smul' := fun r x => by
        funext i
        exact Fin.succAboveCases k (by simp [Pi.smul_apply]) (fun j => by simp [Pi.smul_apply]) i
    }).toContinuousLinearMap

theorem insertZeroCLM_axis {n : ℕ} (k : Fin (n+1)) (i : Fin n) :
    insertZeroCLM k (refAxis i)=refAxis (k.succAbove i) := by
  funext j
  change Fin.insertNth (α := fun _ : Fin (n+1) => ℝ) k 0 (refAxis i) j=refAxis (k.succAbove i) j
  exact Fin.succAboveCases k (by simp [refAxis]) (fun l => by
    by_cases h : i=l
    · subst l; simp [refAxis]
    · have hh := (Fin.succAbove_right_injective (p:=k)).ne h
      simp [refAxis,h,hh]) j

def AffineCell.lowerProperParam (S : AffineCell) (k : Fin 4) : ProperParam 3 :=
  ⟨S.base,S.physicalLinear.comp (insertZeroCLM k)⟩

theorem AffineCell.lowerProperParam_embed (S : AffineCell) (k : Fin 4) (x : Ref 3) :
    (S.lowerProperParam k).embed x=S.lowerParam k x := rfl

theorem AffineCell.lowerProperParam_gram (S : AffineCell) (k : Fin 4) :
    (S.lowerProperParam k).gram=S.lowerFaceGram k := by
  ext i j
  rw [ProperParam.gram_apply,AffineCell.lowerFaceGram,Matrix.submatrix_apply,S.fullGram_apply]
  change flatPair (S.physicalLinear (insertZeroCLM k (refAxis i)))
    (S.physicalLinear (insertZeroCLM k (refAxis j)))=_
  rw [insertZeroCLM_axis,insertZeroCLM_axis]

theorem AffineCell.physical_direction_coeffs (S : AffineCell) (h : 0<S.h) (v : Coord) :
    S.physicalLinear (S.directionCoeffs v)=v := by
  calc
    _ = ∑ k : Fin 4,S.directionCoeffs v k • S.physicalLinear (refAxis k) := by
      conv_lhs => rw [←refAxis_sum (S.directionCoeffs v)]
      simp [map_sum,map_smul]
    _ = _ := S.direction_expansion h v

theorem AffineCell.lower_proper_flux (S : AffineCell) (k : Fin 4) (h : 0<S.h)
    (hK : 0<(S.lowerFaceGram k).det) (v : Coord) (f : Coord → ℝ) (hf : Measurable f) :
    invariantVolumeFactor*S.lowerBoundaryTerm k v f=
      (-flatPair v (S.outwardLorentzLower k))*(∫ x, f x ∂(S.lowerProperParam k).measure) := by
  rw [ProperParam.integral_measure _ _ hf,ProperParam.testedArea,ProperParam.density,
    S.lowerProperParam_gram]
  simp_rw [S.lowerProperParam_embed]
  have hc := S.outwardLorentzLower_contraction k h hK (S.directionCoeffs v)
  rw [S.physical_direction_coeffs h v] at hc
  calc
    _ = (-(invariantVolumeFactor*S.jacobian*S.directionCoeffs v k))*
        (∫ y in solid 3, f (S.lowerParam k y)) := by unfold AffineCell.lowerBoundaryTerm; ring
    _ = _ := by rw [←hc,mul_assoc]

def lowerCapSwap (n : ℕ) (k : Fin (n+1)) : Equiv.Perm (Option (Fin (n+1))) :=
  Equiv.swap none (some k)

theorem lowerCapSwap_linear_component {n : ℕ} (k : Fin (n+1)) (v : Ref (n+1)) :
    rebaseLinear (lowerCapSwap n k) v k= -(∑ j, v j) := by
  simp [rebaseLinear,lowerCapSwap,linearWeight]

theorem lowerCapSwap_insert {n : ℕ} (k : Fin (n+1)) (y : Ref n) :
    rebase (lowerCapSwap n k) (k.insertNth 0 y)=k.insertNth (height y) y := by
  have hsum : (∑ i : Fin (n+1), k.insertNth (0:ℝ) y i)=∑ i : Fin n,y i := by
    rw [Fin.sum_univ_succAbove _ k]
    simp
  funext i
  rw [rebase_component]
  rcases k.eq_self_or_eq_succAbove i with e | ⟨j,e⟩
  · subst i
    simp [lowerCapSwap,baryWeight,height,hsum]
  · subst i
    have hne : (some (k.succAbove j) : Option (Fin (n+1)))≠some k :=
      Option.some_injective _ |>.ne (Fin.succAbove_ne k j)
    rw [lowerCapSwap,Equiv.swap_apply_of_ne_of_ne (by simp) hne]
    simp [baryWeight]

theorem reference_bary_vertex {n : ℕ} (j k : Option (Fin n)) :
    baryWeight (simplexRefVertex j) k=if j=k then 1 else 0 := by
  cases j <;> cases k <;> simp [baryWeight,simplexRefVertex,refAxis,height]

theorem rebase_reference_vertex {n : ℕ} (σ : Equiv.Perm (Option (Fin n))) (j : Option (Fin n)) :
    rebase σ (simplexRefVertex j)=simplexRefVertex (σ.symm j) := by
  funext i
  rw [rebase_component,reference_bary_vertex,←show baryWeight (simplexRefVertex (σ.symm j)) (some i)=
    simplexRefVertex (σ.symm j) i from rfl,reference_bary_vertex]
  simp only [Equiv.symm_apply_eq]

theorem reference_vertex4_eq (i : Vtx) : simplexRefVertex i=refVertex i := by
  cases i <;> rfl

def referenceLinearEquiv {n : ℕ} (σ : Equiv.Perm (Option (Fin n))) : Ref n ≃L[ℝ] Ref n where
  toLinearEquiv :=
    { toLinearMap := (rebaseLinear σ).toLinearMap
      invFun := rebaseLinear σ.symm
      left_inv := rebaseLinear_inverse σ
      right_inv := fun x => by
        change rebaseLinear σ (rebaseLinear σ.symm x)=x
        simpa only [Equiv.symm_symm] using rebaseLinear_inverse σ.symm x }
  continuous_toFun := (rebaseLinear σ).continuous
  continuous_invFun := (rebaseLinear σ.symm).continuous

theorem rebase_vertex_diff (σ : Equiv.Perm Vtx) (i j : Vtx) :
    rebaseLinear σ (refVertex j-refVertex i)=refVertex (σ.symm j)-refVertex (σ.symm i) := by
  have h (l : Vtx) : rebase σ (refVertex l)=refVertex (σ.symm l) := by
    simpa only [reference_vertex4_eq] using rebase_reference_vertex σ l
  rw [←h j,←h i]
  simp only [rebase,map_sub]
  abel

def AffineCell.rebaseCell (S : AffineCell) (σ : Equiv.Perm Vtx) : AffineCell where
  base := S.chartMap (rebase σ 0)
  h := S.h
  h_nonneg := S.h_nonneg
  frame := (referenceLinearEquiv σ).trans S.frame
  unitEdge i j := by
    change ‖S.frame (rebaseLinear σ (refVertex j-refVertex i))‖≤1
    rw [rebase_vertex_diff]
    exact S.unitEdge _ _

theorem AffineCell.rebase_physicalLinear (S : AffineCell) (σ : Equiv.Perm Vtx) :
    (S.rebaseCell σ).physicalLinear=S.physicalLinear.comp (rebaseLinear σ) := by
  apply ContinuousLinearMap.ext
  intro x
  rfl

theorem AffineCell.rebase_chartMap (S : AffineCell) (σ : Equiv.Perm Vtx) (x : Coord) :
    (S.rebaseCell σ).chartMap x=S.chartMap (rebase σ x) := by
  unfold AffineCell.chartMap
  rw [S.rebase_physicalLinear]
  simp [AffineCell.rebaseCell,AffineCell.chartMap,rebase,map_add,add_assoc]

theorem AffineCell.rebase_jacobian (S : AffineCell) (σ : Equiv.Perm Vtx) :
    (S.rebaseCell σ).jacobian=S.jacobian := by
  unfold AffineCell.jacobian
  rw [S.rebase_physicalLinear]
  change |(S.physicalLinear.toLinearMap.comp (rebaseLinear σ).toLinearMap).det|=
    |S.physicalLinear.toLinearMap.det|
  rw [LinearMap.det_comp,abs_mul]
  rw [show |(rebaseLinear σ).toLinearMap.det|=1 from rebase_jacobian_one σ,mul_one]

def AffineCell.capProperParam (S : AffineCell) (k : Fin 4) : ProperParam 3 :=
  (S.rebaseCell (lowerCapSwap 3 k)).lowerProperParam k

theorem AffineCell.capProperParam_embed (S : AffineCell) (k : Fin 4) (x : Ref 3) :
    (S.capProperParam k).embed x=S.chartMap (k.insertNth (height x) x) := by
  unfold AffineCell.capProperParam
  rw [AffineCell.lowerProperParam_embed,AffineCell.lowerParam,S.rebase_chartMap,lowerCapSwap_insert]

theorem AffineCell.cap_directionCoeff (S : AffineCell) (k : Fin 4) (h : 0<S.h) (v : Coord) :
    (S.rebaseCell (lowerCapSwap 3 k)).directionCoeffs v k= -(∑ j, S.directionCoeffs v j) := by
  let σ := lowerCapSwap 3 k
  let R := S.rebaseCell σ
  have hs : σ.symm=σ := by simp [σ,lowerCapSwap]
  have hc : rebaseLinear σ (R.directionCoeffs v)=S.directionCoeffs v := by
    have h1 := R.physical_direction_coeffs h v
    change (S.rebaseCell σ).physicalLinear (R.directionCoeffs v)=v at h1
    rw [S.rebase_physicalLinear] at h1
    apply (show Function.Injective S.physicalLinear from fun x y hxy =>
      S.chartMap_injective h (congrArg (fun z : Coord => S.base+z) hxy))
    simpa only [ContinuousLinearMap.comp_apply,S.physical_direction_coeffs h] using h1
  have hr := rebaseLinear_inverse σ (R.directionCoeffs v)
  rw [hc,hs] at hr
  rw [←hr,lowerCapSwap_linear_component]

theorem AffineCell.cap_proper_flux (S : AffineCell) (k : Fin 4)
    (h : 0<S.h) (hK : 0<((S.rebaseCell (lowerCapSwap 3 k)).lowerFaceGram k).det)
    (v : Coord) (f : Coord → ℝ) (hf : Measurable f) :
    invariantVolumeFactor*S.jacobian*(∑ j,S.directionCoeffs v j)*
       (∫ y in solid 3, f (S.chartMap (k.insertNth (height y) y)))=
      (-flatPair v ((S.rebaseCell (lowerCapSwap 3 k)).outwardLorentzLower k))*
       (∫ x, f x ∂(S.capProperParam k).measure) := by
  let R := S.rebaseCell (lowerCapSwap 3 k)
  have he := R.lower_proper_flux k h hK v f hf
  have hEmb (y : Ref 3) : R.lowerParam k y=S.chartMap (k.insertNth (height y) y) :=
    (R.lowerProperParam_embed k y).symm.trans (S.capProperParam_embed k y)
  change _=(-flatPair v (R.outwardLorentzLower k))*(∫ x, f x ∂(R.lowerProperParam k).measure)
  rw [←he]
  unfold AffineCell.lowerBoundaryTerm
  rw [S.cap_directionCoeff k h,S.rebase_jacobian]
  simp_rw [hEmb]
  ring

end
end SAQG.Sections.Gravity.ReggeInterpolation
