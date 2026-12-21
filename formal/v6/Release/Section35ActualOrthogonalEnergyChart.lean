import Release.Section35UniformSlabEnergy
import Release.Section35ActualCovariantPrincipal
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! A literal adapter from the original metric-volume scalar wave
operator to the orthogonal-slab energy equation. For an actual zero
shift chart its inverse gives the positive kinetic and spatial
coefficients, without assuming a second scalar PDE. -/
namespace SAQG.Release.Section35
open Set Filter MeasureTheory Matrix Finset
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000

abbrev EnergySpatialPart := Fin 3→ℝ
abbrev EnergySpatialMetric := Matrix (Fin 3) (Fin 3) ℝ
abbrev EnergySplit := Fin 1 ⊕ Fin 3
abbrev energySplit : EnergySplit ≃ Fin 4 := finSumFinEquiv
def energyTimeBlock (a : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := fun _ _=>a
def energyDiag (a : ℝ) (H : EnergySpatialMetric) : Matrix EnergySplit EnergySplit ℝ :=
  Matrix.fromBlocks (energyTimeBlock a) 0 0 H
def chartOrthogonalMetric (N : ℝ) (H : EnergySpatialMetric) : MetricComponents :=
  Matrix.reindex energySplit energySplit (energyDiag (-(N^2)) H)

def orthogonalTemporalFlux (G : SpaceTimeChart→MetricComponents) (x : SpaceTimeChart) : ℝ :=
  -inverseFluxCoefficient G 0 0 x

def orthogonalSpatialFlux (G : SpaceTimeChart→MetricComponents) (x : SpaceTimeChart) : EnergySpatialMetric :=
  fun i j=>inverseFluxCoefficient G i.succ j.succ x

def chartSpatialDerivative (u : SpaceTimeChart→ℝ) (x : SpaceTimeChart) : EnergySpatialPart :=
  fun j=>coordinatePartial j.succ u x

def chartSpatialDivergence (G : SpaceTimeChart→MetricComponents)
    (u : SpaceTimeChart→ℝ) (x : SpaceTimeChart) : ℝ :=
  ∑ i : Fin 3, coordinatePartial i.succ (fun y=>∑ j : Fin 3,
    orthogonalSpatialFlux G y i j*chartSpatialDerivative u y j) x

def chartMassSlice (G : SpaceTimeChart→MetricComponents) (u f : SpaceTimeChart→ℝ) :
    MassSlice SpaceTimeChart where
  value := u
  velocity := coordinatePartial 0 u
  acceleration := coordinatePartial 0 (coordinatePartial 0 u)
  source := f
  timeFlux := orthogonalTemporalFlux G
  timeFluxRate := coordinatePartial 0 (orthogonalTemporalFlux G)
  volume := physicalVolumeFactor G
  volumeRate := coordinatePartial 0 (physicalVolumeFactor G)
  gradientEnergy := fun x=>chartSpatialDerivative u x ⬝ᵥ
    (orthogonalSpatialFlux G x *ᵥ chartSpatialDerivative u x)
  gradientRate := fun x=>chartSpatialDerivative u x ⬝ᵥ
    (((fun i j=>coordinatePartial 0 (fun y=>orthogonalSpatialFlux G y i j) x) : EnergySpatialMetric) *ᵥ
      chartSpatialDerivative u x)
  gradientCross := fun x=>chartSpatialDerivative (coordinatePartial 0 u) x ⬝ᵥ
    (orthogonalSpatialFlux G x *ᵥ chartSpatialDerivative u x)
  spatialDiv := chartSpatialDivergence G u

private theorem energyTimeBlock_one : energyTimeBlock 1=1 := by
  ext i j
  fin_cases i; fin_cases j
  simp [energyTimeBlock]

private theorem energyTimeBlock_mul (a b : ℝ) :
    energyTimeBlock a*energyTimeBlock b=energyTimeBlock (a*b) := by
  ext i j
  simp [Matrix.mul_apply,energyTimeBlock]

private theorem energyDiag_inverse (N : ℝ) (H : EnergySpatialMetric) (hn : 0<N) (hH : H.PosDef) :
    energyDiag (-(N^2)) H * energyDiag (-(N^2)⁻¹) H⁻¹ = 1 := by
  unfold energyDiag
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,energyTimeBlock_mul]
  have E : (-(N^2))*(-(N^2)⁻¹)=1 := by
    rw [neg_mul_neg,mul_inv_cancel₀ (pow_ne_zero _ hn.ne')]
  rw [E,energyTimeBlock_one,Matrix.mul_nonsing_inv H (isUnit_iff_ne_zero.mpr hH.det_pos.ne'),
    Matrix.fromBlocks_one]

private theorem splitTime : energySplit (Sum.inl (0:Fin 1))=(0:Fin 4) := rfl
private theorem splitSpatial (i : Fin 3) : energySplit (Sum.inr i)=i.succ := by
  apply Fin.ext
  change (Fin.natAdd 1 i).val=(i.succ).val
  simp only [Fin.val_natAdd,Fin.val_succ,Nat.add_comm]

theorem original_orthogonal_inverse_flux_coefficients
    (G : SpaceTimeChart→MetricComponents) (x : SpaceTimeChart) (N : ℝ) (H : EnergySpatialMetric)
    (NP : 0<N) (HP : H.PosDef) (Gx : G x=chartOrthogonalMetric N H) :
    0<physicalVolumeFactor G x ∧
      orthogonalTemporalFlux G x=physicalVolumeFactor G x*(N^2)⁻¹ ∧
      (∀ i : Fin 3, inverseFluxCoefficient G 0 i.succ x=0 ∧ inverseFluxCoefficient G i.succ 0 x=0) ∧
      orthogonalSpatialFlux G x=physicalVolumeFactor G x • H⁻¹ := by
  let E := Matrix.reindexRingEquiv ℝ energySplit
  have dG : (G x).det<0 := by
    rw [Gx,chartOrthogonalMetric,Matrix.det_reindex_self,energyDiag,Matrix.det_fromBlocks_zero₁₂,Matrix.det_fin_one]
    change (-(N^2))*H.det<0
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos NP)) HP.det_pos
  have R : (G x)⁻¹=E (energyDiag (-(N^2)⁻¹) H⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Gx]
    change E (energyDiag (-(N^2)) H) * E (energyDiag (-(N^2)⁻¹) H⁻¹)=1
    rw [←E.map_mul,energyDiag_inverse N H NP HP,E.map_one]
  refine ⟨Real.sqrt_pos.2 (neg_pos.mpr dG),?_,?_,?_⟩
  · unfold orthogonalTemporalFlux inverseFluxCoefficient
    rw [R,←splitTime]
    change -(physicalVolumeFactor G x*(-(N^2)⁻¹))=_
    rw [mul_neg,neg_neg]
  · intro i
    unfold inverseFluxCoefficient
    rw [R,←splitTime,←splitSpatial i]
    simp only [E,Matrix.coe_reindexRingEquiv,Matrix.reindex_apply,Matrix.submatrix_apply,
      Equiv.symm_apply_apply,energyDiag,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,
      Matrix.zero_apply,mul_zero,true_and]
  · ext i j
    unfold orthogonalSpatialFlux inverseFluxCoefficient
    rw [R,←splitSpatial i,←splitSpatial j]
    simp only [E,Matrix.coe_reindexRingEquiv,Matrix.reindex_apply,Matrix.submatrix_apply,
      Equiv.symm_apply_apply,energyDiag,Matrix.fromBlocks_apply₂₂,Matrix.smul_apply,smul_eq_mul]

private theorem coordinatePartial_product (i : Fin 4) (a b : SpaceTimeChart→ℝ) (x : SpaceTimeChart)
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    coordinatePartial i (fun y=>a y*b y) x =
      coordinatePartial i a x*b x+a x*coordinatePartial i b x := by
  unfold coordinatePartial
  rw [fderiv_fun_mul ha hb]
  change a x*(fderiv ℝ b x (coordinateAxis i))+b x*(fderiv ℝ a x (coordinateAxis i)) = _
  ring

private theorem coordinatePartial_neg' (i : Fin 4) (a : SpaceTimeChart→ℝ) (x : SpaceTimeChart) :
    coordinatePartial i (fun y=> -a y) x= -coordinatePartial i a x := by
  unfold coordinatePartial
  rw [fderiv_fun_neg]
  rfl

theorem original_orthogonal_chart_mass_slice_from_physical_wave
    (G : SpaceTimeChart→MetricComponents)
    (N : SpaceTimeChart→ℝ) (H : SpaceTimeChart→EnergySpatialMetric)
    (GN : ∀ y,G y=chartOrthogonalMetric (N y) (H y))
    (NP : ∀ y,0<N y) (HP : ∀ y,(H y).PosDef)
    (u f : SpaceTimeChart→ℝ) (m : ℝ) (x : SpaceTimeChart)
    (aD : DifferentiableAt ℝ (orthogonalTemporalFlux G) x)
    (uD : DifferentiableAt ℝ (coordinatePartial 0 u) x)
    (sol : physicalScalarWave G m u x=f x) :
    sliceDivergenceLaw (chartMassSlice G u f) m x := by
  have V := original_orthogonal_inverse_flux_coefficients G x (N x) (H x) (NP x) (HP x) (GN x)
  have cross (y : SpaceTimeChart) (i : Fin 3) := (original_orthogonal_inverse_flux_coefficients
    G y (N y) (H y) (NP y) (HP y) (GN y)).2.2.1 i
  have T : (fun y=>∑ j, inverseFluxCoefficient G 0 j y*coordinatePartial j u y)=
      fun y=> -(orthogonalTemporalFlux G y*coordinatePartial 0 u y) := by
    funext y
    rw [Fin.sum_univ_succ]
    have Z (j : Fin 3) : inverseFluxCoefficient G 0 j.succ y=0 := (cross y j).1
    simp only [Z,zero_mul,Finset.sum_const_zero,add_zero,orthogonalTemporalFlux,neg_mul,neg_neg]
  have P (i : Fin 3) :
      (fun y=>∑ j, inverseFluxCoefficient G i.succ j y*coordinatePartial j u y)=
      fun y=>∑ j : Fin 3,orthogonalSpatialFlux G y i j*chartSpatialDerivative u y j := by
    funext y
    rw [Fin.sum_univ_succ,(cross y i).2,zero_mul,zero_add]
    rfl
  unfold physicalScalarWave at sol
  rw [Fin.sum_univ_succ,T,coordinatePartial_neg',coordinatePartial_product _ _ _ _ aD uD] at sol
  simp_rw [P] at sol
  change (-(coordinatePartial 0 (orthogonalTemporalFlux G) x*coordinatePartial 0 u x+
    orthogonalTemporalFlux G x*coordinatePartial 0 (coordinatePartial 0 u) x)+
      chartSpatialDivergence G u x)/physicalVolumeFactor G x-m*u x=f x at sol
  unfold sliceDivergenceLaw chartMassSlice
  have H := (div_eq_iff V.1.ne').mp (sub_eq_iff_eq_add.mp sol)
  linarith only [H]

#print axioms original_orthogonal_inverse_flux_coefficients
#print axioms original_orthogonal_chart_mass_slice_from_physical_wave
end
end SAQG.Release.Section35
