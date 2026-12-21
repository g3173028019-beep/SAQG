import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-! Original §35, lines 9214–9220: the actual scalar operator underlying
(Box_g−m²)Ψ in a registered Lorentzian coordinate chart. Its principal
symbol is extracted by a literal local quadratic test on the
metric-volume divergence expression; no principal symbol is put in
as a hypothesis. This is a local necessary input to, not existence of,
the general globally hyperbolic Green theorem. -/
namespace SAQG.Release.Section35
open Matrix Finset
open scoped ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

abbrev SpaceTimeChart := Fin 4→ℝ
abbrev MetricComponents := Matrix (Fin 4) (Fin 4) ℝ

def coordinateAxis (i : Fin 4) : SpaceTimeChart := Pi.single i 1

def coordinatePartial (i : Fin 4) (u : SpaceTimeChart→ℝ) (x : SpaceTimeChart) : ℝ :=
  fderiv ℝ u x (coordinateAxis i)

def physicalVolumeFactor (G : SpaceTimeChart→MetricComponents) (x : SpaceTimeChart) : ℝ :=
  Real.sqrt (-(G x).det)

def inverseFluxCoefficient (G : SpaceTimeChart→MetricComponents) (i j : Fin 4)
    (x : SpaceTimeChart) : ℝ := physicalVolumeFactor G x*(G x)⁻¹ i j

def physicalScalarWave (G : SpaceTimeChart→MetricComponents) (mSq : ℝ)
    (u : SpaceTimeChart→ℝ) (x : SpaceTimeChart) : ℝ :=
  ((∑ i, coordinatePartial i (fun y=>∑ j,
        inverseFluxCoefficient G i j y*coordinatePartial j u y) x)/physicalVolumeFactor G x)
    - mSq*u x

def dualMetricSquare (G : MetricComponents) (ξ : SpaceTimeChart→L[ℝ]ℝ) : ℝ :=
  ∑ i,∑ j,G⁻¹ i j*ξ (coordinateAxis i)*ξ (coordinateAxis j)

def centeredCotangentTest (x : SpaceTimeChart) (ξ : SpaceTimeChart→L[ℝ]ℝ)
    (y : SpaceTimeChart) : ℝ := (1/2:ℝ)*(ξ y-ξ x)^2

private theorem chart_det_differentiable (G : SpaceTimeChart→MetricComponents)
    (x : SpaceTimeChart) (D : ∀ i j,DifferentiableAt ℝ (fun y=>G y i j) x) :
    DifferentiableAt ℝ (fun y=>(G y).det) x := by
  have P (σ : Equiv.Perm (Fin 4)) (s : Finset (Fin 4)) :
      DifferentiableAt ℝ (fun y=>∏ i∈s,G y (σ i) i) x := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s N H =>
      simp only [Finset.prod_insert N]
      change DifferentiableAt ℝ ((fun y=>G y (σ i) i)*(fun y=>∏ j∈s,G y (σ j) j)) x
      exact (D (σ i) i).mul H
  simp only [Matrix.det_apply']
  apply DifferentiableAt.fun_sum
  intro σ _
  change DifferentiableAt ℝ ((fun _=>_) * (fun y=>∏ i : Fin 4,G y (σ i) i)) x
  exact (differentiableAt_const _).mul (P σ Finset.univ)

private theorem chart_inverse_differentiable (G : SpaceTimeChart→MetricComponents)
    (x : SpaceTimeChart) (D : ∀ i j,DifferentiableAt ℝ (fun y=>G y i j) x)
    (N : (G x).det≠0) (i j : Fin 4) :
    DifferentiableAt ℝ (fun y=>(G y)⁻¹ i j) x := by
  let A : SpaceTimeChart→MetricComponents := fun y=>(G y).updateRow j (Pi.single i 1)
  have E : (fun y=>(G y)⁻¹ i j)=(fun y=>(G y).det⁻¹*(A y).det) := by
    funext y
    unfold A
    rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,Matrix.adjugate_apply]
  rw [E]
  apply ((chart_det_differentiable G x D).inv N).mul
  apply chart_det_differentiable
  intro a b
  change DifferentiableAt ℝ (fun y=>(G y).updateRow j (Pi.single i 1) a b) x
  by_cases E : a=j
  · subst a
    simp only [Matrix.updateRow_self]
    exact differentiableAt_const _
  · simpa only [Matrix.updateRow_ne E] using D a b

theorem original_lorentz_volume_and_flux_regular
    (G : SpaceTimeChart→MetricComponents) (x : SpaceTimeChart)
    (D : ∀ i j,DifferentiableAt ℝ (fun y=>G y i j) x) (N : (G x).det<0) :
    0<physicalVolumeFactor G x ∧
    physicalVolumeFactor G x=Real.sqrt |(G x).det| ∧
    ∀ i j,DifferentiableAt ℝ (inverseFluxCoefficient G i j) x := by
  have H : 0 < -(G x).det := neg_pos.mpr N
  refine ⟨Real.sqrt_pos.2 H,by simp [physicalVolumeFactor,abs_of_neg N],?_⟩
  intro i j
  have GD : DifferentiableAt ℝ (fun y=>-(G y).det) x := (chart_det_differentiable G x D).neg
  have DV : DifferentiableAt ℝ (physicalVolumeFactor G) x := by
    change DifferentiableAt ℝ (Real.sqrt ∘ (fun y=>-(G y).det)) x
    have ds : DifferentiableAt ℝ Real.sqrt (-(G x).det) :=
      (Real.hasDerivAt_sqrt (x:=-(G x).det) H.ne').differentiableAt
    exact ds.comp x (f:=fun y=>-(G y).det) GD
  exact DV.mul (chart_inverse_differentiable G x D N.ne i j)

private theorem coordinatePartial_mul (i : Fin 4) (u v : SpaceTimeChart→ℝ)
    (x : SpaceTimeChart) (U : DifferentiableAt ℝ u x) (V : DifferentiableAt ℝ v x) :
    coordinatePartial i (fun y=>u y*v y) x=
      u x*coordinatePartial i v x+coordinatePartial i u x*v x := by
  unfold coordinatePartial
  rw [fderiv_fun_mul U V]
  change u x*fderiv ℝ v x (coordinateAxis i)+v x*fderiv ℝ u x (coordinateAxis i)=_
  ring

private theorem coordinatePartial_sum (i : Fin 4) (u : Fin 4→SpaceTimeChart→ℝ)
    (x : SpaceTimeChart) (U : ∀ j,DifferentiableAt ℝ (u j) x) :
    coordinatePartial i (fun y=>∑ j,u j y) x=∑ j,coordinatePartial i (u j) x := by
  unfold coordinatePartial
  rw [fderiv_fun_sum (fun j _=>U j)]
  simp

private theorem clm_apply_scalar (a : ℝ) (T : SpaceTimeChart→L[ℝ]ℝ)
    (v : SpaceTimeChart) : (a • T) v=a • T v := rfl

private theorem centered_partial (ξ : SpaceTimeChart→L[ℝ]ℝ) (x y : SpaceTimeChart) (j : Fin 4) :
    coordinatePartial j (centeredCotangentTest x ξ) y=(ξ y-ξ x)*ξ (coordinateAxis j) := by
  have D := ((ξ.hasFDerivAt (x:=y)).sub_const (ξ x)).pow 2
  have D' := D.const_mul (1/2:ℝ)
  unfold coordinatePartial
  rw [show (centeredCotangentTest x ξ)=(fun y=>(1/2:ℝ)*(ξ y-ξ x)^2) by rfl,D'.fderiv]
  simp only [clm_apply_scalar,smul_eq_mul,nsmul_eq_mul]
  norm_num
  ring

private theorem centered_partial_again
    (ξ : SpaceTimeChart→L[ℝ]ℝ) (x : SpaceTimeChart) (i j : Fin 4) :
    DifferentiableAt ℝ (coordinatePartial j (centeredCotangentTest x ξ)) x ∧
    coordinatePartial i (coordinatePartial j (centeredCotangentTest x ξ)) x=
      ξ (coordinateAxis i)*ξ (coordinateAxis j) := by
  have E : coordinatePartial j (centeredCotangentTest x ξ)=
      fun y=>(ξ y-ξ x)*ξ (coordinateAxis j) := funext fun y=>centered_partial ξ x y j
  rw [E]
  have D := ((ξ.hasFDerivAt (x:=x)).sub_const (ξ x)).mul_const (ξ (coordinateAxis j))
  refine ⟨D.differentiableAt,?_⟩
  unfold coordinatePartial
  rw [D.fderiv]
  change ξ (coordinateAxis j)*ξ (coordinateAxis i)=_
  ring

theorem original_scalar_wave_principal_from_actual_divergence
    (G : SpaceTimeChart→MetricComponents) (x : SpaceTimeChart)
    (D : ∀ i j,DifferentiableAt ℝ (fun y=>G y i j) x) (N : (G x).det<0)
    (mSq : ℝ) (ξ : SpaceTimeChart→L[ℝ]ℝ) :
    physicalScalarWave G mSq (centeredCotangentTest x ξ) x=dualMetricSquare (G x) ξ := by
  obtain ⟨V,_,G'⟩ := original_lorentz_volume_and_flux_regular G x D N
  have W (j : Fin 4) := (centered_partial_again ξ x 0 j).1
  have jet (i j : Fin 4) : coordinatePartial i
      (fun y=>inverseFluxCoefficient G i j y*coordinatePartial j (centeredCotangentTest x ξ) y) x=
      physicalVolumeFactor G x*((G x)⁻¹ i j*ξ (coordinateAxis i)*ξ (coordinateAxis j)) := by
    rw [coordinatePartial_mul i _ _ x (G' i j) (W j),(centered_partial_again ξ x i j).2,
      centered_partial ξ x x j,sub_self,zero_mul,mul_zero,add_zero]
    unfold inverseFluxCoefficient
    ring
  have value : centeredCotangentTest x ξ x=0 := by simp [centeredCotangentTest]
  unfold physicalScalarWave
  rw [value,mul_zero,sub_zero]
  have E (i : Fin 4) : coordinatePartial i
      (fun y=>∑ j,inverseFluxCoefficient G i j y*coordinatePartial j (centeredCotangentTest x ξ) y) x=
      physicalVolumeFactor G x*(∑ j,(G x)⁻¹ i j*ξ (coordinateAxis i)*ξ (coordinateAxis j)) := by
    have Q := coordinatePartial_sum i
      (fun j y=>inverseFluxCoefficient G i j y*coordinatePartial j (centeredCotangentTest x ξ) y)
      x (fun j=>(G' i j).mul (W j))
    rw [Q,Finset.mul_sum]
    simp_rw [jet]
  simp only [E,← Finset.mul_sum]
  unfold dualMetricSquare
  field_simp [V.ne']

#print axioms original_lorentz_volume_and_flux_regular
#print axioms original_scalar_wave_principal_from_actual_divergence
end
end SAQG.Release.Section35
