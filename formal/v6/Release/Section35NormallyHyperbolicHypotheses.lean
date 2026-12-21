import Release.Section35ActualCovariantPrincipal

/-! Check the exact local smooth scalar hypothesis for the standard
Green existence theorem (Bär–Ginoux–Pfäffle, §1.5 and Cor. 3.4.3).
Their convention negates our whole (Box_g−m²); the source likewise
negates, and the causal support assertion is unchanged. -/
namespace SAQG.Release.Section35
open Matrix Finset
open scoped ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

private theorem smooth_chart_det (G : SpaceTimeChart→MetricComponents)
    (x : SpaceTimeChart) (D : ∀ i j,ContDiffAt ℝ ∞ (fun y=>G y i j) x) :
    ContDiffAt ℝ ∞ (fun y=>(G y).det) x := by
  have P (σ : Equiv.Perm (Fin 4)) (s : Finset (Fin 4)) :
      ContDiffAt ℝ ∞ (fun y=>∏ i∈s,G y (σ i) i) x := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using
        (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : SpaceTimeChart=>(1:ℝ)) x)
    | insert i s N H =>
      simp only [Finset.prod_insert N]
      exact (D (σ i) i).mul H
  simp only [Matrix.det_apply']
  apply ContDiffAt.sum
  intro σ _
  exact contDiffAt_const.mul (P σ Finset.univ)

private theorem smooth_chart_inverse (G : SpaceTimeChart→MetricComponents)
    (x : SpaceTimeChart) (D : ∀ i j,ContDiffAt ℝ ∞ (fun y=>G y i j) x)
    (N : (G x).det≠0) (i j : Fin 4) :
    ContDiffAt ℝ ∞ (fun y=>(G y)⁻¹ i j) x := by
  let A : SpaceTimeChart→MetricComponents := fun y=>(G y).updateRow j (Pi.single i 1)
  have E : (fun y=>(G y)⁻¹ i j)=(fun y=>(G y).det⁻¹*(A y).det) := by
    funext y
    unfold A
    rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,Matrix.adjugate_apply]
  rw [E]
  apply ((smooth_chart_det G x D).inv N).mul
  apply smooth_chart_det
  intro a b
  change ContDiffAt ℝ ∞ (fun y=>(G y).updateRow j (Pi.single i 1) a b) x
  by_cases E : a=j
  · subst a
    simp only [Matrix.updateRow_self]
    exact contDiffAt_const
  · simpa only [Matrix.updateRow_ne E] using D a b

theorem original_smooth_scalar_normal_hypotheses
    (G : SpaceTimeChart→MetricComponents) (x : SpaceTimeChart)
    (D : ∀ i j,ContDiffAt ℝ ∞ (fun y=>G y i j) x) (N : (G x).det<0) :
    0<physicalVolumeFactor G x ∧
      ContDiffAt ℝ ∞ (physicalVolumeFactor G) x ∧
      (∀ i j,ContDiffAt ℝ ∞ (fun y=>(G y)⁻¹ i j) x) ∧
      (∀ i j,ContDiffAt ℝ ∞ (inverseFluxCoefficient G i j) x) ∧
      ∀ (mSq : ℝ) (ξ : SpaceTimeChart→L[ℝ]ℝ),
        -physicalScalarWave G mSq (centeredCotangentTest x ξ) x= -dualMetricSquare (G x) ξ := by
  have H : 0 < -(G x).det := neg_pos.mpr N
  have V : ContDiffAt ℝ ∞ (physicalVolumeFactor G) x :=
    (smooth_chart_det G x D).neg.sqrt H.ne'
  have I (i j : Fin 4) := smooth_chart_inverse G x D N.ne i j
  refine ⟨Real.sqrt_pos.2 H,V,I,fun i j=>V.mul (I i j),fun m ξ=>?_⟩
  exact congrArg Neg.neg
    (original_scalar_wave_principal_from_actual_divergence G x
      (fun i j=>(D i j).differentiableAt (by simp)) N m ξ)

#print axioms original_smooth_scalar_normal_hypotheses
end
end SAQG.Release.Section35
