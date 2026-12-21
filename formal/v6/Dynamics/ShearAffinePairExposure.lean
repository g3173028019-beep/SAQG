import Dynamics.ShearAffinePairResolvent
import Dynamics.ShearUnequalSlopeComparison
import Dynamics.PairExposure
import Mathlib.MeasureTheory.Integral.Prod

/-! §15.5 on the true two-dimensional affine load rectangle before
any mass eigenvectors are chosen. The positive spectral-weight premise
is precisely the manuscript's. Strictness is measured using the same
physical load measure and a pointwise spectral condition, but the
integrable functions are defined in the fixed matrix coordinates. -/
namespace SAQG.Full.Dynamics
open Unitary
open Matrix MeasureTheory Set Filter
open scoped ComplexOrder Topology Matrix.Norms.L2Operator BigOperators Interval ENNReal
noncomputable section
set_option maxHeartbeats 890000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def affineLoadedMass (H₀ A B : @AffinePairMat ι) (x : ℝ) (q : ℝ×ℝ) : @AffinePairMat ι :=
  H₀+x•1+q.1•A+q.2•B

omit [Fintype ι] in
theorem affine_loaded_mass_posDef (H₀ A B : @AffinePairMat ι) (x : ℝ) (q : ℝ×ℝ)
    (H : (H₀+x•1).PosDef) (PA : A.PosSemidef) (PB : B.PosSemidef)
    (U : 0≤q.1) (V : 0≤q.2) :
    (affineLoadedMass H₀ A B x q).PosDef := (H.add_posSemidef (PA.smul U)).add_posSemidef (PB.smul V)

def affineSourceSlope (H A B : @AffinePairMat ι) (w : ℝ→ℝ) : ℝ :=
  ∫ u,w u*affinePairWork H A B u 0 2 ∂parameterMeasure

private def sourceInvSquare (a b u : ℝ) : ℝ := ((mix u a b)⁻¹)^2

def affineSourceWeight (H A B : @AffinePairMat ι) (D : H.PosDef) (i j : ι) : ℝ :=
  let C := conjStarAlgAut ℂ (@AffinePairMat ι) D.isHermitian.eigenvectorUnitary
  ((C.symm A) i j*(C.symm B) j i).re

theorem affine_source_slope_actual_entries (H A B : @AffinePairMat ι) (D : H.PosDef)
    (w : ℝ→ℝ) (W : ContinuousOn w (Icc 0 1)) :
    let l := D.isHermitian.eigenvalues
    affineSourceSlope H A B w =
      ∑ i,∑ j,affineSourceWeight H A B D i j*
        (∫ u in (0:ℝ)..1,w u*sourceInvSquare (l i) (l j) u) := by
  intro l
  have L (i : ι) : 0<l i := D.eigenvalues_pos i
  have C (i j : ι) : ContinuousOn (fun u=>w u*sourceInvSquare (l i) (l j) u) (Icc (0:ℝ) 1) := by
    have M : Continuous (fun u=>mix u (l i) (l j)) := by unfold mix; fun_prop
    exact W.mul ((M.continuousOn.inv₀ (fun u U=>(mix_pos _ _ _ (L i) (L j) U).ne')).pow 2)
  let S := fun i j u=>affineSourceWeight H A B D i j*(w u*sourceInvSquare (l i) (l j) u)
  have I (i j : ι) : IntervalIntegrable (S i j) volume 0 1 :=
    (continuousOn_const.mul (C i j)).intervalIntegrable_of_Icc zero_le_one
  have EQ : (fun u=>w u*affinePairWork H A B u 0 2)=ᵐ[parameterMeasure] fun u=>∑ i,∑ j,S i j u := by
    filter_upwards [parameter_ae] with u T
    have F := affine_pair_work_actual_frame H A B D u 0 ⟨T.1.le,T.2.le⟩ le_rfl 2
    rw [F,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _=>?_ 
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _=>?_
    unfold S affineSourceWeight sourceInvSquare
    rw [add_zero]
    ring
  unfold affineSourceSlope
  rw [integral_congr_ae EQ]
  unfold parameterMeasure
  rw [←intervalIntegral.integral_of_le zero_le_one]
  have SI (i : ι) : IntervalIntegrable (fun u=>∑ j,S i j u) volume 0 1 := by
    have E : (∑ j,S i j) = fun u=>∑ j,S i j u := by
      funext u
      simp only [Finset.sum_apply]
    rw [←E]
    exact IntervalIntegrable.sum Finset.univ (fun j _=>I i j)
  rw [intervalIntegral.integral_finsetSum (s:=Finset.univ)
    (f:=fun i u=>∑ j,S i j u) (fun i _=>SI i)]
  refine Finset.sum_congr rfl fun i _=>?_
  rw [intervalIntegral.integral_finsetSum (s:=Finset.univ) (f:=S i) (fun j _=>I i j)]
  refine Finset.sum_congr rfl fun j _=>?_
  unfold S
  rw [intervalIntegral.integral_const_mul]

def affineUnequalEvent (H A B : @AffinePairMat ι) : Prop :=
  ∃ (D : H.PosDef) (i j : ι), 0<affineSourceWeight H A B D i j ∧
    D.isHermitian.eigenvalues i≠D.isHermitian.eigenvalues j

theorem affine_source_unequal_law_at_load (H A B : @AffinePairMat ι) (D : H.PosDef)
    (W : ∀ i j,0≤affineSourceWeight H A B D i j) :
    affineSourceSlope H A B parameterFraction ≤ affineSourceSlope H A B (fun _=>1/6) ∧
      (affineUnequalEvent H A B →
        affineSourceSlope H A B parameterFraction < affineSourceSlope H A B (fun _=>1/6)) := by
  let V := D.isHermitian.eigenvalues
  have V0 (i : ι) : 0<V i := D.eigenvalues_pos i
  have P : Continuous parameterFraction := by unfold parameterFraction; fun_prop
  rw [affine_source_slope_actual_entries H A B D _ P.continuousOn,
    affine_source_slope_actual_entries H A B D _ continuousOn_const]
  let f := fun i j=>affineSourceWeight H A B D i j*
    (∫ u in (0:ℝ)..1,parameterFraction u*sourceInvSquare (V i) (V j) u)
  let g := fun i j=>affineSourceWeight H A B D i j*
    (∫ u in (0:ℝ)..1,(1/6)*sourceInvSquare (V i) (V j) u)
  have E (i j : ι) : (∫ u in (0:ℝ)..1,(1/6)*sourceInvSquare (V i) (V j) u)=1/(6*V i*V j) := by
    have Q : (∫ u in (0:ℝ)..1,sourceInvSquare (V i) (V j) u)=1/(V i*V j) :=
      actual_pair_offset_inverse_square _ _ (V0 i) (V0 j)
    rw [intervalIntegral.integral_const_mul,Q]
    ring
  have I (i j : ι) : f i j≤g i j := by
    unfold f g
    rw [E]
    exact mul_le_mul_of_nonneg_left (actual_unequal_pair_slope_offset_comparison _ _ (V0 i) (V0 j)).1 (W i j)
  change (∑ i,∑ j,f i j)≤(∑ i,∑ j,g i j) ∧
    (affineUnequalEvent H A B→(∑ i,∑ j,f i j)<(∑ i,∑ j,g i j))
  refine ⟨Finset.sum_le_sum (fun i _=>Finset.sum_le_sum fun j _=>I i j),?_⟩
  rintro ⟨d,i,j,T,U⟩
  have EQ : d=D := Subsingleton.elim _ _
  subst d
  apply Finset.sum_lt_sum (fun i _=>Finset.sum_le_sum fun j _=>I i j)
  refine ⟨i,Finset.mem_univ _,?_⟩
  apply Finset.sum_lt_sum (fun j _=>I i j)
  refine ⟨j,Finset.mem_univ _,?_⟩
  unfold f g
  rw [E]
  exact mul_lt_mul_of_pos_left ((actual_unequal_pair_slope_offset_comparison _ _ (V0 i) (V0 j)).2 U) T

private theorem affine_source_slope_load_integrable
    (H₀ A B : @AffinePairMat ι) (x a b : ℝ)
    (H : (H₀+x•1).PosDef) (PA : A.PosSemidef) (PB : B.PosSemidef)
    (w : ℝ→ℝ) (W : ContinuousOn w (Icc 0 1)) :
    Integrable (fun q=>affineSourceSlope (affineLoadedMass H₀ A B x q) A B w) (exposureMeasure a b) := by
  let K := (Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b) ×ˢ Icc (0:ℝ) 1
  let f := fun h : (ℝ×ℝ)×ℝ=>w h.2*affinePairWork (affineLoadedMass H₀ A B x h.1) A B h.2 0 2
  have HM : Continuous (fun h : (ℝ×ℝ)×ℝ=>(affineLoadedMass H₀ A B x h.1,h.2,(0:ℝ))) := by
    unfold affineLoadedMass
    fun_prop
  have E : ContinuousOn f K := by
    intro h U
    have CW : ContinuousWithinAt (fun y : (ℝ×ℝ)×ℝ=>w y.2) K h :=
      (W h.2 U.2).comp continuous_snd.continuousWithinAt (fun _ T=>T.2)
    apply CW.mul
    have J : (affineLoadedMass H₀ A B x h.1).PosDef := affine_loaded_mass_posDef _ _ _ _ _ H PA PB U.1.1.1 U.1.2.1
    let v := fun q : (ℝ×ℝ)×ℝ=>(affineLoadedMass H₀ A B x q.1,q.2,(0:ℝ))
    let w' := fun q : (@AffinePairMat ι)×ℝ×ℝ=>affinePairWork q.1 A B q.2.1 q.2.2 2
    have F : ContinuousAt v h := HM.continuousAt
    have G : ContinuousAt w' (v h) :=
      continuousAt_affine_pair_work A B 2 (v h) J U.2 le_rfl
    have T : ContinuousAt (fun q=>w' (v q)) h := ContinuousAt.comp' (f:=v) G F
    exact T.continuousWithinAt
  have C : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have I : Integrable f ((exposureMeasure a b).prod parameterMeasure) := by
    unfold exposureMeasure parameterMeasure
    rw [Measure.prod_restrict,Measure.prod_restrict]
    exact (E.integrableOn_compact C).mono_set
      (Set.prod_mono (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self) Ioc_subset_Icc_self)
  let _ : IsFiniteMeasure parameterMeasure := by unfold parameterMeasure; infer_instance
  let _ : IsFiniteMeasure (exposureMeasure a b) := by unfold exposureMeasure; infer_instance
  exact I.integral_prod_left

/-- The strict source comparison for the actual load rectangle,
not for a surrogate rank-one probability port. The distinct-varying-
eigenvalue event is stated directly in terms of the source weights. -/
theorem affine_loaded_source_strict_slope_comparison
    (H₀ A B : @AffinePairMat ι) (x a b c : ℝ)
    (H : (H₀+x•1).PosDef) (PA : A.PosSemidef) (PB : B.PosSemidef) (C : 0<c)
    (W : ∀ q∈Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b, ∀ D : (affineLoadedMass H₀ A B x q).PosDef,
      ∀ i j,0≤affineSourceWeight _ A B D i j) :
    let R := exposureMeasure a b
    let f := fun q=>affineSourceSlope (affineLoadedMass H₀ A B x q) A B parameterFraction
    let g := fun q=>affineSourceSlope (affineLoadedMass H₀ A B x q) A B (fun _=>1/6)
    let γpair := -c/2*(∫ q,f q ∂R)
    let γoffset := -c/2*(∫ q,g q ∂R)
    γoffset≤γpair ∧ (0<R {q | affineUnequalEvent (affineLoadedMass H₀ A B x q) A B}→γoffset<γpair) := by
  intro R f g γpair γoffset
  have P : Continuous parameterFraction := by unfold parameterFraction; fun_prop
  have IF : Integrable f R := affine_source_slope_load_integrable _ _ _ _ _ _ H PA PB _ P.continuousOn
  have IG : Integrable g R := affine_source_slope_load_integrable _ _ _ _ _ _ H PA PB _ continuousOn_const
  have E : ∀ᵐ q ∂R, f q≤g q ∧
      (affineUnequalEvent (affineLoadedMass H₀ A B x q) A B→f q<g q) := by
    filter_upwards [exposure_support_inner a b] with q T
    have D : (affineLoadedMass H₀ A B x q).PosDef :=
      affine_loaded_mass_posDef _ _ _ _ _ H PA PB T.1.1.le T.2.1.le
    exact affine_source_unequal_law_at_load _ _ _ D (W q
      ⟨⟨T.1.1.le,T.1.2⟩,⟨T.2.1.le,T.2.2⟩⟩ D)
  have N : -c/2<0 := by linarith
  refine ⟨mul_le_mul_of_nonpos_left (integral_mono_ae IF IG (E.mono fun _ U=>U.1)) N.le,fun M=>?_⟩
  have SP : {q | affineUnequalEvent (affineLoadedMass H₀ A B x q) A B} ≤ᵐ[R]
      Function.support (fun q=>g q-f q) := by
    filter_upwards [E] with q T Q
    exact (sub_pos.2 (T.2 Q)).ne'
  have A : 0<∫ q,g q-f q ∂R := by
    rw [integral_pos_iff_support_of_nonneg_ae (E.mono fun _ T=>sub_nonneg.2 T.1) (IG.sub IF)]
    exact M.trans_le (measure_mono_ae SP)
  rw [integral_sub IG IF] at A
  exact mul_lt_mul_of_neg_left (sub_pos.1 A) N

#print axioms affine_source_slope_actual_entries
#print axioms affine_source_unequal_law_at_load
#print axioms affine_loaded_source_strict_slope_comparison
end
end SAQG.Full.Dynamics
