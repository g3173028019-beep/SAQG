import Dynamics.ShearClosedFormPhysical
import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-! §15.3: the densely defined, self-adjoint positive mass-squared
operator associated to the actual closed relative-energy form.
The proof constructs (1+A)^{-1} by Hilbert graph projection and proves
adjoint graph equality from symmetry and surjectivity. No spectral
equation, self-adjointness, or wave evolution is an assumed field. -/
namespace SAQG.Full.Dynamics
open MeasureTheory Set Filter
open scoped Topology ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 750000

abbrev ShearEnergyLp (P : PositiveShearMeasure) := WithLp 2 (ShearL2 P×ShearL2 P)

def shearHilbertRead (P : PositiveShearMeasure) : (ℝ×ShearL2 P) →L[ℝ] ShearEnergyLp P :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (ShearL2 P) (ShearL2 P)).symm.toContinuousLinearMap.comp
    (shearEnergyGraph P)

def shearHilbertFormGraph (P : PositiveShearMeasure) : Submodule ℝ (ShearEnergyLp P) :=
  LinearMap.range (shearHilbertRead P : (ℝ×ShearL2 P) →ₗ[ℝ] ShearEnergyLp P)

private theorem shearHilbertFormGraph_closed (P : PositiveShearMeasure) (hF : 0<P.mass) :
    IsClosed (shearHilbertFormGraph P : Set (ShearEnergyLp P)) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (ShearL2 P) (ShearL2 P)
  have E : (shearHilbertFormGraph P : Set (ShearEnergyLp P)) =
      e ⁻¹' (Set.range (shearEnergyGraph P)) := by
    ext p
    change (∃ v,shearHilbertRead P v=p) ↔ (∃ v,shearEnergyGraph P v=e p)
    constructor
    · rintro ⟨v,h⟩
      exact ⟨v,by rw [←h]; exact (e.apply_symm_apply _).symm⟩
    · rintro ⟨v,h⟩
      exact ⟨v,by change e.symm (shearEnergyGraph P v)=p; rw [h,e.symm_apply_apply]⟩
  rw [E]
  exact (shear_common_energy_form_closed P hF).preimage e.continuous

private theorem shear_weak_shifted_solves (P : PositiveShearMeasure) (hF : 0<P.mass)
    (f : ShearL2 P) :
    ∃ v : ℝ×ShearL2 P, ∀ w : ℝ×ShearL2 P,
        ⟪f-shearDisplacementL P v,shearDisplacementL P w⟫_ℝ = ⟪v.2,w.2⟫_ℝ := by
  let K := shearHilbertFormGraph P
  let _ : CompleteSpace K := (shearHilbertFormGraph_closed P hF).completeSpace_coe
  let x : ShearEnergyLp P := WithLp.toLp 2 (f,0)
  obtain ⟨v,hv⟩ : ∃ v, shearHilbertRead P v=K.starProjection x :=
    K.starProjection_apply_mem x
  refine ⟨v,fun w => ?_⟩
  have Z := Submodule.starProjection_inner_eq_zero (K:=K) x (shearHilbertRead P w) ⟨w,rfl⟩
  rw [←hv,inner_sub_left,WithLp.prod_inner_apply,WithLp.prod_inner_apply] at Z
  change ⟪f,shearDisplacementL P w⟫_ℝ+⟪0,w.2⟫_ℝ-
    (⟪shearDisplacementL P v,shearDisplacementL P w⟫_ℝ+⟪v.2,w.2⟫_ℝ)=0 at Z
  rw [inner_zero_left,add_zero] at Z
  rw [inner_sub_left]
  linarith

/-- The literal operator graph of q (in the Hilbert-space inner product),
rather than a declaration of an assumed positive mass operator. -/
def shearMassGraph (P : PositiveShearMeasure) : Submodule ℝ (ShearL2 P×ShearL2 P) where
  carrier := {p | ∃ v : ℝ×ShearL2 P, shearDisplacementL P v=p.1 ∧
    ∀ w : ℝ×ShearL2 P, ⟪p.2,shearDisplacementL P w⟫_ℝ=⟪v.2,w.2⟫_ℝ}
  zero_mem' := by
    refine ⟨0,map_zero _,fun w => ?_⟩
    change ⟪(0:ShearL2 P),shearDisplacementL P w⟫_ℝ=⟪0,w.2⟫_ℝ
    simp only [inner_zero_left]
  add_mem' := by
    rintro p q ⟨v,vY,V⟩ ⟨u,uY,U⟩
    refine ⟨v+u,by rw [map_add,vY,uY]; rfl,fun w=>?_⟩
    change ⟪p.2+q.2,shearDisplacementL P w⟫_ℝ=⟪v.2+u.2,w.2⟫_ℝ
    rw [inner_add_left,inner_add_left,V,U]
  smul_mem' := by
    rintro c p ⟨v,vY,V⟩
    refine ⟨c•v,by rw [map_smul,vY]; rfl,fun w=>?_⟩
    change ⟪c•p.2,shearDisplacementL P w⟫_ℝ=⟪c•v.2,w.2⟫_ℝ
    rw [inner_smul_left,inner_smul_left,V]

theorem shearMassGraph_positive_read (P : PositiveShearMeasure)
    {Y a : ShearL2 P} (H : (Y,a)∈shearMassGraph P) :
    ∃ v : ℝ×ShearL2 P, shearDisplacementL P v=Y ∧ ⟪a,Y⟫_ℝ=‖v.2‖^2 := by
  obtain ⟨v,E,Hv⟩ := H
  refine ⟨v,E,?_⟩
  simpa only [E,real_inner_self_eq_norm_sq] using Hv v

private theorem shearMassGraph_unique (P : PositiveShearMeasure) (p : ShearL2 P×ShearL2 P)
    (H : p∈shearMassGraph P) (Z : p.1=0) : p.2=0 := by
  obtain ⟨v,E,V⟩ := H
  have W := V v
  rw [E,Z,inner_zero_right,real_inner_self_eq_norm_sq] at W
  have j : v.2=0 := norm_eq_zero.1 (sq_eq_zero_iff.1 W.symm)
  apply (shear_displacement_domain_dense P).eq_zero_of_inner_left ℝ
  intro w
  rw [V,j,inner_zero_left]

theorem shearMassGraph_symmetric (P : PositiveShearMeasure) {Y a Z b : ShearL2 P}
    (H : (Y,a)∈shearMassGraph P) (J : (Z,b)∈shearMassGraph P) :
    ⟪a,Z⟫_ℝ=⟪Y,b⟫_ℝ := by
  obtain ⟨v,E,V⟩ := H
  obtain ⟨w,F,W⟩ := J
  change shearDisplacementL P v=Y at E
  change shearDisplacementL P w=Z at F
  calc
    _ = ⟪v.2,w.2⟫_ℝ := by simpa only [F] using V w
    _ = ⟪w.2,v.2⟫_ℝ := real_inner_comm w.2 v.2
    _ = ⟪b,Y⟫_ℝ := by simpa only [E] using (W v).symm
    _ = _ := real_inner_comm Y b

private theorem shearMassGraph_shifted_surj (P : PositiveShearMeasure) (hF : 0<P.mass) (f : ShearL2 P) :
    ∃ Y a, (Y,a)∈shearMassGraph P ∧ Y+a=f := by
  obtain ⟨v,H⟩ := shear_weak_shifted_solves P hF f
  exact ⟨shearDisplacementL P v,f-shearDisplacementL P v,⟨v,rfl,H⟩,by abel⟩

theorem shear_mass_graph_self_adjoint (P : PositiveShearMeasure) (hF : 0<P.mass) :
    (shearMassGraph P).adjoint=shearMassGraph P := by
  ext ⟨u,v⟩
  rw [Submodule.mem_adjoint_iff]
  simp only [sub_eq_zero]
  constructor
  · intro H
    obtain ⟨Y,a,J,A⟩ := shearMassGraph_shifted_surj P hF (u+v)
    let d := u-Y
    have e : v-a=-d := by
      calc
        _ = (u+v)-(Y+a)-d := by unfold d; abel
        _ = _ := by rw [A,sub_self,zero_sub]
    have O (Z b : ShearL2 P) (K : (Z,b)∈shearMassGraph P) : ⟪Z+b,d⟫_ℝ=0 := by
      have Q := H Z b K
      have R := shearMassGraph_symmetric P K J
      have S : ⟪b,d⟫_ℝ= -⟪Z,d⟫_ℝ := by
        unfold d
        rw [inner_sub_right,Q,R,←inner_sub_right,e,inner_neg_right]
      rw [inner_add_left,S,add_neg_cancel]
    obtain ⟨Z,b,K,B⟩ := shearMassGraph_shifted_surj P hF d
    have D := O Z b K
    rw [B,real_inner_self_eq_norm_sq] at D
    have D0 : d=0 := norm_eq_zero.1 (sq_eq_zero_iff.1 D)
    have uY : u=Y := sub_eq_zero.1 D0
    have va : v=a := sub_eq_zero.1 (by rw [e,D0,neg_zero])
    simpa only [uY,va] using J
  · intro H Y a J
    exact shearMassGraph_symmetric P J H

def shearMassOperator (P : PositiveShearMeasure) : ShearL2 P →ₗ.[ℝ] ShearL2 P :=
  (shearMassGraph P).toLinearPMap

theorem shearMassOperator_graph (P : PositiveShearMeasure) :
    (shearMassOperator P).graph=shearMassGraph P :=
  (shearMassGraph P).toLinearPMap_graph_eq (shearMassGraph_unique P)

private theorem shearMassOperator_dense_domain (P : PositiveShearMeasure) (hF : 0<P.mass) :
    Dense ((shearMassOperator P).domain : Set (ShearL2 P)) := by
  let T := shearMassOperator P
  have ortho : T.domainᗮ=⊥ := by
    apply (Submodule.eq_bot_iff _).2
    intro x X
    have H := (Submodule.mem_orthogonal T.domain x).1 X
    obtain ⟨Y,a,J,E⟩ := shearMassGraph_shifted_surj P hF x
    have HY : Y∈T.domain := by
      change Y∈(shearMassGraph P).map (LinearMap.fst ℝ _ _)
      exact ⟨(Y,a),J,rfl⟩
    obtain ⟨v,_,V⟩ := shearMassGraph_positive_read P J
    have W := H Y HY
    rw [←E,inner_add_right,real_inner_self_eq_norm_sq,real_inner_comm a Y,V] at W
    have Y0 : Y=0 := norm_eq_zero.1 (sq_eq_zero_iff.1 (by nlinarith [sq_nonneg ‖v.2‖]))
    have a0 : a=0 := shearMassGraph_unique P (Y,a) J Y0
    rw [Y0,a0,zero_add] at E
    exact E.symm
  have U := (T.domain.topologicalClosure_eq_top_iff).2 ortho
  intro Y
  rw [←Submodule.topologicalClosure_coe,U]
  trivial

theorem shear_mass_operator_self_adjoint (P : PositiveShearMeasure) (hF : 0<P.mass) :
    IsSelfAdjoint (shearMassOperator P) := by
  apply LinearPMap.isSelfAdjoint_def.2
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint (shearMassOperator_dense_domain P hF),
    shearMassOperator_graph,shear_mass_graph_self_adjoint P hF]

theorem shear_mass_operator_positive_and_gap (P : PositiveShearMeasure)
    (Y : (shearMassOperator P).domain) :
    P.minGap*‖(Y:ShearL2 P)-(shearCommonLine P).starProjection Y‖^2 ≤
      ⟪shearMassOperator P Y,(Y:ShearL2 P)⟫_ℝ := by
  have H : ((Y:ShearL2 P),shearMassOperator P Y)∈(shearMassOperator P).graph := by
    rw [LinearPMap.mem_graph_iff]
    exact ⟨Y,rfl,rfl⟩
  rw [shearMassOperator_graph] at H
  obtain ⟨v,E,V⟩ := H
  change shearDisplacementL P v=(Y:ShearL2 P) at E
  have G := shear_form_gap_orthogonal P v
  rw [(shear_energy_graph_relative_form P v.2).2,E] at G
  have W : ⟪shearMassOperator P Y,(Y:ShearL2 P)⟫_ℝ=‖v.2‖^2 := by
    simpa only [E,real_inner_self_eq_norm_sq] using V v
  exact G.trans_eq W.symm

private instance shear_mass_op_finite (P : PositiveShearMeasure) : IsFiniteMeasure P.mu := P.finite

private theorem shear_displacement_common (P : PositiveShearMeasure) (h : ℝ) :
    shearDisplacementL P (h,0)=h•Lp.const 2 P.mu (1:ℝ) := by
  change Lp.const 2 P.mu h+(energyRelativeL P) 0=_
  rw [map_zero,add_zero]
  change Lp.constL 2 P.mu ℝ h=h•Lp.constL 2 P.mu ℝ 1
  rw [←map_smul,smul_eq_mul,mul_one]

theorem shear_mass_operator_kernel_common_line (P : PositiveShearMeasure) (Y : ShearL2 P) :
    (Y,0)∈(shearMassOperator P).graph ↔ Y∈shearCommonLine P := by
  rw [shearMassOperator_graph]
  constructor
  · rintro ⟨v,E,V⟩
    have H := V v
    change ⟪(0:ShearL2 P),shearDisplacementL P v⟫_ℝ=⟪v.2,v.2⟫_ℝ at H
    rw [inner_zero_left,real_inner_self_eq_norm_sq] at H
    have J : v.2=0 := norm_eq_zero.1 (sq_eq_zero_iff.1 H.symm)
    have e : v=(v.1,0) := Prod.ext rfl J
    rw [e,shear_displacement_common] at E
    exact Submodule.mem_span_singleton.2 ⟨v.1,E⟩
  · intro H
    obtain ⟨h,hY⟩ := Submodule.mem_span_singleton.1 H
    refine ⟨(h,0),(shear_displacement_common P h).trans hY,?_⟩
    intro w
    change ⟪(0:ShearL2 P),shearDisplacementL P w⟫_ℝ=⟪0,w.2⟫_ℝ
    simp only [inner_zero_left]

theorem shear_common_line_has_one_dimension (P : PositiveShearMeasure) (hF : 0<P.mass) :
    Module.finrank ℝ (shearCommonLine P)=1 := by
  unfold shearCommonLine
  apply finrank_span_singleton
  intro E
  have Q : ‖Lp.const 2 P.mu (1:ℝ)‖=Real.sqrt P.mass := by
    rw [Lp.norm_const' (p:=2) (μ:=P.mu) (c:=(1:ℝ)) (by norm_num) ENNReal.ofNat_ne_top]
    rw [Real.sqrt_eq_rpow]
    norm_num [PositiveShearMeasure.mass]
  rw [E,norm_zero] at Q
  exact (Real.sqrt_pos.2 hF).ne' Q.symm

#print axioms shear_common_line_has_one_dimension
#print axioms shear_mass_operator_kernel_common_line
#print axioms shear_mass_operator_self_adjoint
#print axioms shear_mass_operator_positive_and_gap
end
end SAQG.Full.Dynamics
