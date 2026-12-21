import Dynamics.Moments
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Topology.MetricSpace.Antilipschitz

/-! §15.3: exact closed kinetic/relative-energy graph. We use the
energy coordinate j(s)=√s g(s), retaining the stated Hilbert norm of
Y and never expanding a divergent ∫s dμ. -/
namespace SAQG.Full.Dynamics
open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology ENNReal NNReal
noncomputable section
set_option maxHeartbeats 530000

abbrev ShearL2 (P : PositiveShearMeasure) := Lp ℝ 2 P.mu

private instance local_shear_finite (P : PositiveShearMeasure) : IsFiniteMeasure P.mu := P.finite

private def relativeWeight (s : ℝ) : ℝ := (Real.sqrt s)⁻¹

private theorem relative_weight_bound (P : PositiveShearMeasure) :
    ∀ᵐ s ∂P.mu, 0≤relativeWeight s ∧ relativeWeight s≤relativeWeight P.minGap := by
  filter_upwards [P.gap] with s h
  exact ⟨inv_nonneg.2 (Real.sqrt_nonneg _),
    inv_anti₀ (Real.sqrt_pos.2 P.gap_pos) (Real.sqrt_le_sqrt h)⟩

private theorem relativeWeight_measurable : Measurable relativeWeight := by unfold relativeWeight; fun_prop

private theorem energy_relative_mem (P : PositiveShearMeasure) (j : ShearL2 P) :
    MemLp (fun s => relativeWeight s*j s) 2 P.mu := by
  apply (Lp.memLp j).const_mul (relativeWeight P.minGap) |>.of_le
    (relativeWeight_measurable.aestronglyMeasurable.mul (Lp.aestronglyMeasurable j))
  filter_upwards [relative_weight_bound P] with s h
  change ‖relativeWeight s*j s‖ ≤ ‖relativeWeight P.minGap*j s‖
  simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg h.1,
    abs_of_nonneg (show 0≤relativeWeight P.minGap from inv_nonneg.2 (Real.sqrt_nonneg _))]
  exact mul_le_mul_of_nonneg_right h.2 (abs_nonneg _)

def energyRelative (P : PositiveShearMeasure) (j : ShearL2 P) : ShearL2 P :=
  (energy_relative_mem P j).toLp (fun s => relativeWeight s*j s)

theorem energy_relative_ae (P : PositiveShearMeasure) (j : ShearL2 P) :
    ⇑(energyRelative P j)=ᵐ[P.mu] fun s => (Real.sqrt s)⁻¹*j s :=
  (energy_relative_mem P j).coeFn_toLp

theorem energy_relative_norm (P : PositiveShearMeasure) (j : ShearL2 P) :
    ‖energyRelative P j‖≤(Real.sqrt P.minGap)⁻¹*‖j‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [energy_relative_ae P j,relative_weight_bound P] with s h r
  rw [h,norm_mul]
  change ‖relativeWeight s‖ * ‖j s‖ ≤ relativeWeight P.minGap * ‖j s‖
  rw [Real.norm_eq_abs,abs_of_nonneg r.1]
  exact mul_le_mul_of_nonneg_right r.2 (norm_nonneg _)

def energyRelativeL (P : PositiveShearMeasure) : ShearL2 P →L[ℝ] ShearL2 P :=
  (show ShearL2 P →ₗ[ℝ] ShearL2 P from
    { toFun := energyRelative P
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [energy_relative_ae P (u+v),energy_relative_ae P u,energy_relative_ae P v,
          Lp.coeFn_add u v,Lp.coeFn_add (energyRelative P u) (energyRelative P v)] with s e f g h i
        rw [e,h,i]
        change (Real.sqrt s)⁻¹*(u s+v s)=energyRelative P u s+energyRelative P v s
        rw [f,g,mul_add]
      map_smul' := by
        intro r u
        apply Lp.ext
        filter_upwards [energy_relative_ae P (r•u),energy_relative_ae P u,Lp.coeFn_smul r u,
          Lp.coeFn_smul r (energyRelative P u)] with s e f g h
        change energyRelative P (r•u) s=(r•energyRelative P u) s
        rw [e,g,h]
        change (Real.sqrt s)⁻¹*(r•u s)=r•energyRelative P u s
        rw [f]
        simp only [smul_eq_mul]
        ring }).mkContinuous ((Real.sqrt P.minGap)⁻¹) (energy_relative_norm P)

def shearDisplacementL (P : PositiveShearMeasure) : (ℝ×ShearL2 P) →L[ℝ] ShearL2 P :=
  ((Lp.constL 2 P.mu ℝ).comp (ContinuousLinearMap.fst ℝ ℝ (ShearL2 P))) +
    (energyRelativeL P).comp (ContinuousLinearMap.snd ℝ ℝ (ShearL2 P))

def shearEnergyGraph (P : PositiveShearMeasure) : (ℝ×ShearL2 P) →L[ℝ] (ShearL2 P×ShearL2 P) :=
  (shearDisplacementL P).prod (ContinuousLinearMap.snd ℝ ℝ (ShearL2 P))

theorem shear_displacement_read (P : PositiveShearMeasure) (v : ℝ×ShearL2 P) :
    ⇑(shearDisplacementL P v)=ᵐ[P.mu] (fun s => v.1+(Real.sqrt s)⁻¹*v.2 s) := by
  change ⇑(Lp.const 2 P.mu v.1+energyRelative P v.2)=ᵐ[P.mu] _
  filter_upwards [Lp.coeFn_add (Lp.const 2 P.mu v.1) (energyRelative P v.2),
    Lp.coeFn_const 2 P.mu v.1,energy_relative_ae P v.2] with s a b c
  rw [a]
  change Lp.const 2 P.mu v.1 s+energyRelative P v.2 s=_
  rw [b,c]
  rfl

theorem shear_energy_graph_relative_form (P : PositiveShearMeasure) (j : ShearL2 P) :
    Integrable (fun s => s*(energyRelative P j s)^2) P.mu ∧
      (∫ s, s*(energyRelative P j s)^2 ∂P.mu)=‖j‖^2 := by
  have I := (Lp.memLp j).integrable_sq
  have E : (fun s => s*(energyRelative P j s)^2)=ᵐ[P.mu] (fun s => (j s)^2) := by
    filter_upwards [energy_relative_ae P j,P.gap] with s a h
    have H : 0<s := P.gap_pos.trans_le h
    rw [a,mul_pow,inv_pow,Real.sq_sqrt H.le]
    field_simp [H.ne']
  refine ⟨I.congr E.symm,?_⟩
  rw [integral_congr_ae E]
  have K := real_inner_self_eq_norm_sq j
  rw [MeasureTheory.L2.inner_def] at K
  simpa only [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs] using K

theorem shear_common_energy_form_closed (P : PositiveShearMeasure)
    (hF : 0<P.mass) : IsClosed (Set.range (shearEnergyGraph P)) := by
  let c := (Real.sqrt P.minGap)⁻¹
  let a := (Real.sqrt P.mass)⁻¹
  let K : ℝ≥0 := Real.toNNReal (1+a*(1+c))
  have ca : 0≤a := inv_nonneg.2 (Real.sqrt_nonneg _)
  have cc : 0≤c := inv_nonneg.2 (Real.sqrt_nonneg _)
  have f : (K:ℝ)=1+a*(1+c) := Real.coe_toNNReal _ (by positivity)
  have G (v : ℝ×ShearL2 P) : ‖v‖≤(K:ℝ)*‖shearEnergyGraph P v‖ := by
    let Y := shearDisplacementL P v
    have V : shearEnergyGraph P v=(Y,v.2) := rfl
    have YN : ‖Y‖≤‖shearEnergyGraph P v‖ := by rw [V]; exact le_max_left _ _
    have jN : ‖v.2‖≤‖shearEnergyGraph P v‖ := by rw [V]; exact le_max_right _ _
    have T : ‖Lp.const 2 P.mu v.1‖=‖v.1‖*Real.sqrt P.mass := by
      rw [Lp.norm_const' (p:=2) (μ:=P.mu) (c:=v.1) (by norm_num) ENNReal.ofNat_ne_top]
      rw [Real.sqrt_eq_rpow]
      norm_num [PositiveShearMeasure.mass]
    have U : ‖v.1‖*Real.sqrt P.mass≤‖Y‖+c*‖v.2‖ := by
      rw [← T]
      have B : Lp.const 2 P.mu v.1=Y-energyRelative P v.2 := by
        change _=Lp.const 2 P.mu v.1+energyRelative P v.2-energyRelative P v.2
        abel
      rw [B]
      exact (norm_sub_le _ _).trans (add_le_add_right (energy_relative_norm P v.2) _)
    have ps : 0<Real.sqrt P.mass := Real.sqrt_pos.2 hF
    have vN : ‖v.1‖≤a*(‖Y‖+c*‖v.2‖) := by
      unfold a
      rw [inv_mul_eq_div]
      exact (le_div_iff₀ ps).2 U
    have F : ‖v.1‖≤a*(1+c)*‖shearEnergyGraph P v‖ := by
      have h := add_le_add YN (mul_le_mul_of_nonneg_left jN cc)
      exact vN.trans ((mul_le_mul_of_nonneg_left h ca).trans_eq (by ring))
    change max ‖v.1‖ ‖v.2‖≤_
    rw [f,add_mul,one_mul]
    exact max_le_iff.2 ⟨by linarith [norm_nonneg (shearEnergyGraph P v)],
      jN.trans (le_add_of_nonneg_right (by positivity))⟩
  have J : AntilipschitzWith K (shearEnergyGraph P) := by
    apply antilipschitzWith_iff_le_mul_dist.2
    intro v w
    simpa only [dist_eq_norm,map_sub] using G (v-w)
  exact J.isClosed_range (shearEnergyGraph P).uniformContinuous

theorem shear_zero_form_iff_common_displacement (P : PositiveShearMeasure) (j : ShearL2 P) :
    (∫ s, s*(energyRelative P j s)^2 ∂P.mu)=0 ↔ j=0 := by
  rw [(shear_energy_graph_relative_form P j).2]
  simp

theorem shear_unique_decomposition_if_first_moment_infinite (P : PositiveShearMeasure)
    (H : ¬ Integrable (fun s : ℝ => s) P.mu) :
    Function.Injective (shearDisplacementL P) := by
  apply (LinearMap.ker_eq_bot).1
  apply (Submodule.eq_bot_iff _).2
  intro v hv
  have Z : shearDisplacementL P v=0 := hv
  have E := shear_displacement_read P v
  rw [Z] at E
  have Q : ∀ᵐ s ∂P.mu, (v.2 s)^2=v.1^2*s := by
    filter_upwards [E,Lp.coeFn_zero ℝ 2 P.mu,P.gap] with s e h g
    rw [h] at e
    have hp := P.gap_pos.trans_le g
    have sq := Real.sq_sqrt hp.le
    have p := Real.sqrt_pos.2 hp
    have J : v.2 s=-(v.1*Real.sqrt s) := by
      have e0 : (0:ℝ)=v.1+(Real.sqrt s)⁻¹*v.2 s := by simpa only [Pi.zero_apply] using e
      have R : v.2 s/Real.sqrt s=-v.1 := by rw [inv_mul_eq_div] at e0; linarith
      simpa only [neg_mul] using (div_eq_iff p.ne').1 R
    rw [J,neg_sq,mul_pow,sq]
  have L : v.1=0 := by
    by_contra N
    apply H
    have I := (Lp.memLp v.2).integrable_sq.const_mul (v.1^2)⁻¹
    apply I.congr
    filter_upwards [Q] with s h
    rw [h]
    field_simp [N]
  have J : v.2=0 := by
    apply Lp.ext
    filter_upwards [Q,Lp.coeFn_zero ℝ 2 P.mu] with s q e
    rw [L,zero_pow (by decide : (2:ℕ)≠0),zero_mul] at q
    exact (sq_eq_zero_iff.1 q).trans e.symm
  exact Prod.ext L J

#print axioms shear_energy_graph_relative_form
#print axioms shear_common_energy_form_closed
#print axioms shear_unique_decomposition_if_first_moment_infinite
end
end SAQG.Full.Dynamics
