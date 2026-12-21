import Foundation.NormalFunctional

/-! Tangential generator and its compatibility with the same actual
normal sheet Hamiltonian. These are fixed-background matter
brackets; endpoint terms are retained, and no gravity or extended
junction bracket is inferred. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
open Set MeasureTheory
open scoped RealInnerProductSpace
namespace SAQG.Foundation.NormalCut

variable {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

variable (D : SmoothCanonicalCut E X)

noncomputable def tangentGenerator (v : ℝ → ℝ) (l r : ℝ) : ℝ :=
  ∫ s in l..r, v s * ⟪D.pCan s,actualTangent D s⟫

noncomputable def tangentFlowZ (v : ℝ → ℝ) (s : ℝ) : E := v s • actualTangent D s
noncomputable def tangentFlowP (v : ℝ → ℝ) (s : ℝ) : E := deriv (fun y => v y • D.pCan y) s

noncomputable def tangentBracketDensity (v w : ℝ → ℝ) (s : ℝ) : ℝ :=
  ⟪-tangentFlowP D v s,tangentFlowZ D w s⟫ - ⟪-tangentFlowP D w s,tangentFlowZ D v s⟫

theorem deriv_smul_cut {f : ℝ → ℝ} {g : ℝ → E} {s : ℝ}
    (hf : DifferentiableAt ℝ f s) (hg : DifferentiableAt ℝ g s) :
    deriv (fun y => f y • g y) s = deriv f s • g s + f s • deriv g s := by
  have h : HasDerivAt (fun y => f y • g y) (f s • deriv g s + deriv f s • g s) s :=
    hf.hasDerivAt.smul hg.hasDerivAt
  exact h.deriv.trans (add_comm _ _)

theorem tangentBracketDensity_exact (v w : ℝ → ℝ) (hv : ContDiff ℝ 1 v)
    (hw : ContDiff ℝ 1 w) (s : ℝ) :
    tangentBracketDensity D v w s = (v s*deriv w s-w s*deriv v s)*actualConstraint D s := by
  unfold tangentBracketDensity tangentFlowP tangentFlowZ
  rw [deriv_smul_cut (hv.differentiable (by decide) s) (D.p_smooth.differentiable (by decide) s),
    deriv_smul_cut (hw.differentiable (by decide) s) (D.p_smooth.differentiable (by decide) s),
    actualConstraint_canonical]
  simp only [inner_neg_left,inner_add_left,real_inner_smul_left,real_inner_smul_right]
  ring

theorem tangentBracket_exact (v w : ℝ → ℝ) (hv : ContDiff ℝ 1 v)
    (hw : ContDiff ℝ 1 w) (l r : ℝ) :
    (∫ s in l..r, tangentBracketDensity D v w s) =
      tangentGenerator D (fun s => v s*deriv w s-w s*deriv v s) l r := by
  apply intervalIntegral.integral_congr
  intro s _
  rw [tangentBracketDensity_exact D v w hv hw s, actualConstraint_canonical]

noncomputable def tangentGeneratorVaried (g : ℝ → ℝ) (u v : ℝ → E) (l r τ : ℝ) : ℝ :=
  ∫ s in l..r, g s * ⟪D.pCan s+τ • v s, actualTangent D s+τ • deriv u s⟫

/-- Actual weak derivative of the tangent constraint functional,
showing explicitly the canonical z-gradient and the same
endpoint complement before a support condition is imposed. -/
theorem tangentGenerator_actual_firstVariation (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g)
    (u v : ℝ → E) (hu : ContDiff ℝ 1 u) (hv : Continuous v) (l r : ℝ) :
    HasDerivAt (tangentGeneratorVaried D g u v l r)
      ((∫ s in l..r, ⟪-tangentFlowP D g s,u s⟫+⟪tangentFlowZ D g s,v s⟫) +
        (⟪g r • D.pCan r,u r⟫-⟪g l • D.pCan l,u l⟫)) 0 := by
  let F := fun s => g s*⟪D.pCan s,actualTangent D s⟫
  let L := fun s => g s*⟪D.pCan s,deriv u s⟫
  let M := fun s => g s*⟪v s,actualTangent D s⟫
  let Q := fun s => g s*⟪v s,deriv u s⟫
  have hu' := hu.continuous_deriv (by decide)
  have hq := (tangent_contDiff_one D).continuous
  have hiF : IntervalIntegrable F volume l r :=
    (hg.continuous.mul (D.p_smooth.continuous.inner hq)).intervalIntegrable l r
  have hiL : IntervalIntegrable L volume l r :=
    (hg.continuous.mul (D.p_smooth.continuous.inner hu')).intervalIntegrable l r
  have hiM : IntervalIntegrable M volume l r := (hg.continuous.mul (hv.inner hq)).intervalIntegrable l r
  have hiQ : IntervalIntegrable Q volume l r := (hg.continuous.mul (hv.inner hu')).intervalIntegrable l r
  have he : tangentGeneratorVaried D g u v l r =
      fun t => (∫ s in l..r, F s)+t*((∫ s in l..r, L s)+(∫ s in l..r, M s)) +
        (t*t)*(∫ s in l..r, Q s) := by
    funext t
    have hf : tangentGeneratorVaried D g u v l r t =
        ∫ s in l..r, F s+t*(L s+M s)+(t*t)*Q s := by
      unfold tangentGeneratorVaried
      apply intervalIntegral.integral_congr
      intro s _
      simp only [F,L,M,Q,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
        tangentGeneratorVaried]
      ring
    rw [hf]
    have hiLM : IntervalIntegrable (fun s => L s+M s) volume l r := hiL.add hiM
    have hiF' : IntervalIntegrable (fun s => F s+t*(L s+M s)) volume l r := hiF.add (hiLM.const_mul t)
    rw [intervalIntegral.integral_add hiF' (hiQ.const_mul (t*t)),
      intervalIntegral.integral_add hiF (hiLM.const_mul t),intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_add hiL hiM]
  let f := ∫ s in l..r, F s
  let k := (∫ s in l..r, L s)+(∫ s in l..r, M s)
  let q := ∫ s in l..r, Q s
  have d1 : HasDerivAt (fun t : ℝ => t*k) (1*k) 0 := (hasDerivAt_id (0:ℝ)).mul_const k
  have d2 : HasDerivAt (fun t : ℝ => (t*t)*q) ((1*0+0*1)*q) 0 :=
    ((hasDerivAt_id (0:ℝ)).mul (hasDerivAt_id (0:ℝ))).mul_const q
  have hh : HasDerivAt (fun t : ℝ => f+t*k+(t*t)*q) (0+1*k+(1*0+0*1)*q) 0 :=
    ((hasDerivAt_const (0:ℝ) f).add d1).add d2
  have hD : HasDerivAt (tangentGeneratorVaried D g u v l r) k 0 := by
    rw [he]
    convert hh using 1 <;> simp
  have hL : (∫ s in l..r, L s) =
      ⟪g r • D.pCan r,u r⟫-⟪g l • D.pCan l,u l⟫ -
        ∫ s in l..r, ⟪tangentFlowP D g s,u s⟫ := by
    simpa only [L,real_inner_smul_left,tangentFlowP] using
      normal_inner_integral_by_parts (fun s => g s • D.pCan s) u (hg.smul D.p_smooth) hu l r
  have hM : (∫ s in l..r, M s) = ∫ s in l..r, ⟪tangentFlowZ D g s,v s⟫ := by
    apply intervalIntegral.integral_congr
    intro s _
    simp only [M,tangentFlowZ,real_inner_smul_left]
    rw [real_inner_comm (v s)]
  have hiP : IntervalIntegrable (fun s => ⟪tangentFlowP D g s,u s⟫) volume l r :=
    ((((hg.smul D.p_smooth).continuous_deriv (by decide))).inner hu.continuous).intervalIntegrable l r
  have hiT : IntervalIntegrable (fun s => ⟪tangentFlowZ D g s,v s⟫) volume l r :=
    ((hg.continuous.smul hq).inner hv).intervalIntegrable l r
  simp only [inner_neg_left]
  have hiNeg : IntervalIntegrable (fun s => -⟪tangentFlowP D g s,u s⟫) volume l r := hiP.neg
  rw [intervalIntegral.integral_add hiNeg hiT,intervalIntegral.integral_neg]
  unfold k at hD
  rw [hL,hM] at hD
  convert hD using 1 <;> ring

theorem normalJetVariation_combo (T : ℝ) (B : LocalTwoForm E) (base : E →L[ℝ] X)
    (N : X → ℝ) (z q pc u u' v : E) (α β : ℝ) :
    normalJetVariation T B base N z q pc (α • u) (α • u'+β • q) (α • v+β • pc) =
      α * normalJetVariation T B base N z q pc u u' v +
      β * normalJetVariation T B base N z q pc 0 q pc := by
  unfold normalJetVariation lapsePositionGradient
  have hsmul (r : ℝ) (L : E →L[ℝ] E) (x : E) : (r • L) x = r • L x := rfl
  have hzero (x : E) : (0 : E →L[ℝ] E) x = 0 := rfl
  simp only [map_smul,map_zero,hsmul,
    hzero,inner_zero_right,inner_add_right,real_inner_smul_right,mul_zero,sub_zero,smul_eq_mul]
  ring

theorem normalJetVariation_density_homogeneous (T : ℝ) (B : LocalTwoForm E)
    (hB : IsSkewPotential B) (base : E →L[ℝ] X) (N : X → ℝ) (z q pc : E)
    (h : 0 < shellRad T (mechanicalMomentum B z q pc) q) :
    normalJetVariation T B base N z q pc 0 q pc = normalJetDensity T B base N z q pc := by
  let p := mechanicalMomentum B z q pc
  let e := shellEnergy T p q
  let f := lapseMomentumGradient T B base N z q pc
  have he : e^2 = shellRad T p q := Real.sq_sqrt h.le
  have hem : e ≠ 0 := (shellEnergy_pos T p q h).ne'
  have hBf : ⟪f,pc⟫+⟪B z f,q⟫ = ⟪f,p⟫ := by
    rw [hB z f q]
    unfold p mechanicalMomentum
    rw [inner_sub_right]
    ring
  unfold normalJetVariation lapsePositionGradient
  have hzero (x : E) : (0 : E →L[ℝ] E) x = 0 := rfl
  simp only [map_zero,hzero,inner_zero_right,mul_zero,sub_zero,zero_add]
  unfold lapseCanonicalJetGradient
  rw [inner_add_left,show ∀ x y z : ℝ, x+(y+z) = (x+z)+y by intros; ring]
  change (⟪f,pc⟫+⟪B z f,q⟫)+⟪(N (base z)*T^2/e) • q,q⟫ = N (base z)*e
  rw [hBf,real_inner_smul_left]
  change ⟪(N (base z)/e) • p,p⟫ + (N (base z)*T^2/e)*⟪q,q⟫ = N (base z)*e
  rw [real_inner_smul_left]
  have hR : ⟪p,p⟫ + T^2*⟪q,q⟫ = e^2 := he.symm
  calc
    _ = (N (base z)/e) * (⟪p,p⟫ + T^2*⟪q,q⟫) := by ring
    _ = _ := by rw [hR]; field_simp

noncomputable def normalCutDensity (N : SmoothLapse X) (s : ℝ) : ℝ :=
  normalJetDensity D.tension D.potential D.base N.field (D.z s) (actualTangent D s) (D.pCan s)

theorem normalCutDensity_derivative (N : SmoothLapse X) (s : ℝ) :
    deriv (normalCutDensity D N) s =
      normalJetVariation D.tension D.potential D.base N.field (D.z s)
        (actualTangent D s) (D.pCan s) (actualTangent D s)
        (deriv (actualTangent D) s) (deriv D.pCan s) :=
  (normalJetDensity_hasDerivAt D.tension D.potential D.base N.field D.B_skew
    (D.B_smooth.differentiable (by decide) _) (N.smooth.differentiable (by decide) _)
    (D.z_smooth.differentiable (by decide) s).hasDerivAt
    ((tangent_contDiff_one D).differentiable (by decide) s).hasDerivAt
    (D.p_smooth.differentiable (by decide) s).hasDerivAt (D.regular s)).deriv

theorem normalCutDensity_contDiff_one (N : SmoothLapse X) :
    ContDiff ℝ 1 (normalCutDensity D N) :=
  (smear_contDiff_one D N).mul (energy_contDiff_one D)

theorem mixed_normal_tangent_test_density (N : SmoothLapse X) (v : ℝ → ℝ)
    (hv : ContDiff ℝ 1 v) (s : ℝ) :
    normalJetVariation D.tension D.potential D.base N.field (D.z s)
      (actualTangent D s) (D.pCan s) (tangentFlowZ D v s)
      (deriv (tangentFlowZ D v) s) (tangentFlowP D v s) =
        deriv (fun y => v y * normalCutDensity D N y) s := by
  unfold tangentFlowZ tangentFlowP
  rw [deriv_smul_cut (hv.differentiable (by decide) s)
      ((tangent_contDiff_one D).differentiable (by decide) s),
    deriv_smul_cut (hv.differentiable (by decide) s) (D.p_smooth.differentiable (by decide) s),
    add_comm (deriv v s • actualTangent D s), add_comm (deriv v s • D.pCan s),
    normalJetVariation_combo]
  have hRad : 0 < shellRad D.tension
      (mechanicalMomentum D.potential (D.z s) (actualTangent D s) (D.pCan s)) (actualTangent D s) :=
    D.regular s
  rw [normalJetVariation_density_homogeneous D.tension D.potential D.B_skew D.base N.field
      (D.z s) (actualTangent D s) (D.pCan s) hRad,← normalCutDensity_derivative D N s]
  change _ = _
  have h : HasDerivAt (fun y : ℝ => v y * normalCutDensity D N y)
      (deriv v s * normalCutDensity D N s + v s * deriv (normalCutDensity D N) s) s :=
    (hv.differentiable (by decide) s).hasDerivAt.mul
      ((normalCutDensity_contDiff_one D N).differentiable (by decide) s).hasDerivAt
  rw [h.deriv]
  change v s * deriv (normalCutDensity D N) s + deriv v s * normalCutDensity D N s = _
  ring

theorem mixed_normal_tangent_exact_boundary (N : SmoothLapse X) (v : ℝ → ℝ)
    (hv : ContDiff ℝ 1 v) (l r : ℝ) :
    (∫ s in l..r, normalJetVariation D.tension D.potential D.base N.field (D.z s)
      (actualTangent D s) (D.pCan s) (tangentFlowZ D v s) (deriv (tangentFlowZ D v) s)
      (tangentFlowP D v s)) = v r*normalCutDensity D N r-v l*normalCutDensity D N l := by
  have hc : ContDiff ℝ 1 (fun s => v s*normalCutDensity D N s) :=
    hv.mul (normalCutDensity_contDiff_one D N)
  simp_rw [mixed_normal_tangent_test_density D N v hv]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => (hc.differentiable (by decide) s).hasDerivAt)
    ((hc.continuous_deriv (by decide)).intervalIntegrable l r)

end SAQG.Foundation.NormalCut
