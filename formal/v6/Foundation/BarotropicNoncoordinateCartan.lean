import Foundation.BarotropicClosedCoframe
import Foundation.OriginalReverseBarotropicRealization

/-! Original conserved two-stream stress is realized by a genuine
Cartan field directly in the existing physical coordinates. The same
loaded area metric and full ambient embedding wave density are recovered
without assuming an auxiliary-null coordinate chart. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2300000
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
noncomputable section
namespace SAQG.Foundation
def Sym2.slopePair (G : Sym2 ℝ) (a b : ℝ) : ℝ :=
  G.tt+G.ts*(a+b)+G.ss*a*b
end SAQG.Foundation
namespace SAQG.Foundation.WessZumino

def generalCartanAngles (α β : NullEmbedChart→ℝ) (p : NullEmbedChart) : Fin 3→ℝ :=
  ![α p+β p,-α p+β p,-2*β p]

def generalCartanField (α β : NullEmbedChart→ℝ) (hα : ContDiff ℝ 2 α) (hβ : ContDiff ℝ 2 β) :
    SmoothSU3 NullEmbedChart :=
  cartanPhaseField (generalCartanAngles α β)
    (fun i=>by
      fin_cases i
      · exact hα.add hβ
      · exact hα.neg.add hβ
      · exact contDiff_const.mul hβ)
    (fun p=>by change α p+β p+(-α p+β p)+(-2*β p)=0; ring)

theorem generalCartanField_current (α β : NullEmbedChart→ℝ) (hα : ContDiff ℝ 2 α)
    (hβ : ContDiff ℝ 2 β) (p v : NullEmbedChart) :
    current (generalCartanField α β hα hβ) p v =
      dR α p v • openCartanAxisU+dR β p v • openCartanAxisV := by
  have ha := (hα.differentiable (by decide) p).hasFDerivAt
  have hb := (hβ.differentiable (by decide) p).hasFDerivAt
  unfold generalCartanField openCartanAxisU openCartanAxisV
  rw [cartanPhaseField_current]
  ext i j
  by_cases E : i=j
  · subst j
    simp only [Matrix.diagonal_apply_eq, Matrix.add_apply, Matrix.smul_apply]
    fin_cases i
    · have h : HasFDerivAt (fun p=>generalCartanAngles α β p 0) _ p := ha.add hb
      change ((dR (fun y=>generalCartanAngles α β y 0) p v : ℝ):ℂ)*Complex.I=_
      rw [dR,h.fderiv]
      simp [nullCLM_add_apply,dR,Complex.real_smul]
      ring
    · have h : HasFDerivAt (fun p=>generalCartanAngles α β p 1) _ p := ha.neg.add hb
      change ((dR (fun y=>generalCartanAngles α β y 1) p v : ℝ):ℂ)*Complex.I=_
      rw [dR,h.fderiv]
      simp [nullCLM_add_apply,dR,Complex.real_smul]
      ring
    · have h : HasFDerivAt (fun p=>generalCartanAngles α β p 2) _ p := hb.const_mul (-2)
      change ((dR (fun y=>generalCartanAngles α β y 2) p v : ℝ):ℂ)*Complex.I=_
      rw [dR,h.fderiv]
      simp [dR,Complex.real_smul]
      ring
  · simp [Matrix.diagonal_apply_ne _ E]

theorem current_at_slope (U : SmoothSU3 NullEmbedChart) (p : NullEmbedChart) (a : ℝ) :
    current U p (1,a)=current U p nullU+a • current U p nullV := by
  have E : ((1,a):NullEmbedChart)=nullU+a • nullV := by simp [nullU,nullV]
  unfold current dM
  rw [E,map_add,map_smul,mul_add,mul_smul_comm]

theorem loaded_native_slope_pair (Q : NullTargetMetric NullEmbedChart)
    (U : SmoothSU3 NullEmbedChart) (κ : ℝ) (p : NullEmbedChart) (a b : ℝ) :
    (loadedCompactGamma κ (intrinsicNullQ Q p) (current U p nullU) (current U p nullV)).slopePair a b=
      Q.metric p (1,a) (1,b)+κ*cutTracePair (current U p (1,a)) (current U p (1,b)) := by
  have E : ((1,b):NullEmbedChart)=nullU+b • nullV := by simp [nullU,nullV]
  have q (k : NullEmbedChart) : Q.metric p k (1,b)=
      Q.metric p k nullU+b*Q.metric p k nullV := by
    rw [E,map_add,map_smul]
    rfl
  rw [q,(intrinsicMetric_basis_pair Q p (1,a)).1,(intrinsicMetric_basis_pair Q p (1,a)).2,
    current_at_slope U p a,current_at_slope U p b]
  simp only [Sym2.slopePair,loadedCompactGamma,cutTracePair_add_left,cutTracePair_add_right,
    cutTracePair_smul_left,cutTracePair_smul_right,cutTracePair_comm (current U p nullV) (current U p nullU)]
  ring

theorem actualBarotropicFrame_density_det (F : BarotropicFrame) (p : NullEmbedChart) :
    (F.density p).det= -1 := by
  have N : F.D p≠0 := (sub_pos.mpr (F.ordered p)).ne'
  unfold BarotropicFrame.density Sym2.det
  field_simp [N]
  unfold BarotropicFrame.D
  ring

theorem same_two_null_lines_positive_conformal (F : BarotropicFrame) (p : NullEmbedChart)
    (G : Sym2 ℝ) (hA : G.slopePair (F.low p) (F.low p)=0)
    (hB : G.slopePair (F.high p) (F.high p)=0)
    (hC : G.slopePair (F.low p) (F.high p)<0) :
    ∃ b>0, G=rescaleAuxiliary b (auxiliaryInverse (F.density p)) := by
  let a := F.low p
  let b := F.high p
  let d := F.D p
  let c := G.slopePair a b
  have hd : 0<d := sub_pos.mpr (F.ordered p)
  have E₁ : d^2*G.tt= -2*a*b*c := by
    change (b-a)^2*G.tt= -2*a*b*(G.slopePair a b)
    change G.slopePair a a=0 at hA
    change G.slopePair b b=0 at hB
    unfold Sym2.slopePair at *
    linear_combination b^2*hA+a^2*hB
  have E₂ : d^2*G.ts=(a+b)*c := by
    change (b-a)^2*G.ts=(a+b)*(G.slopePair a b)
    change G.slopePair a a=0 at hA
    change G.slopePair b b=0 at hB
    unfold Sym2.slopePair at *
    linear_combination -b*hA-a*hB
  have E₃ : d^2*G.ss= -2*c := by
    change (b-a)^2*G.ss= -2*(G.slopePair a b)
    change G.slopePair a a=0 at hA
    change G.slopePair b b=0 at hB
    unfold Sym2.slopePair at *
    linear_combination hA+hB
  refine ⟨-c/d,div_pos (neg_pos.mpr hC) hd,?_⟩
  have D := actualBarotropicFrame_density_det F p
  rcases G with ⟨u,v,w⟩
  simp only [rescaleAuxiliary,auxiliaryInverse,D,Sym2.mk.injEq]
  change u=(-c/d)*((-2*a*b/d)/(-1)) ∧
    v=(-c/d)*(-(-(a+b)/d)/(-1)) ∧ w=(-c/d)*((-2/d)/(-1))
  refine ⟨?_,?_,?_⟩ <;> field_simp [hd.ne']
  · linear_combination E₁
  · linear_combination E₂
  · linear_combination E₃

theorem original_barotropic_native_Cartan_exact_field_stress
    (Q : NullTargetMetric NullEmbedChart) (T κ : ℝ) (hT : 0<T) (hκ : 0<κ)
    (t : C1FaceCoefficients NullEmbedChart) (F : BarotropicFrame)
    (hD : ∀ p,(intrinsicNullQ Q p).det<0)
    (hM : ∀ p,macroDensitizedStress T (intrinsicNullQ Q p) (t.form p)=F.density p)
    (hbar : ∀ p,(t.form p).det*(intrinsicNullQ Q p).det=T^2)
    (hC : ∀ p,originalCovariantStressDivergence Q t.form p=0)
    (hA : ∀ p,Q.metric p (F.A p) (F.A p)<0) (hB : ∀ p,Q.metric p (F.B p) (F.B p)<0)
    (hCross : ∀ p,Q.metric p (F.A p) (F.B p)<0) :
    ∃ α β : NullEmbedChart→ℝ, ∃ hα : ContDiff ℝ 2 α, ∃ hβ : ContDiff ℝ 2 β,
      let U := generalCartanField α β hα hβ
      ∀ p,
      let q := intrinsicNullQ Q p
      let Γ := loadedCompactGamma κ q (current U p nullU) (current U p nullV)
      Γ.slopePair (F.low p) (F.low p)=0 ∧ Γ.slopePair (F.high p) (F.high p)=0 ∧
      Γ.slopePair (F.low p) (F.high p)=Q.metric p (F.A p) (F.B p) ∧ Γ.det<0 ∧
      ribbonSheetContravariantStress T q Γ=t.form p ∧
      auxKineticValues T κ Γ=auxScale (-T*κ) (F.density p) ∧
      current U p (F.A p)=(reversePhysicalLength Q F.A p/Real.sqrt (2*κ)) • openCartanAxisU ∧
      current U p (F.B p)=(reversePhysicalLength Q F.B p/Real.sqrt (6*κ)) • openCartanAxisV := by
  have C (p : NullEmbedChart) : reverseDensitizedDivergence Q F.density p=0 := by
    have U : F.density=(fun p=>macroDensitizedStress T (intrinsicNullQ Q p) (t.form p)) :=
      funext (fun p=>(hM p).symm)
    rw [U,original_stress_densitization_conservation T hT.ne' Q t p (hD p),hC p,smul_zero]
  obtain ⟨a,b,ha,hb,H⟩ := original_actual_barotropic_characteristic_primitives Q F hA hB C
  let sa := Real.sqrt (2*κ)
  let sb := Real.sqrt (6*κ)
  have na : 0<sa := Real.sqrt_pos.2 (by positivity)
  have nb : 0<sb := Real.sqrt_pos.2 (by positivity)
  have na₂ : sa^2=2*κ := Real.sq_sqrt (by positivity)
  have nb₂ : sb^2=6*κ := Real.sq_sqrt (by positivity)
  let α := fun p=>sa⁻¹*a p
  let β := fun p=>sb⁻¹*b p
  have hα : ContDiff ℝ 2 α := contDiff_const.mul ha
  have hβ : ContDiff ℝ 2 β := contDiff_const.mul hb
  let U := generalCartanField α β hα hβ
  refine ⟨α,β,hα,hβ,fun p=>?_⟩
  obtain ⟨U₁,U₂,V₁,V₂⟩ := H p
  let ra := reversePhysicalLength Q F.A p/sa
  let rb := reversePhysicalLength Q F.B p/sb
  have JA : current U p (F.A p)=ra • openCartanAxisU := by
    rw [generalCartanField_current,show dR α p (F.A p)=sa⁻¹*dR a p (F.A p) from
      dR_const_mul _ (ha.differentiable (by decide) p) _,show dR β p (F.A p)=sb⁻¹*dR b p (F.A p) from
      dR_const_mul _ (hb.differentiable (by decide) p) _,U₁,V₁]
    simp [ra,div_eq_mul_inv,mul_comm]
  have JB : current U p (F.B p)=rb • openCartanAxisV := by
    rw [generalCartanField_current,show dR α p (F.B p)=sa⁻¹*dR a p (F.B p) from
      dR_const_mul _ (ha.differentiable (by decide) p) _,show dR β p (F.B p)=sb⁻¹*dR b p (F.B p) from
      dR_const_mul _ (hb.differentiable (by decide) p) _,U₂,V₂]
    simp [rb,div_eq_mul_inv,mul_comm]
  let q := intrinsicNullQ Q p
  let Γ := loadedCompactGamma κ q (current U p nullU) (current U p nullV)
  have RA : κ*ra^2*2= -Q.metric p (F.A p) (F.A p) := by
    have D : (reversePhysicalLength Q F.A p)^2= -Q.metric p (F.A p) (F.A p) :=
      Real.sq_sqrt (neg_nonneg.mpr (hA p).le)
    rw [show ra^2=(reversePhysicalLength Q F.A p)^2/sa^2 from div_pow _ _ _,D,na₂]
    field_simp [hκ.ne']
  have RB : κ*rb^2*6= -Q.metric p (F.B p) (F.B p) := by
    have D : (reversePhysicalLength Q F.B p)^2= -Q.metric p (F.B p) (F.B p) :=
      Real.sq_sqrt (neg_nonneg.mpr (hB p).le)
    rw [show rb^2=(reversePhysicalLength Q F.B p)^2/sb^2 from div_pow _ _ _,D,nb₂]
    field_simp [hκ.ne']
  obtain ⟨u,v,w,_⟩ := openCartanAxes_norm_cross
  have B₁ : Γ.slopePair (F.low p) (F.low p)=0 := by
    rw [show Γ=loadedCompactGamma κ q (current U p nullU) (current U p nullV) from rfl]
    rw [loaded_native_slope_pair,show ((1,F.low p):NullEmbedChart)=F.A p from rfl,JA,
      cutTracePair_smul_left,cutTracePair_smul_right,u]
    linarith [RA]
  have B₂ : Γ.slopePair (F.high p) (F.high p)=0 := by
    rw [show Γ=loadedCompactGamma κ q (current U p nullU) (current U p nullV) from rfl]
    rw [loaded_native_slope_pair,show ((1,F.high p):NullEmbedChart)=F.B p from rfl,JB,
      cutTracePair_smul_left,cutTracePair_smul_right,v]
    linarith [RB]
  have B₃ : Γ.slopePair (F.low p) (F.high p)=Q.metric p (F.A p) (F.B p) := by
    rw [show Γ=loadedCompactGamma κ q (current U p nullU) (current U p nullV) from rfl]
    rw [loaded_native_slope_pair,show ((1,F.low p):NullEmbedChart)=F.A p from rfl,
      show ((1,F.high p):NullEmbedChart)=F.B p from rfl,JA,JB,cutTracePair_smul_left,cutTracePair_smul_right,w]
    ring
  have hNeg : Γ.slopePair (F.low p) (F.high p)<0 := by rw [B₃]; exact hCross p
  obtain ⟨k,hk,Eq⟩ := same_two_null_lines_positive_conformal F p Γ B₁ B₂ hNeg
  have E : macroAuxiliary T q (t.form p)=auxiliaryInverse (F.density p) := by
    unfold macroAuxiliary q
    rw [hM]
  have δ := (original_macro_auxiliary_densitized_inverse T q (t.form p) hT.ne'
    (hD p) (hbar p)).1
  have A : (macroAuxiliary T q (t.form p)).det<0 := by rw [δ]; norm_num
  rw [←E] at Eq
  refine ⟨B₁,B₂,B₃,?_,?_,?_,JA,JB⟩
  · change Γ.det<0
    rw [Eq]
    exact rescaleAuxiliary_lorentzian k hk _ A
  · change ribbonSheetContravariantStress T q Γ=t.form p
    rw [Eq,reverse_source_stress_conformal T q _ k hk (hD p) A]
    exact original_macroAuxiliary_gives_source_stress T q (t.form p) hT.ne' (hD p) (hbar p)

  · change auxKineticValues T κ Γ=_
    rw [Eq,auxKineticValues_positive_conformal T κ k hk _ A]
    have DD := (original_macro_auxiliary_densitized_inverse T q (t.form p) hT.ne'
      (hD p) (hbar p)).2
    rw [δ,neg_neg,Real.sqrt_one] at DD
    have Y : auxiliaryInverse (macroAuxiliary T q (t.form p))=F.density p := by
      rw [←hM]
      simpa [auxScale] using DD
    simp [auxKineticValues,δ,Y,auxScale]

theorem original_barotropic_Cartan_same_stress_without_null_chart
    (Q : NullTargetMetric NullEmbedChart) (T κ : ℝ) (hT : 0<T) (hκ : 0<κ)
    (t : C1FaceCoefficients NullEmbedChart) (F : BarotropicFrame)
    (hD : ∀ p,(intrinsicNullQ Q p).det<0)
    (hM : ∀ p,macroDensitizedStress T (intrinsicNullQ Q p) (t.form p)=F.density p)
    (hbar : ∀ p,(t.form p).det*(intrinsicNullQ Q p).det=T^2)
    (hC : ∀ p,originalCovariantStressDivergence Q t.form p=0)
    (hA : ∀ p,Q.metric p (F.A p) (F.A p)<0) (hB : ∀ p,Q.metric p (F.B p) (F.B p)<0)
    (hCross : ∀ p,Q.metric p (F.A p) (F.B p)<0) :
    ∃ U : SmoothSU3 NullEmbedChart, ∀ p,
      let q := intrinsicNullQ Q p
      let Γ := loadedCompactGamma κ q (current U p nullU) (current U p nullV)
      Γ.slopePair (F.low p) (F.low p)=0 ∧ Γ.slopePair (F.high p) (F.high p)=0 ∧
      Γ.slopePair (F.low p) (F.high p)=Q.metric p (F.A p) (F.B p) ∧ Γ.det<0 ∧
      ribbonSheetContravariantStress T q Γ=t.form p := by
  obtain ⟨α,β,hα,hβ,H⟩ :=
    original_barotropic_native_Cartan_exact_field_stress Q T κ hT hκ t F
      hD hM hbar hC hA hB hCross
  refine ⟨generalCartanField α β hα hβ,fun p=>?_⟩
  obtain ⟨a,b,c,d,e,_⟩ := H p
  exact ⟨a,b,c,d,e⟩

#print axioms generalCartanField_current
#print axioms loaded_native_slope_pair
#print axioms original_barotropic_native_Cartan_exact_field_stress
#print axioms original_barotropic_Cartan_same_stress_without_null_chart
end SAQG.Foundation.WessZumino
end
