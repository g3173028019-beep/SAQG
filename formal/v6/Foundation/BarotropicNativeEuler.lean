import Foundation.BarotropicNoncoordinateCartan

/-! The actual variable-coefficient compact Euler equation and ambient
wave density of the reconstructed barotropic native Cartan field. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino
noncomputable section

def nativeBarotropicKinetic (T κ : ℝ) (F : BarotropicFrame) :
    C1FaceCoefficients NullEmbedChart := by
  have D := reverse_frame_D_smooth F
  have N (p : NullEmbedChart) : F.D p≠0 := (sub_pos.mpr (F.ordered p)).ne'
  exact ⟨fun p=>auxScale (-T*κ) (F.density p),
    contDiff_const.mul (contDiff_const.div D N),
    contDiff_const.mul ((F.low_smooth.add F.high_smooth).neg.div D N),
    contDiff_const.mul (((contDiff_const.mul F.low_smooth).mul F.high_smooth).div D N)⟩

private theorem nativeLinearCurrent (U : SmoothSU3 NullEmbedChart) (p x y : NullEmbedChart)
    (r s : ℝ) : current U p (r • x+s • y)=r • current U p x+s • current U p y := by
  unfold current dM
  rw [map_add,map_smul,map_smul,mul_add,mul_smul_comm,mul_smul_comm]

private theorem nativeCartan_basis_current
    (Q : NullTargetMetric NullEmbedChart) (F : BarotropicFrame) (U : SmoothSU3 NullEmbedChart)
    (κ : ℝ) (p : NullEmbedChart)
    (hA : current U p (F.A p)=(reversePhysicalLength Q F.A p/Real.sqrt (2*κ)) • openCartanAxisU)
    (hB : current U p (F.B p)=(reversePhysicalLength Q F.B p/Real.sqrt (6*κ)) • openCartanAxisV) :
    current U p nullU=(lowCoframeP Q F p/Real.sqrt (2*κ)) • openCartanAxisU+
        (highCoframeP Q F p/Real.sqrt (6*κ)) • openCartanAxisV ∧
    current U p nullV=(lowCoframeQ Q F p/Real.sqrt (2*κ)) • openCartanAxisU+
        (highCoframeQ Q F p/Real.sqrt (6*κ)) • openCartanAxisV := by
  have N : F.D p≠0 := (sub_pos.mpr (F.ordered p)).ne'
  have E₁ : nullU=(F.high p/F.D p) • F.A p+(-F.low p/F.D p) • F.B p := by
    ext <;> simp only [nullU,BarotropicFrame.A,BarotropicFrame.B,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
      field_simp [N] <;> unfold BarotropicFrame.D <;> ring
  have E₂ : nullV=(-1/F.D p) • F.A p+(1/F.D p) • F.B p := by
    ext <;> simp only [nullV,BarotropicFrame.A,BarotropicFrame.B,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
      field_simp [N] <;> unfold BarotropicFrame.D <;> ring
  constructor
  · rw [E₁,nativeLinearCurrent,hA,hB]
    simp only [lowCoframeP,highCoframeP,lowCharacteristicWeight,highCharacteristicWeight,smul_smul]
    congr 1 <;> congr 1 <;> ring
  · rw [E₂,nativeLinearCurrent,hA,hB]
    simp only [lowCoframeQ,highCoframeQ,lowCharacteristicWeight,highCharacteristicWeight,smul_smul]
    congr 1 <;> congr 1 <;> ring

private theorem native_density_coframe (Q : NullTargetMetric NullEmbedChart)
    (F : BarotropicFrame) (p : NullEmbedChart) :
    let m := F.density p
    let a := lowCoframeP Q F p
    let b := lowCoframeQ Q F p
    let c := highCoframeP Q F p
    let d := highCoframeQ Q F p
    m.tt*a+m.ts*b=b ∧ m.ts*a+m.ss*b= -a ∧
      m.tt*c+m.ts*d= -d ∧ m.ts*c+m.ss*d=c := by
  have H : F.D p≠0 := (sub_pos.mpr (F.ordered p)).ne'
  dsimp only
  simp only [BarotropicFrame.density,lowCoframeP,lowCoframeQ,highCoframeP,highCoframeQ]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp [H] <;> unfold BarotropicFrame.D <;> ring

theorem original_barotropic_actual_compact_momenta
    (Q : NullTargetMetric NullEmbedChart) (F : BarotropicFrame) (U : SmoothSU3 NullEmbedChart)
    (T κ : ℝ)
    (hA : ∀ p,current U p (F.A p)=(reversePhysicalLength Q F.A p/Real.sqrt (2*κ)) • openCartanAxisU)
    (hB : ∀ p,current U p (F.B p)=(reversePhysicalLength Q F.B p/Real.sqrt (6*κ)) • openCartanAxisV) :
    let k := (T*κ)/Real.sqrt (2*κ)
    let l := (T*κ)/Real.sqrt (6*κ)
    let C := nativeBarotropicKinetic T κ F
    variableFaceMomentum U ungaugedChart C nullU nullV =
      (fun x=>(-k*lowCoframeQ Q F x) • openCartanAxisU+
        (l*highCoframeQ Q F x) • openCartanAxisV) ∧
    variableFaceMomentum U ungaugedChart C.swap nullV nullU =
      (fun x=>(k*lowCoframeP Q F x) • openCartanAxisU+
        (-l*highCoframeP Q F x) • openCartanAxisV) := by
  dsimp only
  constructor <;> funext p
  all_goals
    have ⟨h₁,h₂⟩ := nativeCartan_basis_current Q F U κ p (hA p) (hB p)
    have ⟨a,b,c,d⟩ := native_density_coframe Q F p
    simp only [variableFaceMomentum,ungauged_covariantCurrent,compactKineticMomentum,h₁,h₂,
      C1FaceCoefficients.swap,swapFaceCoefficients,nativeBarotropicKinetic,auxScale]
    simp only [smul_add,smul_smul]
  · have E : (-T*κ)*((F.density p).tt*lowCoframeP Q F p+
          (F.density p).ts*lowCoframeQ Q F p)/(Real.sqrt (2*κ))=
          (-(T*κ/Real.sqrt (2*κ)))*lowCoframeQ Q F p := by rw [a]; ring
    have G : (-T*κ)*((F.density p).tt*highCoframeP Q F p+
          (F.density p).ts*highCoframeQ Q F p)/(Real.sqrt (6*κ))=
          (T*κ/Real.sqrt (6*κ))*highCoframeQ Q F p := by rw [c]; ring
    linear_combination (norm := module) E • openCartanAxisU+G • openCartanAxisV
  · have E : (-T*κ)*((F.density p).ts*lowCoframeP Q F p+
          (F.density p).ss*lowCoframeQ Q F p)/(Real.sqrt (2*κ))=
          (T*κ/Real.sqrt (2*κ))*lowCoframeP Q F p := by rw [b]; ring
    have G : (-T*κ)*((F.density p).ts*highCoframeP Q F p+
          (F.density p).ss*highCoframeQ Q F p)/(Real.sqrt (6*κ))=
          (-(T*κ/Real.sqrt (6*κ)))*highCoframeP Q F p := by rw [d]; ring
    linear_combination (norm := module) E • openCartanAxisU+G • openCartanAxisV

private theorem nativeConstantCartanDerivative (r s : NullEmbedChart→ℝ)
    (p v : NullEmbedChart) (X Y : Mat3) (hr : DifferentiableAt ℝ r p)
    (hs : DifferentiableAt ℝ s p) :
    dM (fun p=>r p • X+s p • Y) p v=dR r p v • X+dR s p v • Y := by
  unfold dM dR
  have D : HasFDerivAt (fun x=>r x • X+s x • Y) _ p :=
    (hr.hasFDerivAt.smul_const X).add (hs.hasFDerivAt.smul_const Y)
  rw [D.fderiv]
  rfl

private theorem nativeCartan_commutative (α β : NullEmbedChart→ℝ) (hα : ContDiff ℝ 2 α)
    (hβ : ContDiff ℝ 2 β) (p x y : NullEmbedChart) :
    comm (current (generalCartanField α β hα hβ) p x)
      (current (generalCartanField α β hα hβ) p y)=0 := by
  have S (M N : Mat3) (r : ℝ) : comm (r • M) N=r • comm M N := by
    simp only [comm,smul_mul_assoc,Matrix.mul_smul,smul_sub]
  have D (M N K : Mat3) : comm (M+N) K=comm M K+comm N K := by
    unfold comm
    rw [add_mul,mul_add]
    abel
  rw [generalCartanField_current,generalCartanField_current]
  simp only [D,comm_add_right_noether,S,comm_const_smul_noether]
  have E := openCartanAxes_norm_cross.2.2.2
  have R : comm openCartanAxisV openCartanAxisU=0 := by
    unfold comm at E ⊢
    exact sub_eq_zero.mpr (sub_eq_zero.mp E).symm
  unfold comm at E R
  simp [E,R,comm]

theorem original_barotropic_actual_compact_Euler_native
    (Q : NullTargetMetric NullEmbedChart) (F : BarotropicFrame)
    (α β : NullEmbedChart→ℝ) (hα : ContDiff ℝ 2 α) (hβ : ContDiff ℝ 2 β)
    (T κ : ℝ)
    (hA : ∀ p,Q.metric p (F.A p) (F.A p)<0) (hB : ∀ p,Q.metric p (F.B p) (F.B p)<0)
    (h : ∀ p,reverseDensitizedDivergence Q F.density p=0)
    (jA : ∀ p,current (generalCartanField α β hα hβ) p (F.A p)=
      (reversePhysicalLength Q F.A p/Real.sqrt (2*κ)) • openCartanAxisU)
    (jB : ∀ p,current (generalCartanField α β hα hβ) p (F.B p)=
      (reversePhysicalLength Q F.B p/Real.sqrt (6*κ)) • openCartanAxisV)
    (w : ℝ) (p : NullEmbedChart) :
    variableCompactFieldCoefficient (generalCartanField α β hα hβ) ungaugedChart
      (nativeBarotropicKinetic T κ F) w p nullU nullV=0 := by
  let U := generalCartanField α β hα hβ
  let k := (T*κ)/Real.sqrt (2*κ)
  let l := (T*κ)/Real.sqrt (6*κ)
  have ⟨P,R,S,V,H,I⟩ := original_actual_barotropic_weighted_coframe_closed Q F hA hB h
  obtain ⟨X,Y⟩ := original_barotropic_actual_compact_momenta Q F U T κ jA jB
  change variableCompactFieldCoefficient U _ _ _ _ _ _=_
  unfold variableCompactFieldCoefficient variableFaceKineticCovDiv
  rw [ungauged_covD,ungauged_covD,X,Y]
  have DP := P.differentiable (by decide) p
  have DR := R.differentiable (by decide) p
  have DS := S.differentiable (by decide) p
  have DV := V.differentiable (by decide) p
  rw [nativeConstantCartanDerivative _ _ _ _ _ _ (DR.const_mul (-k)) (DV.const_mul l),
    nativeConstantCartanDerivative _ _ _ _ _ _ (DP.const_mul k) (DS.const_mul (-l)),
    dR_const_mul _ DR,dR_const_mul _ DV,dR_const_mul _ DP,dR_const_mul _ DS,H p,I p]
  have W : faceWZFieldCore U ungaugedChart p nullU nullV=0 := by
    simp only [faceWZFieldCore,ungauged_covariantCurrent,ungauged_curvature,sub_zero]
    rw [show vectorAd (inverseGauge U) p (0 : Mat3) = 0 by simp [vectorAd],sub_zero]
    exact nativeCartan_commutative α β hα hβ p nullU nullV
  rw [W,smul_zero,add_zero,neg_eq_zero]
  module

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def nativeAmbientDensitizedWave (M : NullTargetMetric E) (X : NullEmbedChart→E)
    (D : NullEmbedChart→Sym2 ℝ) (p : NullEmbedChart) : E :=
  (dR (fun x=>(D x).tt) p nullU+dR (fun x=>(D x).ts) p nullV) • nullEmbedJet X p nullU+
  (dR (fun x=>(D x).ts) p nullU+dR (fun x=>(D x).ss) p nullV) • nullEmbedJet X p nullV+
  (D p).tt • nullEmbedCov M X (fun x=>nullEmbedJet X x nullU) p nullU+
  (D p).ts • nullEmbedCov M X (fun x=>nullEmbedJet X x nullV) p nullU+
  (D p).ts • nullEmbedCov M X (fun x=>nullEmbedJet X x nullU) p nullV+
  (D p).ss • nullEmbedCov M X (fun x=>nullEmbedJet X x nullV) p nullV

theorem original_totally_geodesic_ambient_wave_native
    (M : NullTargetMetric E) (X : NullEmbedChart→E) (Q : NullTargetMetric NullEmbedChart)
    (D : NullEmbedChart→Sym2 ℝ) (G : actualTotallyGeodesicChart M X Q) (p : NullEmbedChart) :
    nativeAmbientDensitizedWave M X D p=nullEmbedJet X p (reverseDensitizedDivergence Q D p) := by
  unfold nativeAmbientDensitizedWave reverseDensitizedDivergence
  rw [G,G,G,G,Q.torsionFree p nullV nullU]
  unfold nullEmbedJet
  simp only [map_add,map_smul]
  module

/-- Original native-coordinate reverse realization. The actual induced
metric, stress, variable kinetic coefficients, compact Euler term (with
the WZ term included), and extrinsic wave equation use the same field.
The regular chart is oriented by the two strictly timelike legs. -/
theorem original_total_geodesic_barotropic_native_realization
    (M : NullTargetMetric E) (X : NullEmbedChart→E) (Q : NullTargetMetric NullEmbedChart)
    (hPull : ∀ p,nullEmbedMetricGram M X p=intrinsicNullQ Q p)
    (hGeo : actualTotallyGeodesicChart M X Q)
    (T κ : ℝ) (hT : 0<T) (hκ : 0<κ)
    (t : C1FaceCoefficients NullEmbedChart) (F : BarotropicFrame)
    (hD : ∀ p,(intrinsicNullQ Q p).det<0)
    (hM : ∀ p,macroDensitizedStress T (intrinsicNullQ Q p) (t.form p)=F.density p)
    (hbar : ∀ p,(t.form p).det*(intrinsicNullQ Q p).det=T^2)
    (hC : ∀ p,originalCovariantStressDivergence Q t.form p=0)
    (hA : ∀ p,Q.metric p (F.A p) (F.A p)<0) (hB : ∀ p,Q.metric p (F.B p) (F.B p)<0)
    (hCross : ∀ p,Q.metric p (F.A p) (F.B p)<0) :
    ∃ U : SmoothSU3 NullEmbedChart, ∃ C : C1FaceCoefficients NullEmbedChart, ∀ p,
      let q := nullEmbedMetricGram M X p
      let Γ := loadedCompactGamma κ q (current U p nullU) (current U p nullV)
      Γ.slopePair (F.low p) (F.low p)=0 ∧ Γ.slopePair (F.high p) (F.high p)=0 ∧
      Γ.slopePair (F.low p) (F.high p)=Q.metric p (F.A p) (F.B p) ∧ Γ.det<0 ∧
      ribbonSheetContravariantStress T q Γ=t.form p ∧ C.form p=auxKineticValues T κ Γ ∧
      variableCompactFieldCoefficient U ungaugedChart C ((T*κ)/3) p nullU nullV=0 ∧
      nativeAmbientDensitizedWave M X
        (fun x=>macroDensitizedStress T (nullEmbedMetricGram M X x) (t.form x)) p=0 := by
  have D (p : NullEmbedChart) : reverseDensitizedDivergence Q F.density p=0 := by
    have R : F.density=(fun x=>macroDensitizedStress T (intrinsicNullQ Q x) (t.form x)) :=
      funext (fun x=>(hM x).symm)
    rw [R,original_stress_densitization_conservation T hT.ne' Q t p (hD p),hC p,smul_zero]
  obtain ⟨α,β,hα,hβ,H⟩ := original_barotropic_native_Cartan_exact_field_stress Q T κ hT hκ
    t F hD hM hbar hC hA hB hCross
  have W : (fun x=>macroDensitizedStress T (nullEmbedMetricGram M X x) (t.form x))=F.density := by
    funext x
    rw [hPull,hM]
  refine ⟨generalCartanField α β hα hβ,nativeBarotropicKinetic T κ F,fun p=>?_⟩
  obtain ⟨a,b,c,d,e,g,_,_⟩ := H p
  dsimp only
  rw [hPull,W,original_totally_geodesic_ambient_wave_native M X Q F.density hGeo,D p]
  exact ⟨a,b,c,d,e,g.symm,
    original_barotropic_actual_compact_Euler_native Q F α β hα hβ T κ hA hB D
      (fun x=>(H x).2.2.2.2.2.2.1) (fun x=>(H x).2.2.2.2.2.2.2) _ _,by simp [nullEmbedJet]⟩

#print axioms original_barotropic_actual_compact_momenta
#print axioms original_barotropic_actual_compact_Euler_native
#print axioms original_totally_geodesic_ambient_wave_native
#print axioms original_total_geodesic_barotropic_native_realization
end
end SAQG.Foundation.WessZumino
