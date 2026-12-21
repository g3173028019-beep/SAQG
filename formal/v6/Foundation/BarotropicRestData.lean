import Foundation.BarotropicNativeEuler

/-! Intrinsic rest data for the original regular barotropic branch.
Pointwise physical orthonormality, and a future-increasing physical
time coordinate, are actual geometric inputs. The auxiliary
characteristic cone and determinant are derived, not supplied. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2600000
namespace SAQG.Foundation.WessZumino
noncomputable section

def physicalRestTensor (T ρ : ℝ) (u s : NullEmbedChart) : Sym2 ℝ :=
  ⟨ρ*u.1*u.1-(T^2/ρ)*s.1*s.1,ρ*u.1*u.2-(T^2/ρ)*s.1*s.2,
    ρ*u.2*u.2-(T^2/ρ)*s.2*s.2⟩

structure NativePhysicalRest (T : ℝ) (Q : NullTargetMetric NullEmbedChart)
    (t : C1FaceCoefficients NullEmbedChart) (p : NullEmbedChart) where
  ρ : ℝ
  u : NullEmbedChart
  s : NullEmbedChart
  heavy : T<ρ
  uUnit : Q.metric p u u= -1
  sUnit : Q.metric p s s=1
  orthogonal : Q.metric p u s=0
  futureTime : |s.1|<u.1
  stress : t.form p=physicalRestTensor T ρ u s

def restFrameArea (u s : NullEmbedChart) : ℝ := u.1*s.2-u.2*s.1

theorem intrinsicMetric_native_pair (Q : NullTargetMetric NullEmbedChart)
    (p x y : NullEmbedChart) :
    Q.metric p x y=
      (intrinsicNullQ Q p).tt*x.1*y.1+(intrinsicNullQ Q p).ts*(x.1*y.2+x.2*y.1)+
        (intrinsicNullQ Q p).ss*x.2*y.2 := by
  have E : y=y.1 • nullU+y.2 • nullV := by ext <;> simp [nullU,nullV]
  calc
    _ = Q.metric p x (y.1 • nullU+y.2 • nullV) :=
      congrArg (Q.metric p x) E
    _ = _ := by
      rw [map_add,map_smul,map_smul]
      simp only [smul_eq_mul,(intrinsicMetric_basis_pair Q p x).1,(intrinsicMetric_basis_pair Q p x).2]
      ring

theorem original_rest_chart_geometry (T : ℝ) (hT : 0<T)
    (Q : NullTargetMetric NullEmbedChart) (t : C1FaceCoefficients NullEmbedChart)
    (p : NullEmbedChart) (R : NativePhysicalRest T Q t p) :
    restFrameArea R.u R.s≠0 ∧
    (intrinsicNullQ Q p).det<0 ∧
    (t.form p).det*(intrinsicNullQ Q p).det=T^2 ∧
    (macroDensitizedStress T (intrinsicNullQ Q p) (t.form p)).tt<0 := by
  let q := intrinsicNullQ Q p
  let j := restFrameArea R.u R.s
  have A : q.det*j^2= -1 := by
    have E : q.det*j^2=Q.metric p R.u R.u*Q.metric p R.s R.s-
        (Q.metric p R.u R.s)^2 := by
      rw [intrinsicMetric_native_pair Q p R.u R.u,intrinsicMetric_native_pair Q p R.s R.s,
        intrinsicMetric_native_pair Q p R.u R.s]
      unfold q j restFrameArea Sym2.det
      ring
    rw [E,R.uUnit,R.sUnit,R.orthogonal]
    norm_num
  have N : j≠0 := by intro h; rw [h] at A; norm_num at A
  have P : 0<j^2 := sq_pos_of_ne_zero N
  have D : q.det<0 := by
    by_contra! D
    nlinarith [mul_nonneg D P.le]
  have ρP := hT.trans R.heavy
  have V : (t.form p).det= -T^2*j^2 := by
    rw [R.stress]
    unfold physicalRestTensor Sym2.det j restFrameArea
    field_simp [ρP.ne']
    ring
  have Q₁ : (t.form p).tt>0 := by
    have t₁ : 0<R.u.1 := (abs_nonneg _).trans_lt R.futureTime
    have t₂ : R.s.1^2<R.u.1^2 := by
      nlinarith [mul_pos (sub_pos.mpr R.futureTime)
        (add_pos_of_nonneg_of_pos (abs_nonneg R.s.1) t₁),sq_abs R.s.1]
    have e : T^2/R.ρ<R.ρ := by
      apply (div_lt_iff₀ ρP).2
      nlinarith [mul_pos (sub_pos.mpr R.heavy) (add_pos hT ρP)]
    have h₁ := mul_lt_mul_of_pos_left t₂ ρP
    have h₂ := mul_le_mul_of_nonneg_right e.le (sq_nonneg R.s.1)
    rw [R.stress]
    simp only [physicalRestTensor]
    linarith only [h₁,h₂]
  refine ⟨N,D,?_,?_⟩
  · rw [V]
    change -(T^2)*j^2*q.det=T^2
    linear_combination -(T^2)*A
  · change (-Real.sqrt (-q.det)/T)*(t.form p).tt<0
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos
      (neg_neg_of_pos (Real.sqrt_pos.2 (neg_pos.mpr D))) hT) Q₁

private theorem actual_rest_time_coefficient (u s : NullEmbedChart) (x y : ℝ)
    (h : |s.1|<u.1) (hy : abs y < abs x) (e : x*u.1+y*s.1=1) : 0<x := by
  have w : 0<u.1 := (abs_nonneg _).trans_lt h
  have H : abs (y*s.1) < abs x * u.1 := by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hy.le (abs_nonneg _))
      (mul_lt_mul_of_pos_left h ((abs_nonneg _).trans_lt hy))
  by_contra! N
  rw [abs_of_nonpos N] at H
  have h' := lt_of_le_of_lt (le_abs_self (y*s.1)) H
  linarith

private theorem actual_slope_is_density_null (F : BarotropicFrame) (p : NullEmbedChart) :
    (auxiliaryInverse (F.density p)).slopePair (F.low p) (F.low p)=0 ∧
    (auxiliaryInverse (F.density p)).slopePair (F.high p) (F.high p)=0 := by
  have H : F.D p≠0 := (sub_pos.mpr (F.ordered p)).ne'
  unfold Sym2.slopePair auxiliaryInverse
  rw [actualBarotropicFrame_density_det]
  simp only [BarotropicFrame.density]
  constructor <;> field_simp [H] <;> ring

theorem original_native_characteristics_rest_timelike
    (T : ℝ) (hT : 0<T) (Q : NullTargetMetric NullEmbedChart)
    (t : C1FaceCoefficients NullEmbedChart) (p : NullEmbedChart) (R : NativePhysicalRest T Q t p)
    (F : BarotropicFrame) (hF : macroDensitizedStress T (intrinsicNullQ Q p) (t.form p)=F.density p) :
    Q.metric p (F.A p) (F.A p)<0 ∧ Q.metric p (F.B p) (F.B p)<0 ∧
      Q.metric p (F.A p) (F.B p)<0 := by
  let U := R.u
  let S := R.s
  let J := restFrameArea U S
  let q := intrinsicNullQ Q p
  let m := F.density p
  let k := -Real.sqrt (-q.det)/T
  obtain ⟨nJ,dq,bq,_⟩ := original_rest_chart_geometry T hT Q t p R
  have nk : k≠0 := div_ne_zero (neg_ne_zero.mpr (Real.sqrt_pos.2 (neg_pos.mpr dq)).ne') hT.ne'
  have ρP := hT.trans R.heavy
  have dm : m.det= -1 := actualBarotropicFrame_density_det F p
  have EM : m = auxScale k (physicalRestTensor T R.ρ U S) := by
    change F.density p = _
    rw [←hF,R.stress]
    rfl
  have readback (z : ℝ)
      (N : (auxiliaryInverse m).slopePair z z=0) :
      ∃ x y : ℝ, ((1,z):NullEmbedChart)=x • U+y • S ∧ 0<x ∧ |y|<x := by
    let x := (S.2-S.1*z)/J
    let y := (U.1*z-U.2)/J
    have X : J*x=S.2-S.1*z := by
      dsimp only [x]
      exact mul_div_cancel₀ _ nJ
    have Y : J*y=U.1*z-U.2 := by
      dsimp only [y]
      exact mul_div_cancel₀ _ nJ
    have nJ' : J≠0 := nJ
    have E : ((1,z):NullEmbedChart)=x • U+y • S := by
      ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
        dsimp only [x,y] <;> field_simp [nJ'] <;> unfold J restFrameArea <;> ring
    have P : (auxiliaryInverse m).slopePair z z=
        -k*(R.ρ*(J*y)^2-(T^2/R.ρ)*(J*x)^2) := by
      unfold Sym2.slopePair auxiliaryInverse
      rw [dm,EM,X,Y]
      simp only [auxScale,physicalRestTensor]
      ring
    rw [P] at N
    have Z : R.ρ*(J*y)^2-(T^2/R.ρ)*(J*x)^2=0 :=
      (mul_eq_zero.mp N).resolve_left (neg_ne_zero.mpr nk)
    have J₂ : J^2≠0 := pow_ne_zero _ nJ
    have W : R.ρ*y^2-(T^2/R.ρ)*x^2=0 := by
      apply (mul_eq_zero.mp (show J^2*(R.ρ*y^2-(T^2/R.ρ)*x^2)=0 by linear_combination Z)).resolve_left J₂
    have q₁ : 0<T/R.ρ := div_pos hT ρP
    have q₂ : T/R.ρ<1 := (div_lt_one ρP).2 R.heavy
    have Pz : y^2=(T/R.ρ)^2*x^2 := by
      field_simp [ρP.ne'] at W ⊢
      linear_combination W
    have Yx : |y|=(T/R.ρ)*|x| := by
      have Hw : 0≤(T/R.ρ)*|x| := mul_nonneg q₁.le (abs_nonneg _)
      apply (sq_eq_sq₀ (abs_nonneg y) Hw).mp
      rwa [sq_abs,mul_pow,sq_abs]
    have NX : x≠0 := by
      intro E₀
      have h0 : y=0 := by simpa [E₀] using Yx
      simp [E₀,h0] at E
    have hxy : abs y < abs x := by rw [Yx]; exact mul_lt_of_lt_one_left (abs_pos.mpr NX) q₂
    have Hx := actual_rest_time_coefficient U S x y R.futureTime hxy (by
      have h := congrArg Prod.fst E
      simpa only [Prod.fst_add,Prod.smul_fst,smul_eq_mul] using h.symm)
    exact ⟨x,y,E,Hx,by simpa [abs_of_pos Hx] using hxy⟩
  obtain ⟨a,b⟩ := actual_slope_is_density_null F p
  obtain ⟨x,y,X,hx,hy⟩ := readback (F.low p) a
  obtain ⟨z,w,E,hz,hw⟩ := readback (F.high p) b
  have Pair (a b c d : ℝ) :
      Q.metric p (a • U+b • S) (c • U+d • S)= -a*c+b*d := by
    have comm : Q.metric p S U=0 := (Q.symmetric p S U).trans R.orthogonal
    have sc (r : ℝ) (L : NullEmbedChart→L[ℝ]ℝ) (k : NullEmbedChart) : (r • L) k=r*L k := rfl
    simp only [map_add,map_smul,nullCLM_add_apply,sc,smul_eq_mul,
      show Q.metric p U U= -1 from R.uUnit,show Q.metric p S S=1 from R.sUnit,
      show Q.metric p U S=0 from R.orthogonal,comm]
    ring
  change Q.metric p (1,F.low p) (1,F.low p)<0 ∧
    Q.metric p (1,F.high p) (1,F.high p)<0 ∧ Q.metric p (1,F.low p) (1,F.high p)<0
  rw [X,E,Pair,Pair,Pair]
  have hh : abs y * abs w<x*z := by
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hy.le (abs_nonneg w))
      (mul_lt_mul_of_pos_left hw hx)
  have hx' : abs y * abs y<x*x :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hy.le (abs_nonneg y)) (mul_lt_mul_of_pos_left hy hx)
  have hz' : abs w * abs w<z*z :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hw.le (abs_nonneg w)) (mul_lt_mul_of_pos_left hw hz)
  refine ⟨?_,?_,?_⟩
  · rw [abs_mul_abs_self] at hx'
    linarith only [hx']
  · rw [abs_mul_abs_self] at hz'
    linarith only [hz']
  · have H := (le_abs_self (y*w)).trans_lt (show abs (y*w)<x*z by rw [abs_mul]; exact hh)
    linarith

def nativeMacroC1 (T : ℝ) (Q : NullTargetMetric NullEmbedChart)
    (t : C1FaceCoefficients NullEmbedChart)
    (h : ∀ p,(intrinsicNullQ Q p).det<0) : C1FaceCoefficients NullEmbedChart := by
  have e (u v : NullEmbedChart) : ContDiff ℝ 1 (fun p=>Q.metric p u v) :=
    (Q.smooth.clm_apply contDiff_const).clm_apply contDiff_const
  have e₁ : ContDiff ℝ 1 (fun p=>(intrinsicNullQ Q p).tt) := by
    convert e nullU nullU using 1
    funext p
    rw [intrinsicNullQ_entries]
  have e₂ : ContDiff ℝ 1 (fun p=>(intrinsicNullQ Q p).ts) := by
    convert e nullU nullV using 1
    funext p
    rw [intrinsicNullQ_entries]
  have e₃ : ContDiff ℝ 1 (fun p=>(intrinsicNullQ Q p).ss) := by
    convert e nullV nullV using 1
    funext p
    rw [intrinsicNullQ_entries]
  have V : ContDiff ℝ 1 (fun p=>(intrinsicNullQ Q p).det) := (e₁.mul e₃).sub (e₂.mul e₂)
  have K : ContDiff ℝ 1 (fun p=> -Real.sqrt (-(intrinsicNullQ Q p).det)/T) :=
    by simpa only [div_eq_mul_inv] using
      ((V.neg.sqrt (fun p=>neg_ne_zero.mpr (h p).ne)).neg).mul (contDiff_const (c:=T⁻¹))
  exact ⟨fun p=>macroDensitizedStress T (intrinsicNullQ Q p) (t.form p),
    K.mul t.tt_smooth,K.mul t.ts_smooth,K.mul t.ss_smooth⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The exact regular, conserved proper-rest branch of the manuscript's
reverse construction, in a native future-oriented physical chart.
No auxiliary chart, prescribed characteristic, or coefficient enters. -/
theorem original_barotropic_rest_realization
    (M : NullTargetMetric E) (X : NullEmbedChart→E) (Q : NullTargetMetric NullEmbedChart)
    (hPull : ∀ p,nullEmbedMetricGram M X p=intrinsicNullQ Q p)
    (hGeo : actualTotallyGeodesicChart M X Q)
    (T κ : ℝ) (hT : 0<T) (hκ : 0<κ) (t : C1FaceCoefficients NullEmbedChart)
    (R : ∀ p,NativePhysicalRest T Q t p)
    (hC : ∀ p,originalCovariantStressDivergence Q t.form p=0) :
    ∃ F : BarotropicFrame, ∃ U : SmoothSU3 NullEmbedChart, ∃ C : C1FaceCoefficients NullEmbedChart,
      ∀ p,
      let q := nullEmbedMetricGram M X p
      let Γ := loadedCompactGamma κ q (current U p nullU) (current U p nullV)
      macroDensitizedStress T q (t.form p)=F.density p ∧
      Γ.slopePair (F.low p) (F.low p)=0 ∧ Γ.slopePair (F.high p) (F.high p)=0 ∧
      Γ.slopePair (F.low p) (F.high p)=Q.metric p (F.A p) (F.B p) ∧ Γ.det<0 ∧
      ribbonSheetContravariantStress T q Γ=t.form p ∧ C.form p=auxKineticValues T κ Γ ∧
      variableCompactFieldCoefficient U ungaugedChart C ((T*κ)/3) p nullU nullV=0 ∧
      nativeAmbientDensitizedWave M X
        (fun x=>macroDensitizedStress T (nullEmbedMetricGram M X x) (t.form x)) p=0 := by
  have A (p : NullEmbedChart) := original_rest_chart_geometry T hT Q t p (R p)
  have D (p : NullEmbedChart) := (A p).2.1
  let m := nativeMacroC1 T Q t D
  have d (p : NullEmbedChart) : (m.form p).det= -1 :=
    original_macro_densitized_det T _ _ hT.ne' (D p) (A p).2.2.1
  obtain ⟨F,H⟩ := actual_barotropic_frame_from_density m (fun p=>(A p).2.2.2) d
  have hF (p : NullEmbedChart) : macroDensitizedStress T (intrinsicNullQ Q p) (t.form p)=F.density p :=
    (H p).symm
  have G (p : NullEmbedChart) := original_native_characteristics_rest_timelike T hT Q t p (R p) F (hF p)
  obtain ⟨U,C,Z⟩ := original_total_geodesic_barotropic_native_realization M X Q hPull hGeo
    T κ hT hκ t F D hF (fun p=>(A p).2.2.1) hC
    (fun p=>(G p).1) (fun p=>(G p).2.1) (fun p=>(G p).2.2)
  refine ⟨F,U,C,fun p=>?_⟩
  exact ⟨by rw [hPull,hF],Z p⟩

#print axioms original_rest_chart_geometry
#print axioms original_native_characteristics_rest_timelike
#print axioms original_barotropic_rest_realization
end
end SAQG.Foundation.WessZumino
