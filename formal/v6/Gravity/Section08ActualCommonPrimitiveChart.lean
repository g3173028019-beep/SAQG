import Gravity.Section08CompactPrimitiveTube
import Gravity.Section08CommonBVPSmooth

/-! The original fixed-chart BVP is constructed jointly on bounded physical
anchoring, offset and direction controls. The signed scale equals the
manuscript scale on the working window; the extension never changes a
physical time, metric, data, or endpoint there. -/
namespace SAQG.Sections.Gravity.GeodesicRescaled
open Set Filter GeodesicBVP GeodesicParamJet
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

abbrev CommonPhysicalControl (E : Type) := E×(E×E)
abbrev CommonBVPParameter (E : Type) := ℝ×(CommonPhysicalControl E×ℝ)

structure ActualCommonPrimitiveChart (Γ : ℝ×E→Connection E) (g : ℝ×E→EdgeMetric E)
    (T C O D : ℝ) where
  U : UniformChart (CommonBVPParameter E) E
  δ : ℝ
  positive : 0<δ
  M : ℝ
  κ : ℝ
  metric_nonneg : 0≤M
  bound_tube : ∀ p, ∃ H : WideMetricTubeBounds U p, H.M=M ∧ H.κ=κ
  smooth_scale : ContDiff ℝ 5 U.scale
  smooth_origin : ContDiff ℝ 5 U.origin
  smooth_direction : ContDiff ℝ 5 U.direction
  smooth_connection : ContDiff ℝ 5 U.Γ
  smooth_metric : ContDiff ℝ 5 U.g
  register : ∀ s c b d t, |s|≤δ → ‖c‖≤C → ‖b‖≤O → ‖d‖≤D → |t|≤T →
    let p : CommonBVPParameter E := (s,((c,b,d),t))
    U.scale p=s ∧ U.origin p=c+s • b ∧ U.direction p=d ∧
      (∀ x,U.Γ (p,x)=Γ (t,x)) ∧ (∀ x,U.g (p,x)=g (t,x))

theorem ActualCommonPrimitiveChart.joint_normalized_C5
    {Γ : ℝ×E→Connection E} {g : ℝ×E→EdgeMetric E} {T C O D : ℝ}
    (W : ActualCommonPrimitiveChart Γ g T C O D) :
    ContDiff ℝ 5 W.U.normalizedEnergy :=
  W.U.normalizedEnergy_Cn 5 (by decide) W.smooth_scale W.smooth_origin W.smooth_direction
    W.smooth_connection W.smooth_metric

theorem original_common_primitive_BVP_chart
    (Γ : ℝ×E→Connection E) (g : ℝ×E→EdgeMetric E)
    (hΓ : ContDiff ℝ 5 Γ) (hg : ContDiff ℝ 5 g) (sym : ∀ q, SymEdge (g q))
    (T C O D : ℝ) (hT : 0≤T) (hC : 0≤C) (hO : 0≤O) (hD : 0≤D) :
    Nonempty (ActualCommonPrimitiveChart Γ g T C O D) := by
  let A := D+1
  let X := (C+1)+(O+1)+(A+1)
  have hA : 0≤A := by dsimp [A]; positivity
  have cΓ : ContDiff ℝ 1 Γ := hΓ.of_le (by decide)
  have cg : ContDiff ℝ 1 g := hg.of_le (by decide)
  obtain ⟨K,L,hK,hL,Kb,Lb⟩ := actual_compact_chart_spatial_bounds Γ cΓ (T+1) X
  obtain ⟨M,Lg,hM,hLg,Mb,Lgb⟩ := actual_compact_chart_spatial_bounds g cg (T+1) X
  let κ := max (K*(A+1)^2) (max (Lg*(A+1)) Lg)
  have hκK : K*(A+1)^2≤κ := le_max_left _ _
  have hκLg : Lg*(A+1)≤κ := (le_max_left _ _).trans (le_max_right _ _)
  have hκD : Lg≤κ := (le_max_right _ _).trans (le_max_right _ _)
  have hκ : 0≤κ := hLg.trans hκD
  obtain ⟨ε,hε,hε₁,hBall,hContract⟩ := actual_small_scale_strict_tube A (K+κ) L
  have hbK : ε*K≤ε*(K+κ) := by gcongr; exact le_add_of_nonneg_right hκ
  have hκ₁ : ε*κ≤1 := by
    have h₁ : ε*κ≤ε*(K+κ) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hK) hε.le
    have H : ε*(K+κ)≤2*(ε*(K+κ))*(A+1)^2 := by
      have h2 : 1≤(A+1)^2 := by nlinarith [sq_nonneg A]
      have hp : 0≤ε*(K+κ) := mul_nonneg hε.le (add_nonneg hK hκ)
      nlinarith [mul_nonneg hp (sub_nonneg.mpr h2)]
    exact (h₁.trans H).trans hBall.le
  obtain ⟨φs,S5,Sb,Si⟩ := actual_smooth_ball_clip (X:=ℝ) (ε/2) ε (by linarith) hε.le
  obtain ⟨φt,T5,Tb,Ti⟩ := actual_smooth_ball_clip (X:=ℝ) T (T+1) (by linarith) (by linarith)
  obtain ⟨φc,C5,Cb,Ci⟩ := actual_smooth_ball_clip (X:=E) C (C+1) (by linarith) (by linarith)
  obtain ⟨φo,O5,Ob,Oi⟩ := actual_smooth_ball_clip (X:=E) O (O+1) (by linarith) (by linarith)
  obtain ⟨φd,D5,Db,Di⟩ := actual_smooth_ball_clip (X:=E) D A (by dsimp [A]; linarith) hA
  let s (p : CommonBVPParameter E) := φs p.1
  let t (p : CommonBVPParameter E) := φt p.2.2
  let c (p : CommonBVPParameter E) := φc p.2.1.1
  let o (p : CommonBVPParameter E) := φo p.2.1.2.1
  let d (p : CommonBVPParameter E) := φd p.2.1.2.2
  let org (p : CommonBVPParameter E) := c p+s p • o p
  have sB (p : CommonBVPParameter E) : |s p|≤ε := by simpa [s,Real.norm_eq_abs] using Sb p.1
  have tB (p : CommonBVPParameter E) : |t p|≤T+1 := by simpa [t,Real.norm_eq_abs] using Tb p.2.2
  have Xb (p : CommonBVPParameter E) (x : E) (h : ‖x-org p‖≤|s p| *(A+1)) : ‖x‖≤X := by
    have hs : |s p|≤1 := (sB p).trans hε₁
    have hOrg : ‖org p‖≤(C+1)+(O+1) := by
      calc
        _ ≤ ‖c p‖+‖s p • o p‖ := norm_add_le _ _
        _ ≤ _ := by
          rw [norm_smul,Real.norm_eq_abs]
          exact add_le_add (Cb _) ((mul_le_of_le_one_left (norm_nonneg _) hs).trans (Ob _))
    calc
      ‖x‖ = ‖(x-org p)+org p‖ := by rw [sub_add_cancel]
      _ ≤ ‖x-org p‖+‖org p‖ := norm_add_le _ _
      _ ≤ (A+1)+((C+1)+(O+1)) :=
        add_le_add (h.trans (mul_le_of_le_one_left (by positivity) hs)) hOrg
      _ = X := by dsimp [X]; ring
  let U : UniformChart (CommonBVPParameter E) E :=
    { scale:=s,origin:=org,direction:=d,Γ:=fun q=>Γ (t q.1,q.2),g:=fun q=>g (t q.1,q.2)
      Γ_cont:=fun p=>show Continuous (fun x : E=>Γ (t p,x)) from
        hΓ.continuous.comp ((continuous_const : Continuous (fun _ : E=>t p)).prodMk continuous_id)
      A:=A,R:=1,b:=ε,K:=K,L:=L
      A_nonneg:=hA,R_nonneg:=zero_le_one,b_nonneg:=hε.le,K_nonneg:=hK,L_nonneg:=hL
      direction_bound:=fun p=>Db p.2.1.2.2,scale_bound:=sB
      coefficient_bound:=fun p x hx=>Kb _ _ (tB p) (Xb p x hx)
      coefficient_lip:=fun p x y hx hy=>Lb _ _ _ (tB p) (Xb p x hx) (Xb p y hy)
      strictly_into_ball:=lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbK (by norm_num)) (sq_nonneg _)) hBall
      contract:=lt_of_le_of_lt (by gcongr) hContract }
  refine ⟨⟨U,ε/2,by linarith,M,κ,hM,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro p
    refine ⟨⟨M,Lg,κ,?_,?_,?_,hLg,hκ,?_,hκK,hκLg,hκD,?_⟩,rfl,rfl⟩
    · exact show Continuous (fun x : E=>g (t p,x)) from
        hg.continuous.comp ((continuous_const : Continuous (fun _ : E=>t p)).prodMk continuous_id)
    · exact fun x=>sym (t p,x)
    · exact Mb _ _ (tB p) (Xb p _ (by simp [U]; positivity))
    · exact (mul_le_mul_of_nonneg_right (sB p) hκ).trans hκ₁
    · exact fun x y hx hy=>Lgb _ _ _ (tB p) (Xb p x hx) (Xb p y hy)
  · exact (S5.of_le (by simp)).comp contDiff_fst
  · exact ((C5.of_le (by simp)).comp
      (contDiff_fst.comp (contDiff_fst.comp contDiff_snd))).add
      (((S5.of_le (by simp)).comp contDiff_fst).smul
        ((O5.of_le (by simp)).comp (contDiff_fst.comp (contDiff_snd.comp
          (contDiff_fst.comp contDiff_snd)))))
  · exact (D5.of_le (by simp)).comp
      (contDiff_snd.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_snd)))
  · exact hΓ.comp (((T5.of_le (by simp)).comp
      (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))).prodMk contDiff_snd)
  · exact hg.comp (((T5.of_le (by simp)).comp
      (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))).prodMk contDiff_snd)
  · intro a c₀ o₀ d₀ t₀ ha hc ho hd ht
    have eS := Si a (by simpa [Real.norm_eq_abs] using ha)
    have eT := Ti t₀ (by simpa [Real.norm_eq_abs] using ht)
    have eC := Ci c₀ hc
    have eO := Oi o₀ ho
    have eD := Di d₀ hd
    exact ⟨eS,by simp [U,org,c,s,o,eS,eC,eO],eD,
      fun x=>by simp [U,t,eT],fun x=>by simp [U,t,eT]⟩

#print axioms ActualCommonPrimitiveChart.joint_normalized_C5
#print axioms original_common_primitive_BVP_chart
end
end SAQG.Sections.Gravity.GeodesicRescaled
