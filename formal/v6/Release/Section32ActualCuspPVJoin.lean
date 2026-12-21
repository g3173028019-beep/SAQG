import Release.Section32MovingPVAnnulus
import Release.Section32OpeningCuspProduct

/-! A full two-sided C¹ principal value at the true threshold cusp.
The local translated core, the shrinking finite annulus, and the fixed
weighted far tail are the exact three parts of the same symmetric PV. -/
namespace SAQG.Release.Section32
open Set Filter MeasureTheory SAQG.Release.PrincipalValue
open scoped Topology ContDiff NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

theorem actual_weighted_cusp_principalValue_C1
    (f A : ℝ→ℝ) (c r r₀ : ℝ) (R : 0<r) (R₀ : 0<r₀) (F : Measurable f)
    (W : Integrable (fun y=>f y/(1+|y|))) (Z : ∀ y≤c,f y=0)
    (AC : ContDiffOn ℝ 2 A (Ioo (-(4*r)) (4*r)))
    (E : ∀ y∈Ioo (c-4*r) (c+4*r),f y=openingCusp (y-c)*A (y-c))
    (L₀ : ℝ≥0) (orig : LipschitzOnWith L₀ f (Icc (c-2*r₀) (c+2*r₀))) :
    ContDiffAt ℝ 1 (fun h=>principalValue f (c+h) r₀) 0 := by
  let K := Icc (c-2*r) (c+2*r)
  let J := Ioo (c-r) (c+r)
  let H := Ioo (c-r/2) (c+r/2)
  let V := Ioo (c-4*r) (c+4*r)
  let A₀ := fun h=>openingCusp h*A h
  have Ry : 0<2*r := by linarith
  have shiftK (x : ℝ) (X : x∈K) : x-c∈Icc (-(2*r)) (2*r) := by
    change c-2*r≤x ∧ x≤c+2*r at X
    exact ⟨by linarith [X.1],by linarith [X.2]⟩
  have toK : Ioo (c-2*r) (c+2*r)⊆K := Ioo_subset_Icc_self
  have toV : K⊆V := by
    intro x X
    change c-2*r≤x ∧ x≤c+2*r at X
    exact ⟨by linarith [X.1],by linarith [X.2]⟩
  have AT : ContDiffOn ℝ 2 A (Ioo (-(2*(2*r))) (2*(2*r))) := by
    rw [show 2*(2*r)=4*r by ring]
    exact AC
  obtain ⟨dA,cA,k,K₀,HH⟩ := actual_opening_cusp_product_modulus A (2*r) Ry AT
  have D (x : ℝ) (X : x∈K) : HasDerivAt f (deriv A₀ (x-c)) x := by
    have d := (dA (x-c) (shiftK x X)).scomp x ((hasDerivAt_id x).sub_const c)
    have C : HasDerivAt (A₀ ∘ fun h=>h-c) (deriv A₀ (x-c)) x := by
      simpa only [id_eq,smul_eq_mul,one_mul] using d
    have eq : f=ᶠ[𝓝 x] (A₀ ∘ fun h=>h-c) := by
      filter_upwards [isOpen_Ioo.mem_nhds (toV X)] with y Y
      exact E y Y
    exact C.congr_of_eventuallyEq eq
  have DF (x : ℝ) (X : x∈K) : deriv f x=deriv A₀ (x-c) := (D x X).deriv
  have Ccf : ContinuousOn (deriv f) K :=
    ((cA.comp (continuous_id.sub continuous_const).continuousOn shiftK)).congr
      (fun x X=>DF x X)
  obtain ⟨m,mK,M⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by linarith : c-2*r≤c+2*r)) Ccf.norm
  let C : ℝ≥0 := ⟨‖deriv f m‖,norm_nonneg _⟩
  have Lp : LipschitzOnWith C f K :=
    (convex_Icc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun x X=>(DF x X ▸ D x X).hasDerivWithinAt)
      (fun x X=>by exact_mod_cast (show ‖deriv f x‖≤‖deriv f m‖ from M X))
  have pvlip (s : ℝ) (S : s∈J) (y : ℝ) (Y : |y-s|<r) :
      |f y-f s|≤(C:ℝ)*|y-s| := by
    have S₁ : c-r<s ∧ s<c+r := S
    have Y₁ := abs_lt.1 Y
    have yK : y∈K := ⟨by linarith [S₁.1,Y₁.1],by linarith [S₁.2,Y₁.2]⟩
    have sK : s∈K := ⟨by linarith [S₁.1],by linarith [S₁.2]⟩
    simpa only [Real.dist_eq] using Lp.dist_le_mul y yK s sK
  have I (s : ℝ) (S : s∈J) : Integrable (remainder f s r) :=
    remainder_integrable f s r C R C.coe_nonneg F (pvlip s S) W
  have coreI (s : ℝ) (S : s∈J) :
      IntegrableOn (fun u=>(f (s+u)-f s)/u) (Ioo (-r) r) := by
    apply ((I s S).comp_add_left s).integrableOn.congr_fun _ measurableSet_Ioo
    intro u U
    have P : s+u∈window s r := by
      change |s+u-s|<r
      rw [add_sub_cancel_left]
      exact abs_lt.2 U
    simp [remainder,constantCore,indicator_of_mem P]
  have PCore : ContDiffOn ℝ 1 (translatedPVCore f r) J := by
    apply actual_translated_pv_core_C1_of_half_holder f (deriv f) c r k R K₀ F (measurable_deriv f)
    · intro x X
      have X' := toK X
      exact DF x X' ▸ D x X'
    · exact Ccf.mono toK
    · exact coreI
    · intro x X y Y
      rw [DF x (toK X),DF y (toK Y)]
      simpa only [sub_sub_sub_cancel_right] using HH (x-c) (shiftK x (toK X)) (y-c) (shiftK y (toK Y))
  have LA : ContDiffOn ℝ 1 f (Ioo c (c+3*r)) := by
    intro x X
    have X' : x∈V := ⟨by linarith [X.1],by linarith [X.2]⟩
    have aca : ContDiffAt ℝ 1 A (x-c) := by
      have X'' : x-c∈Ioo (-(4*r)) (4*r) := ⟨by linarith [X.1],by linarith [X.2]⟩
      exact ((AC (x-c) X'').contDiffAt (isOpen_Ioo.mem_nhds X'')).of_le (by norm_num)
    have ha : ContDiffAt ℝ 1 (fun h : ℝ=>h-c) x := contDiffAt_id.sub contDiffAt_const
    have qs : ContDiffAt ℝ 1 (fun h=>openingCusp (h-c)) x :=
      ha.mul (ha.sqrt (sub_pos.mpr X.1).ne')
    have eq : f=ᶠ[𝓝 x] (fun y=>openingCusp (y-c)*A (y-c)) := by
      filter_upwards [isOpen_Ioo.mem_nhds X'] with y Y
      exact E y Y
    exact ((qs.mul (aca.comp x ha)).congr_of_eventuallyEq eq).contDiffWithinAt
  have cj : c∈J := ⟨by linarith,by linarith⟩
  have ch : c∈H := ⟨by linarith,by linarith⟩
  have Ct : ContDiffAt ℝ 1 (fixedPVTail f (c+2*r)) c :=
    (actual_fixed_pv_tail_C1 f F W (c+2*r) c (by linarith)).2
  have Ca := ((actual_moving_pv_annulus_C1 f c r R LA) c ch).contDiffAt (isOpen_Ioo.mem_nhds ch)
  have Cc := (PCore c cj).contDiffAt (isOpen_Ioo.mem_nhds cj)
  have Csmall : ContDiffAt ℝ 1 (fun s=>principalValue f s r) c := by
    apply ((Cc.add Ca).add Ct).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ch] with s S
    have sJ : s∈J := ⟨by linarith [S.1],by linarith [S.2]⟩
    rw [actual_pv_translated_core_outer f s r (I s sJ),
      actual_moving_pv_outer_is_annulus_plus_tail f c r s R S Z (I s sJ)]
    ring
  have Cbig : ContDiffAt ℝ 1 (fun s=>principalValue f s r₀) c := by
    apply Csmall.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds cj,
      Metric.ball_mem_nhds c R₀] with s S T
    have T' : |s-c|<r₀ := by simpa [Metric.mem_ball,Real.dist_eq] using T
    apply principal_value_radius_independent f s r₀ r L₀ C R₀ R L₀.coe_nonneg C.coe_nonneg F _ (pvlip s S) W
    intro y Y
    have SS := abs_lt.1 T'
    have YY := abs_lt.1 Y
    simpa [Real.dist_eq] using orig.dist_le_mul y
      ⟨by linarith [SS.1,YY.1],by linarith [SS.2,YY.2]⟩ s
      ⟨by linarith [SS.1],by linarith [SS.2]⟩
  have B' : ContDiffAt ℝ 1 (fun s=>principalValue f s r₀) (c+(0:ℝ)) := by
    simpa using Cbig
  exact B'.comp (f:=fun h : ℝ=>c+h) (g:=fun s=>principalValue f s r₀) 0
    (contDiffAt_const.add contDiffAt_id)

#print axioms actual_weighted_cusp_principalValue_C1
end
end SAQG.Release.Section32
