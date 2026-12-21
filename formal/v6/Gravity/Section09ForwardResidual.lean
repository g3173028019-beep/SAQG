import Gravity.MaterialActualAxialPullbackComp
import Gravity.MaterialActualNativeProbeFirstJet
import Gravity.MaterialActualAxialPhysicalChart

/-! Original smooth local metric lift, in the forward chart variable.
An axial trial update transports the *current physical residual*, not the
target tensor alone. The derivative below is pre-solution and is not an
assertion of an exact right inverse off the zero set. -/
noncomputable section
set_option autoImplicit false
open Set Filter Matrix
open scoped Topology BigOperators ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def materialAxialAdvance (d : Fin 4→H) (ξ : H→Fin 4→ℝ) (t : ℝ) (q : H) : H :=
  materialAxialRetreat d ξ (-t) q

private theorem actual_material_advance_derivative
    (d : Fin 4→H) (ξ : H→Fin 4→ℝ) {q : H}
    (hx : ∀ a,DifferentiableAt ℝ (fun p=>ξ p a) q) (t : ℝ) :
    HasFDerivAt (materialAxialAdvance d ξ t)
      ((ContinuousLinearMap.id ℝ H) +
        t • ∑ a,(fderiv ℝ (fun p=>ξ p a) q).smulRight (d a)) q := by
  have D : HasFDerivAt (materialAxialVelocity d ξ)
      (∑ a,(fderiv ℝ (fun p=>ξ p a) q).smulRight (d a)) q :=
    HasFDerivAt.fun_sum (fun a _=>(hx a).hasFDerivAt.smul_const (d a))
  have E : materialAxialAdvance d ξ t = (id + t • materialAxialVelocity d ξ) := by
    funext p
    change p - (-t) • materialAxialVelocity d ξ p = p + t • materialAxialVelocity d ξ p
    simp
  rw [E]
  exact (hasFDerivAt_id q).add (D.const_smul t)

theorem original_forward_axial_map_preserves_native_plane
    (d : Fin 4→H) (e : Fin 4→H→L[ℝ]ℝ)
    (ξ : H→Fin 4→ℝ) (q : H)
    (hd : ∀ a b,e a (d b)=if a=b then 1 else 0)
    (hx : ∀ a,DifferentiableAt ℝ (fun p=>ξ p a) q) (t : ℝ) :
    RespectsMaterialCoordinatePlane (materialAxialAdvance d ξ t) d e q := by
  intro i
  let c := fun a : Fin 4=>(if a=i then (1:ℝ) else 0) + t*fderiv ℝ (fun p=>ξ p a) q (d i)
  have Hv : fderiv ℝ (materialAxialAdvance d ξ t) q (d i) = ∑ a,c a • d a := by
    rw [(actual_material_advance_derivative d ξ hx t).fderiv]
    simp [c, sum_apply, add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
  rw [Hv]
  apply Finset.sum_congr rfl
  intro a _
  change c a • d a =
    e a (fderiv ℝ (materialAxialAdvance d ξ t) q (d i)) • d a
  rw [Hv]
  simp [map_sum,hd, mul_ite, smul_eq_mul]

theorem original_actual_forward_target_pullback_derivative
    (φ : H→H) (d : Fin 4→H) (e : Fin 4→H→L[ℝ]ℝ)
    (h : H→MaterialSmallMatrix) (ξ : H→Fin 4→ℝ) (q : H) (i j : Fin 4)
    (hd : ∀ a b,e a (d b)=if a=b then 1 else 0)
    (hx : ∀ a,DifferentiableAt ℝ (fun p=>ξ p a) q)
    (hφ : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ φ (materialAxialAdvance d ξ t q))
    (hP : ∀ a b,DifferentiableAt ℝ
      (fun p=>actualMaterialTensorPullback φ d e h p a b) q) :
    HasDerivAt (fun t=>actualMaterialTensorPullback (φ ∘ materialAxialAdvance d ξ t) d e h q i j)
      (materialNativeLie (actualMaterialTensorPullback φ d e h) d ξ q i j) 0 := by
  let P := actualMaterialTensorPullback φ d e h
  have hd0 : HasDerivAt (fun t=>actualMaterialTensorPullback (materialAxialRetreat d ξ t) d e P q i j)
      (- materialNativeLie P d ξ q i j) 0 := by
    simpa only [Matrix.zero_apply,zero_sub] using
      (original_material_retreat_pullback_derivative (fun p : ℝ×H=>P p.2) (fun _=>0)
        d e ξ q i j hd hx
        (fun a b=>by
          change DifferentiableAt ℝ ((fun x=>P x a b) ∘ (Prod.snd : ℝ×H→H)) ((0:ℝ),q)
          exact (hP a b).comp ((0:ℝ),q) differentiableAt_snd)
        (fun a b=>by simpa using hasDerivAt_const (0:ℝ) (P q a b)))
  have Adv : HasDerivAt
      (fun t=>actualMaterialTensorPullback (materialAxialAdvance d ξ t) d e P q i j)
      (materialNativeLie P d ξ q i j) 0 := by
    have Dneg : HasDerivAt (fun t : ℝ=> -t) (-1) 0 := (hasDerivAt_id (0:ℝ)).neg
    have C := hd0.comp_of_eq 0 Dneg (neg_zero)
    change HasDerivAt (fun t=>actualMaterialTensorPullback (materialAxialRetreat d ξ (-t)) d e P q i j)
      (materialNativeLie P d ξ q i j) 0
    convert C using 1
    · rfl
    · ring
  apply Adv.congr_of_eventuallyEq
  filter_upwards [hφ] with t ht
  exact congrArg (fun m : MaterialSmallMatrix=>m i j)
    (original_actual_material_pullback_comp φ (materialAxialAdvance d ξ t) d e h q ht
      (actual_material_advance_derivative d ξ hx t).differentiableAt
      (original_forward_axial_map_preserves_native_plane d e ξ q hd hx t))

theorem original_native_lie_sub
    (g P : H→MaterialSmallMatrix) (d : Fin 4→H)
    (ξ : H→Fin 4→ℝ) (q : H) (i j : Fin 4)
    (hg : ∀ a b,DifferentiableAt ℝ (fun p=>g p a b) q)
    (hp : ∀ a b,DifferentiableAt ℝ (fun p=>P p a b) q) :
    materialNativeLie (fun p=>g p-P p) d ξ q i j =
      materialNativeLie g d ξ q i j - materialNativeLie P d ξ q i j := by
  unfold materialNativeLie
  have D := ((hg i j).hasFDerivAt.sub (hp i j).hasFDerivAt).fderiv
  change fderiv ℝ (fun p=>g p i j-P p i j) q =
    fderiv ℝ (fun p=>g p i j) q - fderiv ℝ (fun p=>P p i j) q at D
  simp [Matrix.sub_apply, D, mul_sub, Finset.sum_sub_distrib]
  ring

/-- Variation of the true off-shell residual at an arbitrary registered
chart. The axial correction adds precisely the Lie derivative of the
current mismatch, which vanishes at zero mismatch. -/
theorem original_off_shell_forward_metric_residual_derivative
    (G : ℝ→H→MaterialSmallMatrix) (u h : H→MaterialSmallMatrix)
    (φ : H→H) (d : Fin 4→H) (e : Fin 4→H→L[ℝ]ℝ) (ξ : H→Fin 4→ℝ)
    (q : H) (i j : Fin 4)
    (hd : ∀ a b,e a (d b)=if a=b then 1 else 0)
    (hx : ∀ a,DifferentiableAt ℝ (fun p=>ξ p a) q)
    (hφ : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ φ (materialAxialAdvance d ξ t q))
    (hg : ∀ a b,DifferentiableAt ℝ (fun p=>G 0 p a b) q)
    (hp : ∀ a b,DifferentiableAt ℝ (fun p=>actualMaterialTensorPullback φ d e h p a b) q)
    (hr : HasDerivAt (fun t=>G t q i j)
      (u q i j + materialNativeLie (G 0) d ξ q i j) 0) :
    HasDerivAt (fun t=>G t q i j-
      actualMaterialTensorPullback (φ ∘ materialAxialAdvance d ξ t) d e h q i j)
      (u q i j + materialNativeLie
        (fun p=>G 0 p-actualMaterialTensorPullback φ d e h p) d ξ q i j) 0 := by
  rw [original_native_lie_sub (G 0) _ d ξ q i j hg hp]
  convert hr.sub (original_actual_forward_target_pullback_derivative φ d e h ξ q i j hd hx hφ hp)
    using 1; ring

open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder

private theorem original_forward_native_curve_lie
    (p : ChartParameters) (d : Fin 4→MovingInput) (W : MovingInput→MovingInput)
    (ξ : MovingInput→Fin 4→ℝ) (q : MovingInput)
    (hW : ∀ᶠ x in 𝓝 q,ContDiffAt ℝ ∞ W x ∧
      MaterialSmoothFieldAt (movingLaboratory p) (movingU p) (movingInv p) x) (i j : Fin 4) :
    materialNativeLie (fun x=>nativeMaterialVariationMetric p d W (0,x)) d ξ q i j =
      actualMaterialLieMetric p.κ (movingLaboratory p) (movingU p) (movingInv p) d ξ i j q := by
  have E (a b : Fin 4) :
      (fun x=>nativeMaterialVariationMetric p d W (0,x) a b)=ᶠ[𝓝 q]
        inducedGram p.κ (movingLaboratory p) (movingU p) (movingInv p) (d a) (d b) :=
    hW.mono (fun x hx=>original_actual_native_variation_metric_at_zero p d hx.1 hx.2 a b)
  have S (a b : Fin 4) :
      inducedGram p.κ (movingLaboratory p) (movingU p) (movingInv p) (d a) (d b) q =
      inducedGram p.κ (movingLaboratory p) (movingU p) (movingInv p) (d b) (d a) q :=
    targetPair_symm p.κ _ _
  simp only [materialNativeLie,actualMaterialLieMetric,scalarPartial,(E i j).fderiv_eq,
    fun a b=>(E a b).eq_of_nhds,Finset.sum_add_distrib]
  rw [show (∑ k,fderiv ℝ (fun x=>ξ x k) q (d j) *
    inducedGram p.κ (movingLaboratory p) (movingU p) (movingInv p) (d i) (d k) q)=
      ∑ k,fderiv ℝ (fun x=>ξ x k) q (d j) *
        inducedGram p.κ (movingLaboratory p) (movingU p) (movingInv p) (d k) (d i) q from
        Finset.sum_congr rfl (fun k _=>congrArg _ (S i k))]

/-- The actual common cofactor-driven offset is applied to u, not to a
coordinate-inverted target; the native mark equation is satisfied exactly
while the metric equation includes only the true Lie residual. -/
theorem original_actual_computed_forward_residual_and_mark
    (p : ChartParameters) (N : MovingInput→Fin 9→Tangent)
    (φ : MovingInput→MovingInput) (u h : MovingInput→MaterialSmallMatrix)
    (v : MovingInput→ℝ) {O : Set MovingInput} (hO : IsOpen O)
    (data : ∀ q∈O,OriginalNativeAxialCollarData p originalMaterialSpacetimeDirections N q)
    (hs : ∀ q∈O,MaterialSmoothRows u q) (sym : ∀ q∈O,∀ i j,u q i j=u q j i)
    (vs : ∀ q∈O,ContDiffAt ℝ ∞ v q)
    (mj : ∀ q∈O,ContDiffAt ℝ ∞ (movingActualMark p) (q,originalMaterialSpacetimeDirections 3))
    (rank : ∀ q∈O,actualTameNativeAxialDet p
      (fun y=>(y,originalMaterialSpacetimeDirections 3)) (originalMaterialSpacetimeDirections 3)
      (fun _=>originalMaterialSpacetimeDirections 0) (fun _=>originalMaterialSpacetimeDirections 2) q≠0)
    (q : MovingInput) (hq : q∈O) (i j : Fin 4) :
    let d := originalMaterialSpacetimeDirections
    let e := originalMaterialSpacetimeDual
    let ξ := nativeProbeHistoryAxial p d (d 3) 0 2 N u v
    let W := nativeProbeHistoryMaterialLift p d (d 3) 0 2 N u v
    let G := fun t x=>nativeMaterialVariationMetric p d W (t,x)
    (∀ᶠ t in 𝓝 (0:ℝ),DifferentiableAt ℝ φ (materialAxialAdvance d ξ t q)) →
    (∀ a b,DifferentiableAt ℝ (fun x=>actualMaterialTensorPullback φ d e h x a b) q) →
    HasDerivAt (fun t=>G t q i j-
      actualMaterialTensorPullback (φ∘materialAxialAdvance d ξ t) d e h q i j)
      (u q i j+materialNativeLie (fun x=>G 0 x-actualMaterialTensorPullback φ d e h x) d ξ q i j) 0 ∧
    HasDerivAt (fun t=>nativeMaterialVariationMark p (d 3) W (t,q)) (v q) 0 := by
  intro d e ξ W G hφ hp
  let V := nativeComputedMetricOffset p d N u
  have Vd := original_actual_computed_native_offset_regular_on p d N u hO data hs
  have allS (x : MovingInput) (hx : x∈O) :
      (∀ a,ContDiffAt ℝ ∞ (fun y=>ξ y a) x) ∧ ContDiffAt ℝ ∞ (materialAxialVelocity d ξ) x ∧
        ContDiffAt ℝ ∞ W x :=
    original_actual_native_axial_quantities_smooth p d (d 3) 0 2 V v x
      (Vd x hx) (vs x hx) (mj x hx) (rank x hx)
  have nb : ∀ᶠ x in 𝓝 q,x∈O := hO.mem_nhds hq
  have hW : ∀ᶠ x in 𝓝 q,ContDiffAt ℝ ∞ W x ∧
      MaterialSmoothFieldAt (movingLaboratory p) (movingU p) (movingInv p) x :=
    nb.mono (fun x hx=>⟨(allS x hx).2.2,
      ⟨fun a=>((data x hx).physical.lab a).contDiffAt.of_le le_top,
        (data x hx).physical.compact.contDiffAt.of_le le_top,
        (data x hx).physical.inverse.contDiffAt.of_le le_top⟩⟩)
  have jd := original_native_history_metric_mark_scalar_probe_first_jet p d (d 3) 0 2
    (by decide) N u (fun _=> (0:ℝ)) (fun _=> (0:ℝ)) v hO data hs sym vs mj rank q hq i j
  let A := ContinuousLinearMap.fst ℝ ℝ (ℝ×ℝ)
  let B := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×ℝ))
  have a := A.hasFDerivAt.comp_hasDerivAt 0 jd
  have b := B.hasFDerivAt.comp_hasDerivAt 0 jd
  change HasDerivAt (fun t=>G t q i j)
    (u q i j+actualMaterialLieMetric p.κ (movingLaboratory p) (movingU p) (movingInv p) d ξ i j q) 0 at a
  change HasDerivAt (fun t=>nativeMaterialVariationMark p (d 3) W (t,q)) (v q) 0 at b
  rw [← original_forward_native_curve_lie p d W ξ q hW i j] at a
  have hg (a b : Fin 4) : DifferentiableAt ℝ (fun x=>G 0 x a b) q := by
    have C := (original_actual_native_variation_metric_smooth p d hW.self_of_nhds.1
      hW.self_of_nhds.2 a b).differentiableAt (by simp)
    exact C.comp q ((differentiableAt_const (c:=(0:ℝ))).prodMk differentiableAt_id)
  exact ⟨original_off_shell_forward_metric_residual_derivative G u h φ d e ξ q i j
    original_material_spacetime_frame_dual
    (fun k=>((allS q hq).1 k).differentiableAt (by simp)) hφ hg hp a,b⟩

/-- Component estimate in the actual four-direction frame. The blend
multiplies the true native defect by a fixed χ; there is no inverse χ.
The low estimate deliberately controls the *unblended* defect on the
transition collar rather than a logically insufficient weighted residual. -/
theorem original_forward_localized_lie_defect_bound
    (g : H→MaterialSmallMatrix) (d : Fin 4→H) (ξ : H→Fin 4→ℝ)
    (q : H) (i j : Fin 4) (χ X X₁ E E₁ : ℝ)
    (X0 : 0≤X) (X10 : 0≤X₁)
    (χb : |χ|≤1)
    (ξb : ∀ a,|ξ q a|≤X)
    (dξb : ∀ a b,|fderiv ℝ (fun x=>ξ x a) q (d b)|≤X₁)
    (gb : ∀ a b,|g q a b|≤E)
    (dgb : ∀ a b c,|fderiv ℝ (fun x=>g x a b) q (d c)|≤E₁) :
    |χ*materialNativeLie g d ξ q i j|≤4*(X*E₁+2*X₁*E) := by
  have B (k : Fin 4) : |ξ q k*fderiv ℝ (fun x=>g x i j) q (d k) +
      fderiv ℝ (fun x=>ξ x k) q (d i)*g q k j +
      fderiv ℝ (fun x=>ξ x k) q (d j)*g q i k| ≤ X*E₁+2*X₁*E := by
    have H0 := mul_le_mul (ξb k) (dgb i j k) (abs_nonneg _) X0
    have H1 := mul_le_mul (dξb k i) (gb k j) (abs_nonneg _) X10
    have H2 := mul_le_mul (dξb k j) (gb i k) (abs_nonneg _) X10
    have A := abs_add_le (ξ q k*fderiv ℝ (fun x=>g x i j) q (d k))
      (fderiv ℝ (fun x=>ξ x k) q (d i)*g q k j)
    have D := abs_add_le (ξ q k*fderiv ℝ (fun x=>g x i j) q (d k) +
      fderiv ℝ (fun x=>ξ x k) q (d i)*g q k j)
      (fderiv ℝ (fun x=>ξ x k) q (d j)*g q i k)
    rw [abs_mul,abs_mul] at A
    rw [abs_mul] at D
    linarith
  let term := fun k : Fin 4=>ξ q k*fderiv ℝ (fun x=>g x i j) q (d k) +
      fderiv ℝ (fun x=>ξ x k) q (d i)*g q k j +
      fderiv ℝ (fun x=>ξ x k) q (d j)*g q i k
  have S : materialNativeLie g d ξ q i j = ∑ k,term k := by
    simp [materialNativeLie,term,Finset.sum_add_distrib]
  rw [S,abs_mul]
  calc
    _ ≤ 1 * |∑ k,term k| := mul_le_mul_of_nonneg_right χb (abs_nonneg _)
    _ ≤ 4*(X*E₁+2*X₁*E) := by
      rw [one_mul]
      calc
        _ ≤ ∑ k,|term k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin 4,(X*E₁+2*X₁*E) := Finset.sum_le_sum (fun k _=>B k)
        _ = _ := by simp; ring

#print axioms original_forward_axial_map_preserves_native_plane
#print axioms original_actual_forward_target_pullback_derivative
#print axioms original_native_lie_sub
#print axioms original_off_shell_forward_metric_residual_derivative
#print axioms original_actual_computed_forward_residual_and_mark
#print axioms original_forward_localized_lie_defect_bound
end SAQG.Sections.Gravity.MaterialGramConnection
