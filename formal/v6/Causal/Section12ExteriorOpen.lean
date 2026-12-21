import Causal.Section12ExteriorUniform
/-! An open neighborhood of the collapsed cut in four independent real
parameters; every ordered (even arbitrarily thin) segment in it has all
24 original exterior branches. -/
namespace SAQG.Causal.FacetTransport
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 520000

private theorem Vcont (i : RegisteredOpenHinge) (r : TentVertex) : Continuous (fun q=>extVec q i r) := by
  have P (j : TentVertex) : Continuous (fun q=>tipPts q j) := by cases j <;> dsimp [tipPts,lateralPoint] <;> fun_prop
  exact (P r).sub (P i.base)
private theorem nCont (i : RegisteredOpenHinge) : Continuous (fun q=>normalizedRay₀ q i) := by
  cases i with
  | old e => dsimp [normalizedRay₀,lineVel];fun_prop
  | new e => dsimp [normalizedRay₀,lineVel];fun_prop
  | side b k => exact Vcont _ _

private theorem metricC {F G : TiltArgs→FlatWardVector} (A : Continuous F) (B : Continuous G) :
    Continuous (fun q=>middleMetricLinear (F q) (G q)) := by
  unfold middleMetricLinear
  dsimp only [LinearMap.coe_mk,AddHom.coe_mk,referenceMetric,referenceTiltForm,obliqueEuclidean]
  fun_prop

private theorem tCont (i : RegisteredOpenHinge) : Continuous (fun q=>extT q i) := by
  unfold extT middleTangentGram
  exact ((metricC (Vcont _ _) (Vcont _ _)).mul (metricC (Vcont _ _) (Vcont _ _))).sub
    ((metricC (Vcont _ _) (Vcont _ _)).pow 2)

private theorem normCont (i : RegisteredOpenHinge) (R : TiltArgs→FlatWardVector) (G : Continuous R)
    (T : extT tOrigin i≠0) : ContinuousAt (fun q=>extNorm q i (R q)) tOrigin := by
  let u := fun q=>extVec q i (.shell i.edge.first)
  let v := fun q=>extVec q i (.shell i.edge.second)
  have U : Continuous u := Vcont _ _
  have V : Continuous v := Vcont _ _
  let m (F G : TiltArgs→FlatWardVector) := fun q=>middleMetricLinear (F q) (G q)
  have c {F G : TiltArgs→FlatWardVector} (A : Continuous F) (B : Continuous G) : Continuous (m F G) := metricC A B
  simp only [extNorm,middle_projected_gram_formula]
  change ContinuousAt (fun q => m R R q-(m v v q*m R u q*m u R q-
    m u v q*(m R u q*m v R q+m R v q*m u R q)+m u u q*m R v q*m v R q)/extT q i) tOrigin
  exact (c G G).continuousAt.sub ((((((c V V).mul (c G U)).mul (c U G)).sub
    ((c U V).mul (((c G U).mul (c V G)).add ((c G V).mul (c U G))))).add
    (((c U U).mul (c G V)).mul (c V G))).continuousAt.div (tCont i).continuousAt T)

private theorem gap_derived (q : TiltArgs) (W : q.1.1<q.1.2) (H : |q.2.1|<1)
    (i : RegisteredOpenHinge) (s : Bool×Fin 3) (S : s∈hingeCells i.hinge) (T : 0<extT q i) :
    let d := tReg q
    0<(registeredExteriorGram d i i.ray0 (i.ray1 s))^2-
      registeredExteriorGram d i i.ray0 i.ray0*registeredExteriorGram d i (i.ray1 s) (i.ray1 s) := by
  let d := tReg q; let M := registeredHingeGram d (.inr i) s
  have pp : 0<(localTangentBlock M).det := by
    rw [local_tangent_det_scalar M (registered_local_hinge_gram_is_symmetric d (.inr i) s)]
    change 0<registeredExteriorTangentDet (tReg q) i;rw [latExt_tangent];exact T
  have hh : (.inr i : AllRegisteredHinge)∈registeredCellHinges s := Finset.mem_filter.2 ⟨Finset.mem_univ _,S⟩
  have E := picked_hinge_permutation_reads s (.inr i) hh
  have V : M.det<0 := by
    change (registeredHingeGram d (.inr i) s).det<0
    rw [registered_local_frame_is_reread_of_cell d s _ _ E,affine_rebased_gram_determinant]
    change (registeredCellEdgeGram (lateralLineRegistration _ _ _ _) s).det<0
    rw [actual_lateral_cell_determinant_scales]
    have L : q.1.2-q.1.1≠0 := (sub_pos.mpr W).ne'
    have N : 1-lateralCellSign s*q.2.1≠0 := by
      obtain ⟨l,r⟩ := abs_lt.mp H
      rcases s with ⟨e,k⟩
      cases e <;> simp [lateralCellSign] <;> linarith only [l,r]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (mul_ne_zero L N)) (actual_reference_cell_det_negative s)
  have G := local_open_hinge_gap_of_negative_cell_det M (registered_local_hinge_gram_is_symmetric d (.inr i) s) pp V
  change 0<(registeredLocalProjected d (.inr i) s 0 1)^2-
    registeredLocalProjected d (.inr i) s 0 0*registeredLocalProjected d (.inr i) s 1 1 at G
  simpa only [registered_open_local_projection_is_actual,Matrix.cons_val_zero,Matrix.cons_val_one] using G

private theorem some_incident (i : RegisteredOpenHinge) : ∃ s : Bool×Fin 3,s∈hingeCells i.hinge := by revert i;decide

theorem native_exterior_uniform_near_collapse :
    ∀ᶠ q : TiltArgs in 𝓝 tOrigin, q.1.1<q.1.2→ExteriorBranchAt (tReg q) := by
  have H : ∀ᶠ q : TiltArgs in 𝓝 tOrigin, |q.2.1|<1 :=
    (show Continuous (fun q : TiltArgs=>|q.2.1|) by fun_prop).continuousAt.eventually
      (eventually_lt_nhds (show |tOrigin.2.1|<(1:ℝ) by norm_num [tOrigin]))
  have P (i : RegisteredOpenHinge) :
      ∀ᶠ q : TiltArgs in 𝓝 tOrigin, 0<extT q i ∧ 0<ext₀ q i ∧
        ∀ s : Bool×Fin 3,s∈hingeCells i.hinge→0<ext₁ q i s := by
    obtain ⟨c,hc⟩:=some_incident i
    obtain ⟨t,u,_⟩:=exterior_regularized_margins i c hc
    have U := (normCont i _ (nCont i) t.ne').eventually (eventually_gt_nhds u)
    have Z (s : Bool×Fin 3) : ∀ᶠ q : TiltArgs in 𝓝 tOrigin, s∈hingeCells i.hinge→0<ext₁ q i s := by
      by_cases A : s∈hingeCells i.hinge
      · have B := (normCont i _ (Vcont i (i.ray1 s)) t.ne').eventually
            (eventually_gt_nhds (exterior_regularized_margins i s A).2.2)
        exact B.mono fun _ p _=>p
      · exact .of_forall fun _ h=>False.elim (A h)
    exact ((tCont i).continuousAt.eventually (eventually_gt_nhds t)).and (U.and (Filter.eventually_all.mpr Z))
  filter_upwards [H,Filter.eventually_all.mpr P] with q N F w i
  obtain ⟨T,U,Z⟩:=F i
  refine ⟨by rw [latExt_tangent];exact T,?_⟩
  intro s S
  have V := Z s S
  have A : 0<(scale₀ q i)^2 := by cases i <;> simp [scale₀,sq_pos_of_pos (sub_pos.mpr w)]
  refine ⟨?_,?_,gap_derived q w N i s S T⟩
  · change 0<registeredExteriorGram (tReg q) i i.ray0 i.ray0
    rw [actual_ext_scaled_first];exact mul_pos A U
  · change 0<registeredExteriorGram (tReg q) i (i.ray1 s) (i.ray1 s);rw [latExt_norm];exact V

#print axioms native_exterior_uniform_near_collapse
end
end SAQG.Causal.FacetTransport
