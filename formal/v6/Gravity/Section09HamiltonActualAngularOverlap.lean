import Gravity.Section09HamiltonAngularOverlapCarrier
import Gravity.MaterialNativeLabTangents
import Gravity.MaterialMarkRemainder
import Gravity.Section09HamiltonForwardPair
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Filter Matrix
open scoped Topology Matrix.Norms.Operator Matrix
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.Smooth9 SAQG.Sections.Gravity.Smooth9.RingMask
namespace AngularOverlapAux
private def phaseCLM : MovingInput →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ×ℝ)).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ×ℝ×ℝ)).comp
        (ContinuousLinearMap.fst ℝ Spacetime FieldOffsets)))+
  ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 13=>ℝ) 4).comp
    (ContinuousLinearMap.snd ℝ Spacetime FieldOffsets))

theorem actual_azimuth_derivative (q v : MovingInput) :
    fderiv ℝ movingAzimuth q v=cy v+v.2 4 := by
  have he : movingAzimuth = phaseCLM := rfl
  rw [he,phaseCLM.fderiv]
  rfl
/-- The offset sign flip is linear; the translation by 2π is only
in the base point, not in its tangent. -/
def registeredDeckRate (v : MovingInput) : MovingInput :=
  (v.1,registeredDeckOffsets v.2)

theorem registered_deck_on_line (q v : MovingInput) (s : ℝ) :
    registeredDeck (straight q v s)=
      straight (registeredDeck q) (registeredDeckRate v) s := by
  apply Prod.ext
  · change (ct q+s*ct v,cx q+s*cx v,cz q+s*cz v,cy q+s*cy v+2*Real.pi)=
      (ct q+s*ct v,cx q+s*cx v,cz q+s*cz v,cy q+2*Real.pi+s*cy v)
    rw [add_right_comm (cy q) (s*cy v) (2*Real.pi)]
  · funext i
    fin_cases i <;> simp [registeredDeck,registeredDeckRate,registeredDeckOffsets,straight] <;> ring

theorem source_return_involutive : Ws*Ws=(1:M3) := by
  rw [Ws,Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]

theorem literal_deck_inverse (p : ChartParameters) (q : MovingInput) :
    movingInv p (registeredDeck q)=Ws*movingInv p q := by
  have hl := moving_actual_inverse p (registeredDeck q)
  have hr : movingU p (registeredDeck q)*(Ws*movingInv p q)=1 := by
    rw [(literal_registered_field_right_return p q).2,Matrix.mul_assoc,
      ← Matrix.mul_assoc Ws Ws,source_return_involutive,Matrix.one_mul]
    exact mul_eq_one_comm.mp (moving_actual_inverse p q)
  calc
    movingInv p (registeredDeck q)=movingInv p (registeredDeck q)*1 := (Matrix.mul_one _).symm
    _=movingInv p (registeredDeck q)*(movingU p (registeredDeck q)*(Ws*movingInv p q)) := by rw [hr]
    _=Ws*movingInv p q := by rw [←Matrix.mul_assoc,hl,Matrix.one_mul]

theorem literal_deck_compact_velocity (p : ChartParameters) (q v : MovingInput)
    (h : DifferentiableAt ℝ (movingU p) q)
    (h' : DifferentiableAt ℝ (movingU p) (registeredDeck q)) :
    fderiv ℝ (movingU p) (registeredDeck q) (registeredDeckRate v)=
      fderiv ℝ (movingU p) q v * Ws := by
  have h₁ := h.hasFDerivAt.comp_hasDerivAt_of_eq 0 (quiet_native_straight_deriv q v)
    (by simp [straight])
  have h₂ := h'.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (quiet_native_straight_deriv (registeredDeck q) (registeredDeckRate v))
    (by simp [straight])
  have hr := h₁.mul_const Ws
  have he : (fun s : ℝ => movingU p (straight (registeredDeck q) (registeredDeckRate v) s))=
      fun s => movingU p (straight q v s)*Ws := by
    funext s
    rw [← registered_deck_on_line,(literal_registered_field_right_return p (straight q v s)).2]
  change HasDerivAt (fun s : ℝ => movingU p (straight (registeredDeck q) (registeredDeckRate v) s))
    (fderiv ℝ (movingU p) (registeredDeck q) (registeredDeckRate v)) 0 at h₂
  rw [he] at h₂
  exact h₂.unique hr

theorem literal_deck_compact_norm (p : ChartParameters) (q v : MovingInput)
    (h : DifferentiableAt ℝ (movingU p) q)
    (h' : DifferentiableAt ℝ (movingU p) (registeredDeck q)) :
    normSq p.κ (lieRate (movingU p) (movingInv p) (registeredDeckRate v) (registeredDeck q))=
      normSq p.κ (lieRate (movingU p) (movingInv p) v q) := by
  unfold lieRate directionalRate
  rw [literal_deck_compact_velocity p q v h h',literal_deck_inverse]
  unfold normSq
  have he := pair_conjugation p.κ Ws Ws
    (movingInv p q*fderiv ℝ (movingU p) q v)
    (movingInv p q*fderiv ℝ (movingU p) q v) source_return_involutive
  simpa only [Matrix.mul_assoc] using he

theorem literal_mark_deck_invariant (p : ChartParameters) (q v : MovingInput)
    (h : DifferentiableAt ℝ (movingU p) q)
    (h' : DifferentiableAt ℝ (movingU p) (registeredDeck q)) :
    movingActualMark p (registeredDeck q,registeredDeckRate v)=movingActualMark p (q,v) := by
  have hH : literalMovingHeight p (registeredDeck q)=literalMovingHeight p q := by
    simp [literalMovingHeight,registeredDeck,registeredDeckOffsets,ct,cx,cz,arcSource,tSource,
      centralSource,axialSource]
  have hR : movingRadius p (registeredDeck q)=movingRadius p q := by
    simp [movingRadius,registeredDeck,registeredDeckOffsets,cx]
  unfold movingActualMark actualJetMark
  dsimp only
  rw [literal_deck_compact_norm p q v h h',hH,hR,actual_azimuth_derivative,actual_azimuth_derivative]
  simp [registeredDeckRate,registeredDeckOffsets,cy]

end AngularOverlapAux
open AngularOverlapAux (literal_mark_deck_invariant literal_deck_inverse)
private def overlapRateCLM : MovingInput→L[ℝ]MovingInput :=
  (ContinuousLinearMap.id ℝ Spacetime).prodMap
    (LinearMap.toContinuousLinearMap {
      toFun := registeredDeckOffsets
      map_add' := by
        intro v w
        funext i
        fin_cases i <;> simp [registeredDeckOffsets,Pi.add_apply,add_comm]
      map_smul' := by
        intro c v
        funext i
        fin_cases i <;> simp [registeredDeckOffsets,Pi.smul_apply] })
private theorem overlap_deck_deriv (b : MovingInput) :
    HasFDerivAt registeredDeck overlapRateCLM b := by
  have E : registeredDeck = fun q=>overlapRateCLM q + angularPhysicalTranslation := by
    funext q
    rcases q with ⟨⟨t,x,z,y⟩,v⟩
    simp [registeredDeck,overlapRateCLM,angularPhysicalTranslation,ct,cx,cz,cy,Prod.add_def]
  rw [E]
  exact overlapRateCLM.hasFDerivAt.add_const _
private theorem overlap_material_mark_same
    (p : ChartParameters) (X : MovingInput→MovingInput) (q a : MovingInput)
    (R : (fun y=>X (y+a))=ᶠ[𝓝 q](registeredDeck ∘ X))
    (DX : DifferentiableAt ℝ X q)
    (hU : DifferentiableAt ℝ (movingU p) (X q))
    (hUr : DifferentiableAt ℝ (movingU p) (registeredDeck (X q))) :
    actualHamiltonMark p X (q+a)=actualHamiltonMark p X q := by
  have D := fderiv_comp_add_right (𝕜:=ℝ) (f:=X) (x:=q) a
  rw [R.fderiv_eq] at D
  let v := originalMaterialSpacetimeDirections 3
  have J : fderiv ℝ X (q+a) v = AngularOverlapAux.registeredDeckRate (fderiv ℝ X q v) :=
    congrArg (fun D : MovingInput→L[ℝ]MovingInput=>D v)
      (D.symm.trans ((overlap_deck_deriv (X q)).comp q DX.hasFDerivAt).fderiv)
  unfold actualHamiltonMark
  change movingActualMark p (X (q+a),fderiv ℝ X (q+a) v)=movingActualMark p (X q,fderiv ℝ X q v)
  have V : X (q+a)=registeredDeck (X q) := R.eq_of_nhds
  rw [V,J]
  exact literal_mark_deck_invariant p _ _ hU hUr

private def angularOverlapRotate (v : MaterialGramConnection.Tangent) : MaterialGramConnection.Tangent := (v.1,Ws*v.2*Ws)
private theorem angular_overlap_pair_preserved (κ : ℝ) (v w : MaterialGramConnection.Tangent) :
    targetPair κ (angularOverlapRotate v) (angularOverlapRotate w)=targetPair κ v w := by
  unfold targetPair angularOverlapRotate pair
  have E : (Ws*v.2*Ws)*(Ws*w.2*Ws) = Ws*v.2*(Ws*Ws)*w.2*Ws := by noncomm_ring
  change laboratoryPair v.1 w.1 + -κ*(((Ws*v.2*Ws)*(Ws*w.2*Ws)).trace.re) =
    laboratoryPair v.1 w.1 + -κ*(v.2*w.2).trace.re
  rw [E,AngularOverlapAux.source_return_involutive,Matrix.mul_one,Matrix.trace_mul_cycle,
    ←Matrix.mul_assoc,AngularOverlapAux.source_return_involutive,Matrix.one_mul]

private theorem angular_overlap_metric_same (p : ChartParameters) (X : MovingInput→MovingInput)
    (q a : MovingInput) (R : (fun y=>X (y+a))=ᶠ[𝓝 q](registeredDeck ∘ X))
    (DX : DifferentiableAt ℝ X q) (hU : DifferentiableAt ℝ (movingU p) (X q)) :
    actualHamiltonMetric p X (q+a)=actualHamiltonMetric p X q := by
  let L := movingLaboratory p ∘ X
  let U := movingU p ∘ X
  let C := movingInv p ∘ X
  have M : ∀ y, movingLaboratory p (registeredDeck y)=movingLaboratory p y :=
    fun y=>(literal_registered_field_right_return p y).1
  have UH : (fun y=>U (y+a))=ᶠ[𝓝 q](fun y=>U y*Ws) :=
    R.mono (fun y H=>by
      change movingU p (X (y+a))=movingU p (X y)*Ws
      change X (y+a)=registeredDeck (X y) at H
      rw [H,(literal_registered_field_right_return p (X y)).2])
  have Reach : X (q+a)=registeredDeck (X q) := R.eq_of_nhds
  have CW : C (q+a)=Ws*C q := by
    change movingInv p (X (q+a))=Ws*movingInv p (X q)
    rw [Reach,literal_deck_inverse]
  have J (v : MovingInput) : targetVelocity L U C v (q+a)=angularOverlapRotate (targetVelocity L U C v q) := by
    apply Prod.ext
    · funext i
      let Li := fun y=>L y i
      have D : (fun y=>Li (y+a))=ᶠ[𝓝 q]Li :=
        R.mono (fun y H=>by
          change movingLaboratory p (X (y+a)) i=movingLaboratory p (X y) i
          change X (y+a)=registeredDeck (X y) at H
          rw [H,M])
      have E := fderiv_comp_add_right (𝕜:=ℝ) (f:=Li) (x:=q) a
      rw [D.fderiv_eq] at E
      exact congrArg (fun A : MovingInput→L[ℝ]ℝ=>A v) E.symm
    · have D := fderiv_comp_add_right (𝕜:=ℝ) (f:=U) (x:=q) a
      rw [UH.fderiv_eq] at D
      let Rmul : M3→L[ℝ]M3 := (ContinuousLinearMap.mul ℝ M3).flip Ws
      have RX : HasFDerivAt (fun y=>U y*Ws) (Rmul.comp (fderiv ℝ U q)) q :=
        Rmul.hasFDerivAt.comp q (hU.comp q DX).hasFDerivAt
      have H : fderiv ℝ U (q+a) v=fderiv ℝ U q v*Ws :=
        congrArg (fun A : MovingInput→L[ℝ]M3=>A v) (D.symm.trans RX.fderiv)
      change C (q+a)*fderiv ℝ U (q+a) v=Ws*(C q*fderiv ℝ U q v)*Ws
      rw [CW,H]
      noncomm_ring
  ext i j
  change targetPair p.κ (targetVelocity L U C _ (q+a)) (targetVelocity L U C _ (q+a)) =
    targetPair p.κ (targetVelocity L U C _ q) (targetVelocity L U C _ q)
  rw [J,J,angular_overlap_pair_preserved]

theorem actual_physical_pair_same_angular_deck
    (p : ChartParameters) (X ψ : MovingInput→MovingInput) (q a : MovingInput)
    (P : (fun y=>ψ (y+a))=ᶠ[𝓝 q](fun y=>ψ y+a))
    (Xq : (fun y=>X (y+a))=ᶠ[𝓝 q](registeredDeck ∘ X))
    (Xr : (fun y=>X (y+a))=ᶠ[𝓝 (ψ q)](registeredDeck ∘ X))
    (Dψ : DifferentiableAt ℝ ψ q)
    (Dq : DifferentiableAt ℝ X q) (Dr : DifferentiableAt ℝ X (ψ q))
    (Uq : DifferentiableAt ℝ (movingU p) (X q))
    (Uq' : DifferentiableAt ℝ (movingU p) (registeredDeck (X q)))
    (Ur : DifferentiableAt ℝ (movingU p) (X (ψ q))) :
    actualHamiltonPhysicalOutput p X ψ (q+a)=actualHamiltonPhysicalOutput p X ψ q := by
  have V : ψ (q+a)=ψ q+a := P.eq_of_nhds
  have D := fderiv_comp_add_right (𝕜:=ℝ) (f:=ψ) (x:=q) a
  rw [P.fderiv_eq,(Dψ.hasFDerivAt.add_const a).fderiv] at D
  have G := angular_overlap_metric_same p X (ψ q) a Xr Dr Ur
  apply Prod.ext
  · ext i j
    change actualMaterialTensorPullback ψ originalMaterialSpacetimeDirections originalMaterialSpacetimeDual
      (actualHamiltonMetric p X) (q+a) i j = _
    simp only [actualHamiltonPhysicalOutput,actualMaterialTensorPullback,
      actualMaterialCoordinateJacobian,Matrix.of_apply,V,D,G]
  · exact overlap_material_mark_same p X q a Xq Dq Uq Uq'

#print axioms actual_physical_pair_same_angular_deck

def packedAngularOverlapPair (p : ChartParameters) (X₀ : MovingInput→MovingInput)
    (f : PackedForwardField) (x : TorusCover) : MaterialSmallMatrix×ℝ :=
  actualHamiltonPhysicalOutput p (packedNativeImmersion X₀ f) (hActualAxialMap (packedNativeAxialCover f))
    (hNormalizedSite x)

structure PackedActualAngularTraceAt (p : ChartParameters) (X₀ : MovingInput→MovingInput)
    (f : PackedForwardField) (x : TorusCover) : Prop where
  refFixed : ∀ᶠ q in 𝓝 (hNormalizedSite x), X₀ (q+angularPhysicalTranslation)=registeredDeck (X₀ q)
  refMoved : ∀ᶠ q in 𝓝 (hActualAxialMap (packedNativeAxialCover f) (hNormalizedSite x)),
    X₀ (q+angularPhysicalTranslation)=registeredDeck (X₀ q)
  coordinate : DifferentiableAt ℝ (hActualAxialMap (packedNativeAxialCover f)) (hNormalizedSite x)
  fixed : DifferentiableAt ℝ (packedNativeImmersion X₀ f) (hNormalizedSite x)
  moved : DifferentiableAt ℝ (packedNativeImmersion X₀ f)
    (hActualAxialMap (packedNativeAxialCover f) (hNormalizedSite x))
  markCompact : DifferentiableAt ℝ (movingU p) (packedNativeImmersion X₀ f (hNormalizedSite x))
  markCompactDeck : DifferentiableAt ℝ (movingU p)
    (registeredDeck (packedNativeImmersion X₀ f (hNormalizedSite x)))
  metricCompact : DifferentiableAt ℝ (movingU p)
    (packedNativeImmersion X₀ f (hActualAxialMap (packedNativeAxialCover f) (hNormalizedSite x)))

theorem packed_actual_angular_trace_one_step
    (p : ChartParameters) (X₀ : MovingInput→MovingInput) (f : PackedForwardField)
    (F : Function.Periodic f angularCoverTranslation) (x : TorusCover)
    (H : PackedActualAngularTraceAt p X₀ f x) :
    packedAngularOverlapPair p X₀ f (x+angularCoverTranslation)=packedAngularOverlapPair p X₀ f x := by
  unfold packedAngularOverlapPair
  rw [normalized_site_angular_translation]
  apply actual_physical_pair_same_angular_deck
  · exact Eventually.of_forall (packed_axial_angular_deck f F)
  · exact H.refFixed.mono (fun _ q=>packed_immersion_literal_angular_deck X₀ f F q)
  · exact H.refMoved.mono (fun _ q=>packed_immersion_literal_angular_deck X₀ f F q)
  · exact H.coordinate
  · exact H.fixed
  · exact H.moved
  · exact H.markCompact
  · exact H.markCompactDeck
  · exact H.metricCompact

theorem actual_packed_ring_overlap_same_encoded_rows
    (p : ChartParameters) (X₀ : MovingInput→MovingInput) (f : PackedForwardField)
    (F : Function.Periodic f angularCoverTranslation)
    (D : Set TorusCover) (stable : ∀ y,y+angularCoverTranslation∈D ↔ y∈D)
    (localTrace : ∀ y∈D,PackedActualAngularTraceAt p X₀ f y)
    (x : TorusCover) (k l : Lattice)
    (kIn : x-latticeVector k∈D) (lIn : x-latticeVector l∈D)
    (kactive : ∀ i : Fin 4,i≠3→ |(x-latticeVector k) i| < (1:ℝ)/2)
    (lactive : ∀ i : Fin 4,i≠3→ |(x-latticeVector l) i| < (1:ℝ)/2) :
    encodeHamiltonPhysical (packedAngularOverlapPair p X₀ f (x-latticeVector k)) =
      encodeHamiltonPhysical (packedAngularOverlapPair p X₀ f (x-latticeVector l)) := by
  classical
  let ext : TorusCover→MaterialSmallMatrix×ℝ :=
    fun y=>if y∈D then packedAngularOverlapPair p X₀ f y else 0
  have PER : Function.Periodic ext angularCoverTranslation := by
    intro y
    by_cases H : y∈D
    · have J := (stable y).mpr H
      simpa only [ext,ite_eq_left H,ite_eq_left J] using packed_actual_angular_trace_one_step p X₀ f F y (localTrace y H)
    · have J : y+angularCoverTranslation∉D := fun h=>H ((stable y).mp h)
      simp only [ext,ite_eq_right H,ite_eq_right J]
  have E := angular_only_deck_of_two_lateral_representatives x k l kactive lactive
  have H := (PER.zsmul (k 3-l 3)) (x-latticeVector k)
  rw [←E] at H
  exact congrArg encodeHamiltonPhysical (by simpa only [ext,ite_eq_left kIn,ite_eq_left lIn] using H.symm)

#print axioms packed_actual_angular_trace_one_step
#print axioms actual_packed_ring_overlap_same_encoded_rows

end SAQG.Sections.Gravity.Hamilton09
