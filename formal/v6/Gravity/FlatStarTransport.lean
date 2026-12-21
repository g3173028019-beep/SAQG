import Gravity.FlatDevelopedJet
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Exact developed face transports on the actual four-cell Kuhn star. Unlike
the first-order frame model, these maps act on the 4-D developed cell and
compose exactly. The geometric comparison is only claimed for this explicit
registration; arbitrary stars are not imported by assertion. -/
namespace SAQG.Sections.Gravity.FlatDevelopedJet
open Set Filter AffineStar GeodesicRescaled
open scoped Topology BigOperators
noncomputable section

def cellGradLinear (B : LinearStrain) (c : Bool×Bool) : Coord →ₗ[ℝ] Coord where
  toFun x := ∑ k : Fin 4, x (order c k) •
    (quadMove B (vertex c (k.val+1))-quadMove B (vertex c k.val))
  map_add' x y := by
    simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]

def cellGrad (B : LinearStrain) (c : Bool×Bool) : Coord →L[ℝ] Coord :=
  (cellGradLinear B c).toContinuousLinearMap

def cellMap (B : LinearStrain) (c : Bool×Bool) (a : ℝ) : Coord →L[ℝ] Coord :=
  ContinuousLinearMap.id ℝ Coord + a • cellGrad B c

theorem quadMove_zero (B : LinearStrain) : quadMove B 0 = 0 := by
  unfold quadMove derivedNormal koszul
  simp [d4]
  rfl

theorem cellGrad_vertices (B : LinearStrain) (c : Bool×Bool) (k : Fin 5) :
    cellGrad B c (vertex c k.val) = quadMove B (vertex c k.val) := by
  change (∑ i : Fin 4, vertex c k.val (order c i) •
    (quadMove B (vertex c (i.val+1))-quadMove B (vertex c i.val))) =
    quadMove B (vertex c k.val)
  have h0 : quadMove B (vertex c 0) = 0 := by
    rw [(shared_hinge c).1]
    have he : (![0,0,0,0] : Coord) = 0 := by funext j; fin_cases j <;> rfl
    rw [he,quadMove_zero]
  fin_cases k <;>
    simp [Fin.sum_univ_four,vertex,inv_order,h0]

theorem cellMap_vertices (B : LinearStrain) (c : Bool×Bool) (a : ℝ) (k : Fin 5) :
    cellMap B c a (vertex c k.val) = moved B a (vertex c k.val) := by
  change vertex c k.val+a • cellGrad B c (vertex c k.val)=_
  rw [cellGrad_vertices]
  rfl

def cycleCell (i : Fin 4) : Bool×Bool := ![(false,false),(true,false),(true,true),(false,true)] i

def nextCell (i : Fin 4) : Fin 4 := i+1

def commonRayIndex (i : Fin 4) : Fin 5 := if i=0 ∨ i=2 then 3 else 1

def commonRayPoint (i : Fin 4) : Coord := vertex (cycleCell i) (commonRayIndex i).val

/-- Every registered crossing uses an actual common ray from the existing
Kuhn simplex vertex constructors, not an independently supplied ray. -/
theorem commonRayPoint_shared (i : Fin 4) :
    commonRayPoint i=vertex (cycleCell (nextCell i)) (commonRayIndex i).val := by
  fin_cases i <;> funext j <;> fin_cases j <;> rfl

def cycleRayLabel (i : Fin 4) : Bool×Bool :=
  ![(false,false),(true,true),(false,true),(true,false)] i

/-- Same oriented cycle as in the analytic registration, begun one
crossing later because the loop starts inside the southwest cell. -/
theorem same_registered_ray_cycle :
    [cycleRayLabel 0,cycleRayLabel 1,cycleRayLabel 2,cycleRayLabel 3] =
      actualStar.facets.tail ++ actualStar.facets.take 1 := rfl

theorem cycleRay_matches_actual_ray (i : Fin 4) :
    commonRayPoint i=vertex (rayCell (cycleRayLabel i)) (if (cycleRayLabel i).1 then 1 else 3) := by
  fin_cases i <;> funext j <;> fin_cases j <;> rfl

def sharedFaceTangent (i : Fin 4) (u v w : ℝ) : Coord :=
  u • hU+v • hV+w • commonRayPoint i

theorem cellMaps_match_shared_face (B : LinearStrain) (i : Fin 4) (a u v w : ℝ) :
    cellMap B (cycleCell i) a (sharedFaceTangent i u v w) =
      cellMap B (cycleCell (nextCell i)) a (sharedFaceTangent i u v w) := by
  have hu (c : Bool×Bool) : cellMap B c a hU = moved B a hU := by
    have e : vertex c 2=hU := (shared_hinge c).2.1
    have hh := cellMap_vertices B c a (2:Fin 5)
    change cellMap B c a (vertex c 2) = moved B a (vertex c 2) at hh
    rw [e] at hh
    exact hh
  have hv (c : Bool×Bool) : cellMap B c a hV = moved B a hV := by
    have e : vertex c 4=hV := (shared_hinge c).2.2
    have hh := cellMap_vertices B c a (4:Fin 5)
    change cellMap B c a (vertex c 4) = moved B a (vertex c 4) at hh
    rw [e] at hh
    exact hh
  have hl : cellMap B (cycleCell i) a (commonRayPoint i) = moved B a (commonRayPoint i) :=
    cellMap_vertices B (cycleCell i) a (commonRayIndex i)
  have hr : cellMap B (cycleCell (nextCell i)) a (commonRayPoint i) = moved B a (commonRayPoint i) := by
    rw [commonRayPoint_shared]
    exact cellMap_vertices B (cycleCell (nextCell i)) a (commonRayIndex i)
  unfold sharedFaceTangent
  simp only [map_add,map_smul]
  simp [hu,hv,hl,hr]

theorem cellMap_invertible_near (B : LinearStrain) (c : Bool×Bool) :
    ∀ᶠ a in 𝓝 (0:ℝ), (cellMap B c a).IsInvertible := by
  have hc : Continuous (cellMap B c) := by
    unfold cellMap
    exact continuous_const.add (continuous_id.smul continuous_const)
  have h0 : (cellMap B c 0).IsInvertible := by
    simpa [cellMap] using
      (ContinuousLinearMap.isInvertible_equiv
        (f := ContinuousLinearEquiv.refl ℝ Coord))
  exact hc.continuousAt h0.eventually_nhds

/-- All local affine maps remain in the orientation-preserving component
of the developed coordinate charts near the reference star. -/
theorem cellMap_det_pos_near (B : LinearStrain) (c : Bool×Bool) :
    ∀ᶠ a in 𝓝 (0:ℝ), 0 < (cellMap B c a).det := by
  have hc : Continuous (cellMap B c) := by
    unfold cellMap
    exact continuous_const.add (continuous_id.smul continuous_const)
  have hd : Continuous (fun a => (cellMap B c a).det) :=
    ContinuousLinearMap.continuous_det.comp hc
  have h0 : 0 < (cellMap B c 0).det := by
    rw [show cellMap B c 0 = ContinuousLinearMap.id ℝ Coord by simp [cellMap]]
    change 0 < LinearMap.det (LinearMap.id : Coord →ₗ[ℝ] Coord)
    rw [LinearMap.det_id]
    norm_num
  exact (isOpen_lt continuous_const hd).mem_nhds h0

theorem all_cellMaps_invertible_near (B : LinearStrain) :
    ∀ᶠ a in 𝓝 (0:ℝ), ∀ i : Fin 4, (cellMap B (cycleCell i) a).IsInvertible := by
  have h : ∀ᶠ a in 𝓝 (0:ℝ), ∀ i ∈ (univ : Set (Fin 4)),
      (cellMap B (cycleCell i) a).IsInvertible :=
    (eventually_all_finite (Set.toFinite (univ : Set (Fin 4)))).mpr
      (fun i _ => cellMap_invertible_near B (cycleCell i))
  simpa using h

/-- The local maps of an admissible moved star, with actual invertibility from
the small-scale theorem. -/
structure Developed (B : LinearStrain) (a : ℝ) where
  frame : Fin 4 → Coord ≃L[ℝ] Coord
  frame_eq : ∀ i, (frame i : Coord →L[ℝ] Coord)=cellMap B (cycleCell i) a

theorem locally_developed (B : LinearStrain) :
    ∀ᶠ a in 𝓝 (0:ℝ), Nonempty (Developed B a) := by
  filter_upwards [all_cellMaps_invertible_near B] with a h
  choose e he using h
  exact ⟨⟨e,he⟩⟩

variable {B : LinearStrain} {a : ℝ}

def Developed.metric (S : Developed B a) (i : Fin 4) (x y : Coord) : ℝ :=
  lorentz (S.frame i x) (S.frame i y)

def Developed.transport (S : Developed B a) (i : Fin 4) : Coord ≃L[ℝ] Coord :=
  (S.frame i).trans (S.frame (nextCell i)).symm

theorem Developed.transport_isometry (S : Developed B a) (i : Fin 4) (x y : Coord) :
    S.metric (nextCell i) (S.transport i x) (S.transport i y) = S.metric i x y := by
  simp [Developed.metric,Developed.transport]

/-- All cells use the future cone inherited from the same ambient Lorentz
frame, not independently chosen signs for their normals. -/
def Developed.future (S : Developed B a) (i : Fin 4) (x : Coord) : Prop :=
  0<d4 (S.frame i x) tilt ∧ S.metric i x x<0

theorem Developed.transport_preserves_future (S : Developed B a) (i : Fin 4) (x : Coord) :
    S.future (nextCell i) (S.transport i x) ↔ S.future i x := by
  simp [Developed.future,Developed.metric,Developed.transport]

/-- The exact isometry really fixes the common facet, thanks to the local
maps' proven agreement on its three independent reference displacements. -/
theorem Developed.transport_fixes_facet (S : Developed B a) (i : Fin 4) (u v w : ℝ) :
    S.transport i (sharedFaceTangent i u v w) = sharedFaceTangent i u v w := by
  apply (S.frame (nextCell i)).injective
  have H (j : Fin 4) (x : Coord) : S.frame j x = cellMap B (cycleCell j) a x :=
    congrArg (fun f : Coord →L[ℝ] Coord => f x) (S.frame_eq j)
  change S.frame (nextCell i) ((S.frame (nextCell i)).symm
    (S.frame i (sharedFaceTangent i u v w))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply,H,H]
  exact cellMaps_match_shared_face B i a u v w

theorem Developed.transport_preserves_normal (S : Developed B a) (i : Fin 4) (x : Coord)
    (hn : ∀ u v w, S.metric i x (sharedFaceTangent i u v w)=0) :
    ∀ u v w, S.metric (nextCell i) (S.transport i x) (sharedFaceTangent i u v w)=0 := by
  intro u v w
  rw [← S.transport_fixes_facet i u v w, S.transport_isometry]
  exact hn u v w

theorem Developed.metric_realizes_lengths (S : Developed B a) (i : Fin 4) (j k : Fin 5) :
    S.metric i (vertex (cycleCell i) k.val-vertex (cycleCell i) j.val)
      (vertex (cycleCell i) k.val-vertex (cycleCell i) j.val) =
      movedLength B (vertex (cycleCell i) j.val) (vertex (cycleCell i) k.val) a := by
  unfold Developed.metric movedLength
  rw [map_sub]
  have H (l : Fin 5) : S.frame i (vertex (cycleCell i) l.val) =
      moved B a (vertex (cycleCell i) l.val) :=
    (congrArg (fun f : Coord →L[ℝ] Coord => f (vertex (cycleCell i) l.val))
      (S.frame_eq i)).trans (cellMap_vertices B (cycleCell i) a l)
  rw [H,H]

def Developed.loop (S : Developed B a) (x : Coord) : Coord :=
  S.transport 3 (S.transport 2 (S.transport 1 (S.transport 0 x)))

/-- Exact flat-developed holonomy; this is not a postulated vanishing
of an angular derivative. -/
theorem Developed.loop_identity (S : Developed B a) (x : Coord) : S.loop x=x := by
  unfold Developed.loop Developed.transport
  simp [nextCell]

/-- Rapidities of a normal-plane reading can be evaluated in any chosen
common time/spatial frame. Here the readings are supplied as linear
coordinates on the initial cell and normalized on the tested time axis. -/
def Developed.measuredDefect (S : Developed B a) (n : Coord)
    (time axis : Coord →ₗ[ℝ] ℝ) : ℝ :=
  -(1/2:ℝ)*Real.log ((time (S.loop n)+axis (S.loop n))/
    (time (S.loop n)-axis (S.loop n)))

theorem Developed.measuredDefect_zero (S : Developed B a) (n : Coord)
    (time axis : Coord →ₗ[ℝ] ℝ) (ht : time n=1) (hx : axis n=0) :
    S.measuredDefect n time axis=0 := by
  rw [Developed.measuredDefect,S.loop_identity,ht,hx]
  norm_num

end
end SAQG.Sections.Gravity.FlatDevelopedJet

namespace SAQG.Sections.Gravity.FlatDevelopedJet
open Set Filter AffineStar GeodesicRescaled
open scoped Topology
noncomputable section

theorem developed_cycle_measurement_zero_near (B : LinearStrain) (n : Coord)
    (time axis : Coord →ₗ[ℝ] ℝ) (ht : time n=1) (hx : axis n=0) :
    ∀ᶠ a in 𝓝 (0:ℝ), ∃ S : Developed B a, S.measuredDefect n time axis=0 := by
  filter_upwards [locally_developed B] with a ha
  obtain ⟨S⟩ := ha
  exact ⟨S,S.measuredDefect_zero n time axis ht hx⟩

/-- Compatibility of an intrinsic length-to-angle implementation with the
actual developed chart. This is a statement of branch/interoperability, not
a separate assumption that any derivative annihilates affine strains. -/
def RegistersDevelopedAngle (B : LinearStrain) (D : (StarEdge → ℝ) → ℝ) : Prop :=
  ∀ᶠ a in 𝓝 (0:ℝ), ∃ (S : Developed B a) (n : Coord)
    (time axis : Coord →ₗ[ℝ] ℝ), time n=1 ∧ axis n=0 ∧
      D (registeredMovedLengths B a)=S.measuredDefect n time axis

theorem developed_angle_zero (B : LinearStrain) (D : (StarEdge → ℝ) → ℝ)
    (hreg : RegistersDevelopedAngle B D) :
    ∀ᶠ a in 𝓝 (0:ℝ), D (registeredMovedLengths B a)=0 := by
  filter_upwards [hreg] with a ha
  obtain ⟨S,n,t,x,ht,hx,he⟩ := ha
  exact he.trans (S.measuredDefect_zero n t x ht hx)

/-- The angle linearization on the compatible registered star annihilates
the affine length jet. Its vanishing is proved from the calculated developed
loop plus the matched derivative of the actual edge lengths. -/
theorem affine_annihilation_of_registered_first_jet
    (U : UniformChart (ℝ × StarEdge) Coord) (B : LinearStrain)
    (D : (StarEdge → ℝ) → ℝ) (D' : (StarEdge → ℝ) →L[ℝ] ℝ)
    (Dder : HasFDerivAt D D' (registeredMovedLengths B 0))
    (hreg : RegistersDevelopedAngle B D)
    (hmatch : registeredActualLengths U 0 = registeredMovedLengths B 0 ∧
      HasDerivAt (registeredActualLengths U) (registeredAffineJet B) 0 ∧
      HasDerivAt (registeredMovedLengths B) (registeredAffineJet B) 0) :
    D' (registeredAffineJet B)=0 ∧
      HasDerivAt (fun a => D (registeredActualLengths U a)) 0 0 := by
  have hMove := Dder.comp_hasDerivAt 0 hmatch.2.2
  have hz := (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    (developed_angle_zero B D hreg)
  have out : D' (registeredAffineJet B)=0 := hMove.unique hz
  have hD' : HasFDerivAt D D' (registeredActualLengths U 0) := by
    rw [hmatch.1]
    exact Dder
  have hActual := hD'.comp_hasDerivAt 0 hmatch.2.1
  rw [out] at hActual
  exact ⟨out,hActual⟩

end
end SAQG.Sections.Gravity.FlatDevelopedJet
