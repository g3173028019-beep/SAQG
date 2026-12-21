import Causal.MiddleNormalCoordinateBridge

/-! Ambient projected grammar and the exact four-turn law deduced
from the primitive signed Lorentz chart and relative 4-volumes. -/
namespace SAQG.Causal.FacetTransport
open Matrix Filter
open scoped Matrix Topology BigOperators
noncomputable section
set_option maxHeartbeats 245000

private theorem middle_square_apex_is_ambient (p : TentVertex→FlatWardVector) (a i j : TentVertex) :
    apexGram (fun u v => flatWardSquaredEdge (p u) (p v)) a i j =
      middleMetricLinear (p i-p a) (p j-p a) := by
  let G := middleMetricLinear
  change (G (p a-p i) (p a-p i)+G (p a-p j) (p a-p j)-G (p i-p j) (p i-p j))/2 =
    G (p i-p a) (p j-p a)
  simp only [map_sub,LinearMap.sub_apply]
  rw [middle_metric_symm (p a) (p i),middle_metric_symm (p a) (p j),
    middle_metric_symm (p i) (p j)]
  ring

theorem middle_exterior_tangent_is_ambient (p : TentVertex→FlatWardVector) (h : RegisteredOpenHinge) :
    registeredExteriorTangentDetOf (fun u v => flatWardSquaredEdge (p u) (p v)) h =
      middleTangentGram (p (.shell h.edge.first)-p h.base) (p (.shell h.edge.second)-p h.base) := by
  change hingeGramDet (apexGram (fun i j => flatWardSquaredEdge (p i) (p j)) h.base)
      (.shell h.edge.first) (.shell h.edge.second) = _
  simp only [hingeGramDet,middleTangentGram,middle_square_apex_is_ambient]

theorem middle_exterior_projection_is_ambient (p : TentVertex→FlatWardVector)
    (h : RegisteredOpenHinge) (r s : TentVertex) :
    registeredExteriorGramOf (fun u v => flatWardSquaredEdge (p u) (p v)) h r s =
      middleProjectedGram (p (.shell h.edge.first)-p h.base) (p (.shell h.edge.second)-p h.base)
        (p r-p h.base) (p s-p h.base) := by
  change coneProjection (apexGram (fun i j => flatWardSquaredEdge (p i) (p j)) h.base)
      (.shell h.edge.first) (.shell h.edge.second) r s = _
  rw [middle_projected_gram_formula]
  simp only [coneProjection,hingeGramDet,middleTangentGram,middle_square_apex_is_ambient]

theorem ward_metric_continuous {u v : ℝ→FlatWardVector}
    (U : Continuous u) (V : Continuous v) : Continuous (fun t => middleMetricLinear (u t) (v t)) := by
  change Continuous (fun t => referenceMetric (u t) (v t))
  unfold referenceMetric obliqueEuclidean referenceTiltForm
  fun_prop

theorem middle_tangent_continuous {a b : ℝ→FlatWardVector}
    (A : Continuous a) (B : Continuous b) : Continuous (fun t => middleTangentGram (a t) (b t)) := by
  unfold middleTangentGram
  have AA := ward_metric_continuous A A
  have BB := ward_metric_continuous B B
  have AB := ward_metric_continuous A B
  fun_prop

theorem middle_proj_continuousAt {a b r s : ℝ→FlatWardVector} {t : ℝ}
    (A : Continuous a) (B : Continuous b) (R : Continuous r) (S : Continuous s)
    (T : middleTangentGram (a t) (b t)≠0) :
    ContinuousAt (fun t => middleProjectedGram (a t) (b t) (r t) (s t)) t := by
  simp only [middle_projected_gram_formula]
  have rs := ward_metric_continuous R S
  have bb := ward_metric_continuous B B
  have ab := ward_metric_continuous A B
  have aa := ward_metric_continuous A A
  have ra := ward_metric_continuous R A
  have rb := ward_metric_continuous R B
  have as' := ward_metric_continuous A S
  have bs := ward_metric_continuous B S
  have N : Continuous (fun t => middleMetricLinear (b t) (b t)*
      middleMetricLinear (r t) (a t)*middleMetricLinear (a t) (s t)-
      middleMetricLinear (a t) (b t)*(middleMetricLinear (r t) (a t)*middleMetricLinear (b t) (s t)+
        middleMetricLinear (r t) (b t)*middleMetricLinear (a t) (s t))+
      middleMetricLinear (a t) (a t)*middleMetricLinear (r t) (b t)*middleMetricLinear (b t) (s t)) := by fun_prop
  exact rs.continuousAt.sub (N.continuousAt.div (middle_tangent_continuous A B).continuousAt T)

def middleAmbientTurn (a b r s : FlatWardVector) : ℝ :=
  let P := middleProjectedGram a b
  canonicalGramTurn (P r r) (P s s) (P r s)

private theorem orientation_scaled_negative {k R d q : ℝ} (K : 0<k^2) (P : 0<R)
    (S : 0<k*d) (E : q*k^2= -R*(k*d)) : q<0 :=
  neg_of_mul_neg_left (E.symm ▸ mul_neg_of_neg_of_pos (neg_lt_zero.mpr P) S) K.le

private theorem orientation_scaled_positive {k R d q : ℝ} (K : 0<k^2) (P : 0<R)
    (S : k*d<0) (E : q*k^2= -R*(k*d)) : 0<q :=
  (mul_pos_iff_of_pos_right K).1 (E.symm ▸ mul_pos_of_neg_of_neg (neg_lt_zero.mpr P) S)

private def measuredTurnOf {A : Type*} (P : A→A→ℝ) (r s : A) : ℝ :=
  canonicalGramTurn (P r r) (P s s) (P r s)

private theorem four_turns_with_matrix_readback {A : Type*} (P D : A→A→ℝ) (N : A→ℝ×ℝ)
    (x y u v : A) (k R : ℝ) (K0 : k≠0) (R0 : 0<R)
    (X : 0<P x x) (Y : 0<P y y) (U : 0<P u u) (V : 0<P v v)
    (DX : D x u=k) (DV : k*D x v<0) (DY : k*D y u<0) (DZ : 0<k*D y v)
    (H : ∀ r s, orientedDet (N r) (N s)*k^2=(-R)*(k*D r s))
    (M : ∀ r s, lorentzDot (N r) (N s)=P r s) :
    measuredTurnOf P x u+measuredTurnOf P x v+
      (measuredTurnOf P y u+measuredTurnOf P y v)=0 := by
  have K2 : 0<k^2 := sq_pos_of_ne_zero K0
  have S : 0<k*D x u := by rw [DX,← pow_two]; exact K2
  have H₁ : orientedDet (N x) (N u)<0 := orientation_scaled_negative K2 R0 S (H x u)
  have H₂ : 0<orientedDet (N x) (N v) := orientation_scaled_positive K2 R0 DV (H x v)
  have H₃ : 0<orientedDet (N y) (N u) := orientation_scaled_positive K2 R0 DY (H y u)
  have H₄ : orientedDet (N y) (N v)<0 := orientation_scaled_negative K2 R0 DZ (H y v)
  have E := primitive_four_wedge_boundary_cancellation (N x) (N y) (N u) (N v)
    ((M x x).symm ▸ X) ((M y y).symm ▸ Y) ((M u u).symm ▸ U) ((M v v).symm ▸ V) H₁ H₂ H₃ H₄
  simpa only [primitiveCanonicalTurn,M,measuredTurnOf] using E

set_option maxHeartbeats 320000 in
theorem ambient_middle_four_turns_cancel (a b x y u v : FlatWardVector)
    (T : middleTangentGram a b ≠ 0)
    (X : 0<middleProjectedGram a b x x) (Y : 0<middleProjectedGram a b y y)
    (U : 0<middleProjectedGram a b u u) (V : 0<middleProjectedGram a b v v)
    (G : 0<middleProjectedGap a b x u)
    (XU_XV : (middleAmbientFrame a b x u).det*(middleAmbientFrame a b x v).det<0)
    (XU_YU : (middleAmbientFrame a b x u).det*(middleAmbientFrame a b y u).det<0)
    (XU_YV : 0<(middleAmbientFrame a b x u).det*(middleAmbientFrame a b y v).det) :
    middleAmbientTurn a b x u+middleAmbientTurn a b x v+
      (middleAmbientTurn a b y u+middleAmbientTurn a b y v)=0 := by
  let D : FlatWardVector→FlatWardVector→ℝ := fun r s => (middleAmbientFrame a b r s).det
  let k := D x u
  let R := √(middleProjectedGap a b x u)
  let N := middleNormalCoords a b x u
  have DV : k*D x v<0 := XU_XV
  have DY : k*D y u<0 := XU_YU
  have DZ : 0<k*D y v := XU_YV
  have K0 : k≠0 := by
    intro H
    simp only [H,zero_mul,lt_irrefl] at DV
  have R0 : 0<R := Real.sqrt_pos.2 G
  have E (r s : FlatWardVector) : orientedDet (N r) (N s)*k^2 = -R*(k*D r s) := by
    have H : orientedDet (N r) (N s)*k= -R*D r s :=
      middle_normal_coords_oriented_det a b x u r s K0 X
    calc
      _ = (orientedDet (N r) (N s)*k)*k := by rw [pow_two k,mul_assoc]
      _ = (-R*D r s)*k := congrArg (·*k) H
      _ = _ := by ac_rfl
  have J (r s : FlatWardVector) : lorentzDot (N r) (N s)=middleProjectedGram a b r s :=
    middle_normal_coords_metric a b x u r s K0 T X G
  have L := four_turns_with_matrix_readback (fun r s => middleProjectedGram a b r s)
    D N x y u v k R K0 R0 X Y U V rfl DV DY DZ E J
  simpa only [measuredTurnOf,middleAmbientTurn] using L

def middleFlatRegisteredLocalTurn (sq : TentVertex→TentVertex→ℝ)
    (h : RegisteredOpenHinge) (s : Bool×Fin 3) : ℝ :=
  canonicalGramTurn (registeredExteriorGramOf sq h h.ray0 h.ray0)
    (registeredExteriorGramOf sq h (h.ray1 s) (h.ray1 s))
    (registeredExteriorGramOf sq h h.ray0 (h.ray1 s))

def middleFlatRegisteredTurn (sq : TentVertex→TentVertex→ℝ)
    (anchor : RegisteredOpenHinge→ℝ) (h : RegisteredOpenHinge) : ℝ :=
  anchor h+∑ s ∈ hingeCells h.hinge, middleFlatRegisteredLocalTurn sq h s

theorem middle_flat_local_turn_ambient (p : TentVertex→FlatWardVector)
    (h : RegisteredOpenHinge) (s : Bool×Fin 3) :
    middleFlatRegisteredLocalTurn (fun i j => flatWardSquaredEdge (p i) (p j)) h s =
      middleAmbientTurn (p (.shell h.edge.first)-p h.base) (p (.shell h.edge.second)-p h.base)
        (p h.ray0-p h.base) (p (h.ray1 s)-p h.base) := by
  unfold middleFlatRegisteredLocalTurn middleAmbientTurn
  simp only [middle_exterior_projection_is_ambient]

#print axioms middle_exterior_projection_is_ambient
#print axioms ambient_middle_four_turns_cancel
end
end SAQG.Causal.FacetTransport
