import Gravity.ReggePhysicalAdaptiveAssembly
import Gravity.ReggeRegisteredGeodesicArea
import Gravity.ReggeStrictLengthCircuit
import Gravity.GeodesicRescaled
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Sum

/-! The actual short-edge energy, signed intrinsic length circuit, and
Gram area on a fixed physical registration. A uniform third derivative
of the action is charged to the owners' real four-dimensional volume,
without counting the mesh at its maximum scale. Strict branches and
the independent uniform local smooth-history jet estimates are visible. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set MeasureTheory AffineStar SimplexStokes GeodesicRescaled RegisteredHingeArea
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 1100000

variable {Q T E H : ℕ→Type}

structure PhysicalGeodesicHistory (R : PhysicalFiniteRefinement Q T E H) where
  g : ℝ × Coord→EdgeMetric Coord
  Γ : ℝ × Coord→GeodesicBVP.Connection Coord
  metric_symm : ∀ p u v,g p u v=g p v u
  connection_koszul : ∀ t (x u v w : Coord),
    let dg := fderiv ℝ (fun y => g (t,y)) x
    2*g (t,x) (Γ (t,x) u v) w=dg u v w+dg v u w-dg w u v
  edge : ∀ n,Q n→Vtx→Vtx→UniformChart ℝ Coord
  metric : ∀ n S i j,(edge n S i j).g=g
  connection : ∀ n S i j,(edge n S i j).Γ=Γ
  start : ∀ n q i j t,(edge n q i j).origin t=(R.cell n q).S.vertex i
  direction : ∀ n q i j t,(edge n q i j).scale t • (edge n q i j).direction t=
    (R.cell n q).S.vertex j-(R.cell n q).S.vertex i
  pos : ∀ n (h : H n),Fin ((R.registry n).walk h).length→Bool
  orientation_registered : ∀ n h i, let X := (R.registry n).indexedIncidence h
    let d := SignedGramAngle.orientedArea (X i).ray (X (finRotate _ i)).ray
    if pos n h i then 0<d else d<0

variable {R : PhysicalFiniteRefinement Q T E H}

theorem PhysicalGeodesicHistory.edge_has_actual_endpoints (G : PhysicalGeodesicHistory R)
    (n : ℕ) (q : Q n) (i j : Vtx) (u : ℝ) :
    (G.edge n q i j).physicalCurve u 0=(R.cell n q).S.vertex i ∧
      (G.edge n q i j).physicalCurve u 1=(R.cell n q).S.vertex j := by
  have h := (G.edge n q i j).physicalCurve_ends u
  rw [G.start n q i j u,G.direction n q i j u] at h
  exact ⟨h.1,h.2.trans (by abel)⟩

def PhysicalGeodesicHistory.squaredEdges (G : PhysicalGeodesicHistory R) (n : ℕ)
    (q : Q n) (u : ℝ) : EdgeData :=
  fun i j => (G.edge n q i j).physicalEnergy u

/-- Actual BVP energy smoothness, rather than independent smoothness of
an arbitrary array of edge lengths. The origin is a fixed registered vertex. -/
theorem PhysicalGeodesicHistory.squaredEdges_C3 (G : PhysicalGeodesicHistory R)
    (n : ℕ) (q : Q n)
    (hs : ∀ i j,ContDiff ℝ 3 (G.edge n q i j).scale)
    (hd : ∀ i j,ContDiff ℝ 3 (G.edge n q i j).direction)
    (hg : ContDiff ℝ 3 G.g) (hΓ : ContDiff ℝ 3 G.Γ) :
    ContDiff ℝ 3 (G.squaredEdges n q) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  let W := G.edge n q i j
  have ho : ContDiff ℝ 3 W.origin := by
    rw [show W.origin = fun _ => (R.cell n q).S.vertex i from funext (G.start n q i j)]
    exact contDiff_const
  have he : ContDiff ℝ 3 W.normalizedEnergy := W.normalizedEnergy_C3 (hs i j) ho (hd i j)
    (by rw [show W.Γ=G.Γ from G.connection n q i j]; exact hΓ)
    (by rw [show W.g=G.g from G.metric n q i j]; exact hg)
  change ContDiff ℝ 3 W.physicalEnergy
  rw [show W.physicalEnergy=(fun u => (W.scale u)^2*W.normalizedEnergy u) from
    funext W.physicalEnergy_eq_scaled]
  exact ((hs i j).pow 2).mul he

/-- Compatibility of the independently constructed cell BVP branches on
actual shared endpoint pairs. This property is separate from the packing
argument and is not inferred from local energy differentiability. -/
def PhysicalGeodesicHistory.sharedGeodesicEnergies (G : PhysicalGeodesicHistory R) : Prop :=
  ∀ n (q q' : Q n) (i j i' j' : Vtx) (u : ℝ),
    (R.cell n q).S.vertex i=(R.cell n q').S.vertex i' →
    (R.cell n q).S.vertex j=(R.cell n q').S.vertex j' →
    G.squaredEdges n q u i j=G.squaredEdges n q' u i' j'

def PhysicalFiniteRefinement.incidentCell (R : PhysicalFiniteRefinement Q T E H)
    (n : ℕ) (h : H n) (i : Fin ((R.registry n).walk h).length) : Q n :=
  (R.face n).indexedActualAfterCell (R.registry n) h i

theorem PhysicalFiniteRefinement.incidentCell_matches (R : PhysicalFiniteRefinement Q T E H)
    (n : ℕ) (h : H n) (i : Fin ((R.registry n).walk h).length) :
    (R.cell n (R.incidentCell n h i)).S=((R.registry n).indexedIncidence h i).after :=
  (R.face n).indexedActualAfterCell_matches (R.registry n) h i

def PhysicalGeodesicHistory.hingeDefect (G : PhysicalGeodesicHistory R) (n : ℕ) (h : H n)
    (u : ℝ) : ℝ :=
  let D := R.registry n
  let P := physicalAnchor D.A (D.ref h)
  let X := D.indexedIncidence h
  ∑ i : Fin (D.walk h).length,P.actualEdgeWedge (X i).after
    (G.squaredEdges n (R.incidentCell n h i) u) (G.pos n h i) (X i).ray
    (X (finRotate _ i)).ray

def PhysicalGeodesicHistory.hingeSquaredSides (G : PhysicalGeodesicHistory R)
    (n : ℕ) (h : H n) (u : ℝ) : Fin 3→ℝ :=
  let D := R.registry n
  let X := D.indexedIncidence h (D.headIndex h)
  let e := fun i j => G.squaredEdges n (R.incidentCell n h (D.headIndex h)) u (X.afterHingeVertex i) (X.afterHingeVertex j)
  ![e none (some 0),e none (some 1),e (some 0) (some 1)]

def PhysicalGeodesicHistory.hingeArea (G : PhysicalGeodesicHistory R)
    (n : ℕ) (h : H n) (u : ℝ) : ℝ :=
  triangleArea (G.hingeSquaredSides n h u)

def PhysicalGeodesicHistory.hingeNormalizedSides (G : PhysicalGeodesicHistory R)
    (n : ℕ) (h : H n) (u : ℝ) : Fin 3→ℝ :=
  fun i => (((R.registry n).localHingeScale h)^2)⁻¹*G.hingeSquaredSides n h u i

def PhysicalGeodesicHistory.hingeNormalizedArea (G : PhysicalGeodesicHistory R)
    (n : ℕ) (h : H n) (u : ℝ) : ℝ :=
  triangleArea (G.hingeNormalizedSides n h u)

theorem PhysicalGeodesicHistory.hingeArea_eq_scale (G : PhysicalGeodesicHistory R)
    (n : ℕ) (h : H n) (u : ℝ) :
    G.hingeArea n h u=((R.registry n).localHingeScale h)^2*G.hingeNormalizedArea n h u := by
  let a := (R.registry n).localHingeScale h
  have ha : a≠0 := ((R.registry n).localHingeScale_pos h).ne'
  unfold PhysicalGeodesicHistory.hingeArea PhysicalGeodesicHistory.hingeNormalizedArea
  rw [show G.hingeSquaredSides n h u=fun i => a^2*G.hingeNormalizedSides n h u i from by
    funext i
    change _=a^2*((a^2)⁻¹*G.hingeSquaredSides n h u i)
    rw [←mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ ha),one_mul]]
  exact triangleArea_scale a (G.hingeNormalizedSides n h u)

theorem PhysicalGeodesicHistory.hingeArea_jet_of_normalized (G : PhysicalGeodesicHistory R)
    (n : ℕ) (h : H n) (t A : ℝ) (j : ℕ)
    (hA : |iteratedDeriv j (G.hingeNormalizedArea n h) t|≤A) :
    |iteratedDeriv j (G.hingeArea n h) t|≤A*((R.registry n).localHingeScale h)^2 := by
  let a := (R.registry n).localHingeScale h
  have he : G.hingeArea n h=(a^2*G.hingeNormalizedArea n h ·) :=
    funext (G.hingeArea_eq_scale n h)
  rw [he,iteratedDeriv_const_mul_field,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left hA (sq_nonneg a)).trans_eq (mul_comm _ _)

def PhysicalGeodesicHistory.sampledAction [∀ n,Fintype (H n)]
    (G : PhysicalGeodesicHistory R) (φ : Coord→ℝ) (z : ∀ n,H n→Ref 2)
    (n : ℕ) (u : ℝ) : ℝ :=
  ∑ h : H n, 2*φ (R.hingeSample z n h)*G.hingeArea n h u*G.hingeDefect n h u

theorem PhysicalGeodesicHistory.hingeDefect_C3At (G : PhysicalGeodesicHistory R)
    (n : ℕ) (h : H n) (u : ℝ)
    (hs : ∀ q,ContDiffAt ℝ 3 (G.squaredEdges n q) u)
    (hStrict : ∀ i, let D := R.registry n; let P := physicalAnchor D.A (D.ref h)
      let X := D.indexedIncidence h
      G.squaredEdges n (R.incidentCell n h i) u∈P.strictEdgeWedge (X i).after (X i).ray (X (finRotate _ i)).ray) :
    ContDiffAt ℝ 3 (G.hingeDefect n h) u := by
  unfold PhysicalGeodesicHistory.hingeDefect
  dsimp only
  apply ContDiffAt.sum
  intro i _
  let X := (R.registry n).indexedIncidence h
  exact ((physicalAnchor (R.registry n).A ((R.registry n).ref h)).actualEdgeWedge_smoothAt
    (X i).after (G.pos n h i) (X i).ray (X (finRotate _ i)).ray
    (G.squaredEdges n (R.incidentCell n h i) u) 3 (hStrict i)).comp u (hs (R.incidentCell n h i))

theorem PhysicalGeodesicHistory.hingeArea_C3At (G : PhysicalGeodesicHistory R)
    (n : ℕ) (h : H n) (u : ℝ)
    (hs : ∀ q,ContDiffAt ℝ 3 (G.squaredEdges n q) u)
    (hStrict : 0<gramDet (G.hingeSquaredSides n h u)) :
    ContDiffAt ℝ 3 (G.hingeArea n h) u := by
  let D := R.registry n
  let X := D.indexedIncidence h (D.headIndex h)
  let q := R.incidentCell n h (D.headIndex h)
  have hE (i j : Vtx) : ContDiffAt ℝ 3 (fun s => G.squaredEdges n q s i j) u :=
    ((contDiff_apply ℝ (fun _ : Vtx => ℝ) j).comp
      (contDiff_apply ℝ (fun _ : Vtx => Vtx→ℝ) i)).contDiffAt.comp u (hs q)
  let e : Option (Fin 2)→Option (Fin 2)→ℝ→ℝ :=
    fun i j s => G.squaredEdges n q s (X.afterHingeVertex i) (X.afterHingeVertex j)
  have ha : ContDiffAt ℝ 3 (e none (some 0)) u := hE _ _
  have hb : ContDiffAt ℝ 3 (e none (some 1)) u := hE _ _
  have hc : ContDiffAt ℝ 3 (e (some 0) (some 1)) u := hE _ _
  have hh : ContDiffAt ℝ 3 (fun s => gramDet (G.hingeSquaredSides n h s)) u :=
    (ha.mul hb).sub (((ha.add hb).sub hc).div_const 2 |>.pow 2)
  exact (hh.sqrt hStrict.ne').div_const 2

private theorem third_mul_local (f g : ℝ→ℝ) (t A B : ℝ)
    (hf : ContDiffAt ℝ 3 f t) (hg : ContDiffAt ℝ 3 g t) (hA : 0≤A)
    (bf : ∀ j≤(3:ℕ),|iteratedDeriv j f t|≤A)
    (bg : ∀ j≤(3:ℕ),|iteratedDeriv j g t|≤B) :
    |iteratedDeriv 3 (fun s => f s*g s) t|≤8*(A*B) := by
  rw [iteratedDeriv_fun_mul hf hg]
  calc
    _≤∑ j∈Finset.range 4,|((3:ℕ).choose j : ℝ)*iteratedDeriv j f t*
      iteratedDeriv (3-j) g t| := Finset.abs_sum_le_sum_abs _ _
    _≤∑ j∈Finset.range 4,(((3:ℕ).choose j : ℝ)*(A*B)) := by
      apply Finset.sum_le_sum
      intro j hj
      have hJ : j≤3 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤((3:ℕ).choose j : ℝ)),mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (bf j hJ) (bg (3-j) (Nat.sub_le 3 j)) (abs_nonneg _) hA) (by positivity)
    _=_ := by rw [←Finset.sum_mul,←Nat.cast_sum,Nat.sum_range_choose]; norm_num

/-- Both action factors are actual (same-edge) geodesic quantities of the
fixed physical registry. Each local O(a_h²) jet enters the quartic
volume sum; no max-scale count or limit is a premise. -/
theorem physical_geodesic_adaptive_third
    [∀ n,Fintype (Q n)] [∀ n,Fintype (H n)] [∀ n,DecidableEq (Q n)]
    (G : PhysicalGeodesicHistory R) (φ : Coord→ℝ) (z : ∀ n,H n→Ref 2)
    (r C F A B : ℝ) (hC : 0≤C) (hF : 0≤F) (hA : 0≤A) (hB : 0≤B)
    (a : ℕ→ℝ) (ha : ∀ n,0≤a n) (hs : ∀ n q,(R.cell n q).S.h≤a n)
    (shape : ∀ n q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ] Coord)‖≤C)
    (U : Set Coord) (hU : IsCompact U) (scope : ∀ n,R.domain n⊆U)
    (hφ : ∀ n h,|φ (R.hingeSample z n h)|≤F)
    (smoothArea : ∀ n h t,|t|≤r→ContDiffAt ℝ 3 (G.hingeArea n h) t)
    (smoothAngle : ∀ n h t,|t|≤r→ContDiffAt ℝ 3 (G.hingeDefect n h) t)
    (areaJet : ∀ n h t,|t|≤r→∀ j≤(3:ℕ),
      |iteratedDeriv j (G.hingeArea n h) t|≤A*((R.registry n).localHingeScale h)^2)
    (angleJet : ∀ n h t,|t|≤r→∀ j≤(3:ℕ),
      |iteratedDeriv j (G.hingeDefect n h) t|≤B*((R.registry n).localHingeScale h)^2) :
    ∀ n t,|t|≤r→ContDiffAt ℝ 3 (G.sampledAction φ z n) t ∧
      |iteratedDeriv 3 (G.sampledAction φ z n) t|≤
        16*(F*A*B)*(physicalAdaptiveCountConstant C*(volume : Measure Coord).real U) := by
  intro n t ht
  let w (h : H n) := 2*φ (R.hingeSample z n h)
  let f (h : H n) (u : ℝ) := w h*G.hingeArea n h u*G.hingeDefect n h u
  let c := 16*(F*A*B)
  have hc : 0≤c := by unfold c; positivity
  have hsm (h : H n) : ContDiffAt ℝ 3 (f h) t :=
    (contDiffAt_const.mul (smoothArea n h t ht)).mul (smoothAngle n h t ht)
  change ContDiffAt ℝ 3 (fun u => ∑ h : H n,f h u) t ∧
    |iteratedDeriv 3 (fun u => ∑ h : H n,f h u) t|≤_
  refine ⟨ContDiffAt.sum (fun h _ => hsm h),?_⟩
  rw [iteratedDeriv_fun_sum (I:=Finset.univ) (fun h _ => hsm h)]
  have hbound (h : H n) : |iteratedDeriv 3 (f h) t|≤c*((R.registry n).localHingeScale h)^4 := by
    let s := (R.registry n).localHingeScale h
    let J := fun u => G.hingeArea n h u*G.hingeDefect n h u
    have hJ := third_mul_local (G.hingeArea n h) (G.hingeDefect n h) t (A*s^2) (B*s^2)
      (smoothArea n h t ht) (smoothAngle n h t ht) (by positivity)
      (areaJet n h t ht) (angleJet n h t ht)
    have hw : |w h|≤2*F := by
      unfold w
      rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      exact mul_le_mul_of_nonneg_left (hφ n h) (by norm_num)
    have he : f h=(w h * J ·) := by funext u; simp only [f,J,mul_assoc]
    rw [he,iteratedDeriv_const_mul_field,abs_mul]
    calc
      _≤(2*F)*(8*((A*s^2)*(B*s^2))) :=
        mul_le_mul hw hJ (abs_nonneg _) (by positivity)
      _=_ := by unfold c s; ring
  have h4 := (physical_registered_adaptive_four_five (R.registry n) (R.face n)
    (R.interiors_disjoint n) (a n) C (ha n) hC (hs n) (shape n)).1
  have hV : (volume : Measure Coord).real (R.domain n)≤(volume : Measure Coord).real U :=
    measureReal_mono (scope n) hU.measure_lt_top.ne
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _≤∑ h : H n,c*((R.registry n).localHingeScale h)^4 :=
      Finset.sum_le_sum (fun h _ => hbound h)
    _=c*(∑ h : H n,((R.registry n).localHingeScale h)^4) := by rw [Finset.mul_sum]
    _≤_ := mul_le_mul_of_nonneg_left
      (h4.trans (mul_le_mul_of_nonneg_left hV (physicalAdaptiveCountConstant_nonneg C))) hc

/-- A direct analytic adapter: strict physical Gram branches and smooth
short-BVP controls give the actual regularity. The remaining estimates
are the compact normalized area jets and the genuinely quadratic
angle jets, in the same fixed-partition registered history. -/
theorem physical_geodesic_adaptive_third_of_actual_controls
    [∀ n,Fintype (Q n)] [∀ n,Fintype (H n)] [∀ n,DecidableEq (Q n)]
    (G : PhysicalGeodesicHistory R) (φ : Coord→ℝ) (z : ∀ n,H n→Ref 2)
    (r C F A B : ℝ) (hC : 0≤C) (hF : 0≤F) (hA : 0≤A) (hB : 0≤B)
    (a : ℕ→ℝ) (ha : ∀ n,0≤a n) (hs : ∀ n q,(R.cell n q).S.h≤a n)
    (shape : ∀ n q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ] Coord)‖≤C)
    (U : Set Coord) (hU : IsCompact U) (scope : ∀ n,R.domain n⊆U)
    (hφ : ∀ n h,|φ (R.hingeSample z n h)|≤F)
    (scale : ∀ n q i j,ContDiff ℝ 3 (G.edge n q i j).scale)
    (dir : ∀ n q i j,ContDiff ℝ 3 (G.edge n q i j).direction)
    (metric : ContDiff ℝ 3 G.g) (connection : ContDiff ℝ 3 G.Γ)
    (strictArea : ∀ n h t,|t|≤r→0<gramDet (G.hingeSquaredSides n h t))
    (strictAngle : ∀ n h t,|t|≤r→∀ i,
      let D := R.registry n; let P := physicalAnchor D.A (D.ref h)
      let X := D.indexedIncidence h
      G.squaredEdges n (R.incidentCell n h i) t∈
        P.strictEdgeWedge (X i).after (X i).ray (X (finRotate _ i)).ray)
    (normalizedAreaJet : ∀ n h t,|t|≤r→∀ j≤(3:ℕ),|iteratedDeriv j (G.hingeNormalizedArea n h) t|≤A)
    (angleJet : ∀ n h t,|t|≤r→∀ j≤(3:ℕ),
      |iteratedDeriv j (G.hingeDefect n h) t|≤B*((R.registry n).localHingeScale h)^2) :
    ∀ n t,|t|≤r→ContDiffAt ℝ 3 (G.sampledAction φ z n) t ∧
      |iteratedDeriv 3 (G.sampledAction φ z n) t|≤
        16*(F*A*B)*(physicalAdaptiveCountConstant C*(volume : Measure Coord).real U) := by
  have hsm (n : ℕ) (t : ℝ) (q : Q n) : ContDiffAt ℝ 3 (G.squaredEdges n q) t :=
    (G.squaredEdges_C3 n q (scale n q) (dir n q) metric connection).contDiffAt
  exact physical_geodesic_adaptive_third G φ z r C F A B hC hF hA hB a ha hs shape U hU scope hφ
    (fun n h t ht => G.hingeArea_C3At n h t (hsm n t) (strictArea n h t ht))
    (fun n h t ht => G.hingeDefect_C3At n h t (hsm n t) (strictAngle n h t ht))
    (fun n h t ht j hj => G.hingeArea_jet_of_normalized n h t A j (normalizedAreaJet n h t ht j hj))
    angleJet

#print axioms PhysicalGeodesicHistory.squaredEdges_C3
#print axioms PhysicalGeodesicHistory.hingeArea_eq_scale
#print axioms physical_geodesic_adaptive_third
#print axioms physical_geodesic_adaptive_third_of_actual_controls

end
end SAQG.Sections.Gravity.ReggeInterpolation
