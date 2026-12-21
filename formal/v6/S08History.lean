import S08Full

/-! Realization of the actual short-edge geodesic history on a genuine
tail. All edges use the same smooth time extension, which is the identity
on the prescribed observation interval. Coarse cells impose no BVP. -/
open Filter Set MeasureTheory Metric
open scoped Topology ContDiff BigOperators
namespace SAQG.Sections.Gravity.ReggeInterpolation
open AffineStar SimplexStokes GeodesicRescaled GeodesicBVP RegisteredHingeArea
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 850

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

def restrictEdgeChart {P : Type} (U : UniformChart P Coord) (p : ℝ→P) :
    UniformChart ℝ Coord where
  scale t := U.scale (p t)
  origin t := U.origin (p t)
  direction t := U.direction (p t)
  g q := U.g (p q.1,q.2)
  Γ q := U.Γ (p q.1,q.2)
  Γ_cont t := U.Γ_cont (p t)
  A := U.A
  R := U.R
  b := U.b
  K := U.K
  L := U.L
  A_nonneg := U.A_nonneg
  R_nonneg := U.R_nonneg
  b_nonneg := U.b_nonneg
  K_nonneg := U.K_nonneg
  L_nonneg := U.L_nonneg
  direction_bound t := U.direction_bound (p t)
  scale_bound t := U.scale_bound (p t)
  coefficient_bound t := U.coefficient_bound (p t)
  coefficient_lip t := U.coefficient_lip (p t)
  strictly_into_ball := U.strictly_into_ball
  contract := U.contract

def NativeSignedMesh (R : PhysicalFiniteRefinement Q T E H) : Prop :=
  ∀ n h i, let X := (R.registry n).indexedIncidence h
    SignedGramAngle.orientedArea (X i).ray (X (finRotate _ i)).ray ≠ 0

def NativeKoszul (g : ℝ×Coord→EdgeMetric Coord) (Γ : ℝ×Coord→Connection Coord) : Prop :=
  ∀ t (x u v w : Coord),let dg := fderiv ℝ (fun y=>g (t,y)) x
    2*g (t,x) (Γ (t,x) u v) w=dg u v w+dg v u w-dg w u v

theorem native_realize_on_mesh
    (signed : NativeSignedMesh R)
    (g : ℝ×Coord→EdgeMetric Coord) (Γ : ℝ×Coord→Connection Coord)
    (sym : ∀ p,SymEdge (g p)) (law : NativeKoszul g Γ)
    (T₀ D : ℝ) (W : ActualCommonPrimitiveChart Γ g T₀ D 1 1)
    (clip : ℝ→ℝ) (clipBound : ∀ t,|clip t|≤T₀)
    (small : ∀ n q,(R.cell n q).S.h≤W.δ)
    (bound : ∀ n q i,‖(R.cell n q).S.vertex i‖≤D) :
    ∃ G : PhysicalGeodesicHistory R,
      G.g=(fun p=>g (clip p.1,p.2)) ∧ G.Γ=(fun p=>Γ (clip p.1,p.2)) := by
  classical
  let p (n : ℕ) (q : Q n) (i j : Vtx) (t : ℝ) : CommonBVPParameter Coord :=
    let S := (R.cell n q).S
    (S.h,((S.vertex i,0,normalizedHingeEdgeVector S S.h i j),clip t))
  have register (n : ℕ) (q : Q n) (i j : Vtx) (t : ℝ) :
      let S := (R.cell n q).S
      W.U.scale (p n q i j t)=S.h ∧ W.U.origin (p n q i j t)=S.vertex i ∧
      W.U.scale (p n q i j t) • W.U.direction (p n q i j t)=S.vertex j-S.vertex i ∧
      (∀ x,W.U.g (p n q i j t,x)=g (clip t,x)) ∧
      (∀ x,W.U.Γ (p n q i j t,x)=Γ (clip t,x)) := by
    intro S
    have pos : 0<S.h := (R.cell n q).size_pos
    let d := normalizedHingeEdgeVector S S.h i j
    have d1 : ‖d‖≤1 :=
      (actual_normalized_incidence_control_bounds S S.h pos le_rfl (S.vertex i)
        (subset_convexHull ℝ _ (mem_range_self i)) i j).2
    obtain ⟨s,o,e,conn,met⟩ := W.register S.h (S.vertex i) 0 d (clip t)
      (by rw [abs_of_pos pos]; exact small n q) (bound n q i) (by simp) d1 (clipBound t)
    refine ⟨s,?_,?_,met,conn⟩
    · exact o.trans (by rw [smul_zero,add_zero])
    · rw [show W.U.scale (p n q i j t)=S.h from s,show W.U.direction (p n q i j t)=d from e]
      unfold d normalizedHingeEdgeVector
      rw [smul_smul,mul_inv_cancel₀ pos.ne',one_smul]
  let sign (n : ℕ) (h : H n) (i : Fin ((R.registry n).walk h).length) :=
    let X := (R.registry n).indexedIncidence h
    decide (0<SignedGramAngle.orientedArea (X i).ray (X (finRotate _ i)).ray)
  let G : PhysicalGeodesicHistory R :=
    { g:=fun p=>g (clip p.1,p.2)
      Γ:=fun p=>Γ (clip p.1,p.2)
      metric_symm:=fun p=>sym (clip p.1,p.2)
      connection_koszul:=fun t=>law (clip t)
      edge:=fun n q i j=>restrictEdgeChart W.U (p n q i j)
      metric:=fun n q i j=>funext fun u=>(register n q i j u.1).2.2.2.1 u.2
      connection:=fun n q i j=>funext fun u=>(register n q i j u.1).2.2.2.2 u.2
      start:=fun n q i j t=>(register n q i j t).2.1
      direction:=fun n q i j t=>(register n q i j t).2.2.1
      pos:=sign
      orientation_registered:=by
        intro n h i X d
        change if decide (0<d) then 0<d else d<0
        by_cases hd : 0<d
        · simp [hd]
        · have lt : d<0 := lt_of_le_of_ne (le_of_not_gt hd) (signed n h i)
          simp [hd,lt] }
  exact ⟨G,rfl,rfl⟩

/-- Read actual geometry from a metric and its native connection alone.
The nonzero orientation is a property of the input mesh. -/
theorem native_fine_tail_history
    (signed : NativeSignedMesh R)
    (g : ℝ×Coord→EdgeMetric Coord) (Γ : ℝ×Coord→Connection Coord)
    (sym : ∀ p,SymEdge (g p)) (law : NativeKoszul g Γ)
    (g6 : ContDiff ℝ 6 g) (nd : ∀ p,(frozenCovectorMatrix (g p)).det≠0)
    (U : Set Coord) (hU : IsCompact U) (scope : ∀ n,R.domain n⊆U)
    (a : ℕ→ℝ) (vanish : Tendsto a atTop (𝓝 0)) (hs : ∀ n q,(R.cell n q).S.h≤a n)
    (r : ℝ) (rp : 0<r) :
    ∃ k : ℕ, ∃ G : PhysicalGeodesicHistory (R.actualTail k),
      ContDiff ℝ 6 G.g ∧ (∀ p,(frozenCovectorMatrix (G.g p)).det≠0) ∧
      (∀ t,|t|≤r→∀ x,G.g (t,x)=g (t,x) ∧ G.Γ (t,x)=Γ (t,x)) := by
  have Γ5 := actual_physical_Koszul_connection_C5 g Γ g6 nd law
  obtain ⟨M,hM⟩ := hU.bddAbove_image (continuousOn_id (s:=U)).norm
  let D := max M 0
  obtain ⟨W⟩ := original_common_primitive_BVP_chart Γ g Γ5 (g6.of_le (by decide)) sym
    (r+1) D 1 1 (by linarith) (le_max_right _ _) zero_le_one zero_le_one
  obtain ⟨clip,cd,cb,ci⟩ := actual_smooth_ball_clip (X:=ℝ) r (r+1) (by linarith) (by linarith)
  have b (t : ℝ) : |clip t|≤r+1 := by simpa only [Real.norm_eq_abs] using cb t
  obtain ⟨k,hk⟩ := eventually_atTop.1 (vanish.eventually (gt_mem_nhds W.positive))
  have tiny (n : ℕ) (q : Q (n+k)) : (R.cell (n+k) q).S.h≤W.δ :=
    (hs (n+k) q).trans (show a (n+k)<W.δ from hk (n+k) (Nat.le_add_left k n)).le
  have bound (n : ℕ) (q : Q (n+k)) (i : Vtx) : ‖(R.cell (n+k) q).S.vertex i‖≤D := by
    have inside : (R.cell (n+k) q).S.vertex i∈(R.cell (n+k) q).S.physicalSimplex := by
      rw [AffineCell.physicalSimplex_eq_registeredHull]
      exact subset_convexHull ℝ _ (mem_range_self i)
    exact (hM (mem_image_of_mem _ (scope _ (mem_iUnion.mpr ⟨q,inside⟩)))).trans (le_max_left _ _)
  obtain ⟨G,mg,mgamma⟩ := native_realize_on_mesh (R:=R.actualTail k)
    (fun n=>signed (n+k)) g Γ sym law (r+1) D W clip b tiny bound
  refine ⟨k,G,?_,?_,?_⟩
  · rw [mg]
    exact g6.comp (((cd.of_le (by simp : (6:ℕ∞ω)≤∞)).comp contDiff_fst).prodMk contDiff_snd)
  · rw [mg]
    intro p
    exact nd _
  · intro t ht x
    have h : clip t=t := ci t (by simpa only [Real.norm_eq_abs] using ht)
    simp only [mg,mgamma,h,and_self]

#print axioms native_realize_on_mesh
#print axioms native_fine_tail_history
end
end SAQG.Sections.Gravity.ReggeInterpolation
