import Gravity.Section08ActualPartialRestFrameBounds

/-! The actual retained loaded wedge uses the reference incidence of the
same original closed star. Its tested rest frame and all transition
normals/conormals use the already derived actual lower-face margin. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set AffineStar SimplexStokes
noncomputable section
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 660

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H} {n : ℕ}
variable {keep : Q n→Prop} {Ξ : Coord→Coord}

theorem ActualOrientedLocalMesh.actual_rest_population_from_retained_lower_margins
    (P : ActualOrientedLocalMesh R n keep Ξ) (h : H n) (w : OriginalFullStarRetained R n keep h)
    (a C μ : ℝ) (ha : 0<a) (hC : 0<C) (hμ : 0<μ)
    (coercive : ∀ q j v,μ*(P.cellPath q 1).S.h^2*‖v‖^2≤
      lorentz (((P.cellPath q 1).S.boundaryProperParam j).tangent v) (((P.cellPath q 1).S.boundaryProperParam j).tangent v))
    (sz : ∀ i,(P.rechartedIncidence h w i).after.h≤a)
    (ratio : ∀ i,a≤C*(P.rechartedIncidence h w i).after.h) :
    let F := P.rechartedPlane h w
    let m := μ/(81*C^2)
    let M := (Real.sqrt (85/1000:ℝ))⁻¹*(‖tilt‖+(3^2*‖flatPairContinuous‖*‖tilt‖)/m)
    let N := Real.sqrt (3^2/m)
    0< F.triangle.gram.det ∧ ‖F.triangle.tangent‖≤2*a ∧
    (∀ k,‖F.centeredRestFrame a k‖≤max 2 (max M N)) ∧
    (∀ i,‖(P.rechartedIncidence h w i).A.normal‖≤M) ∧
    (∀ i,‖(P.rechartedIncidence h w i).conormal‖≤N) := by
  intro F m M N
  let D := R.registry n
  let M0 := R.face n
  let ke := fun t=>(keep (M0.occurrence (.inl (t,true))).1 ∧ keep (M0.occurrence (.inl (t,false))).1)
  let e := actual_reference_face_kept_in_closed_star D ke h w
  let U := P.facePath 1 e
  let k := (D.ref h).2
  let X := P.rechartedIncidence h w
  have mp : 0<m := by unfold m; positivity
  have bound (i : Fin (D.walk h).length) : ‖(X i).A.normal‖≤M ∧ ‖(X i).conormal‖≤N :=
    actual_retained_lower_margin_normal_conormal (X i).A (X i).i a m ha mp
      (P.original_active_lower_margins_from_actual_cell h w i a C μ ha hC hμ coercive (sz i) (ratio i))
  have hke : D.ref h∈D.walk h := (D.covers h _).mpr (D.ref_on_hinge h)
  obtain ⟨idx,eq⟩ := List.mem_iff_get.mp hke
  have eqE : actual_charted_closed_star_entry D ke h w idx=(e,k) := by
    apply Prod.ext
    · apply Subtype.ext
      show ((D.walk h)[idx.val]).1=(D.ref h).1
      exact congrArg Prod.fst eq
    · show ((D.walk h)[idx.val]).2=(D.ref h).2
      exact congrArg Prod.snd eq
  have o : (X idx).A=U := by
    change P.facePath 1 (actual_charted_closed_star_entry D ke h w idx).1=U
    rw [eqE]
  have oi : (X idx).i=k := by
    change (actual_charted_closed_star_entry D ke h w idx).2=k
    rw [eqE]
  have nF : F.n=U.normal := rfl
  have mF : F.m=U.facet.triangleConormal k := rfl
  have n : ‖F.n‖≤M := by rw [nF,←o]; exact (bound idx).1
  have co : ‖F.m‖≤N := by
    rw [mF,←o,←oi]
    exact (bound idx).2
  have d : 0<F.triangle.gram.det := U.facet.triangleProper_gram_pos k
  have T := actual_plane_triangle_tangent_of_one_incident_cell F (X idx) a ha.le (sz idx)
  exact ⟨d,T,actual_centeredRestFrame_bound_from_actual_plane F a M N ha T n co,
    fun i=>(bound i).1,fun i=>(bound i).2⟩

#print axioms ActualOrientedLocalMesh.actual_rest_population_from_retained_lower_margins
end
end SAQG.Sections.Gravity.ReggeInterpolation
