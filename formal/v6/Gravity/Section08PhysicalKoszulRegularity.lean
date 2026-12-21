import Gravity.Section08ActualCommonPrimitiveChart
import Gravity.Section08ActualFrozenAffine
import Gravity.Section08ActualCoordinateJets

/-! Fixed-chart regularity of the actual connection, not an independent
assumption on an arbitrary smooth connection. The literal Koszul covector
system is solved with the actual nonsingular frozen metric matrix. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open AffineStar GeodesicBVP GeodesicRescaled
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000

private theorem chart_matrix_det_C5 {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (S : P→Matrix (Fin 4) (Fin 4) ℝ)
    (H : ∀ i j,ContDiff ℝ 5 (fun q=>S q i j)) :
    ContDiff ℝ 5 (fun q=>(S q).det) := by
  classical
  simp only [Matrix.det_apply']
  apply ContDiff.sum
  intro σ _
  apply contDiff_const.mul
  exact contDiff_prod (fun i _=>H (σ i) i)

private theorem chart_matrix_inverse_C5 {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (S : P→Matrix (Fin 4) (Fin 4) ℝ)
    (H : ∀ i j,ContDiff ℝ 5 (fun q=>S q i j))
    (hd : ∀ p,(S p).det≠0) (a b : Fin 4) :
    ContDiff ℝ 5 (fun q=>(S q)⁻¹ a b) := by
  let W : P→Matrix (Fin 4) (Fin 4) ℝ := fun q=>(S q).updateRow b (Pi.single a 1)
  have T : (fun q=>(S q)⁻¹ a b)=(fun q=>(S q).det⁻¹*(W q).det) := by
    funext q
    rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,Matrix.adjugate_apply]
  rw [T]
  apply ((chart_matrix_det_C5 S H).inv hd).mul
  apply chart_matrix_det_C5
  intro i j
  by_cases h : i=b
  · subst i
    change ContDiff ℝ 5 (fun q=>(S q).updateRow b (Pi.single a (1:ℝ)) b j)
    simp only [Matrix.updateRow_self]
    exact contDiff_const
  · simpa [W,Matrix.updateRow_ne h] using H i j

private theorem evalSum {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (f : Fin 4→V→L[ℝ]W) (v : V) :
    (∑ i,f i) v=∑ i,f i v :=
  map_sum (ContinuousLinearMap.apply ℝ W v).toLinearMap f Finset.univ

private theorem evalSmul {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (r : ℝ) (f : V→L[ℝ]W) (v : V) :
    (r • f) v=r • f v := rfl

theorem actual_physical_Koszul_connection_C5
    (g : ℝ×Coord→EdgeMetric Coord) (Γ : ℝ×Coord→Connection Coord)
    (hg : ContDiff ℝ 6 g) (hd : ∀ p,(frozenCovectorMatrix (g p)).det≠0)
    (koszul : ∀ t (x u v w : Coord),
      let dg := fderiv ℝ (fun y=>g (t,y)) x
      2*g (t,x) (Γ (t,x) u v) w=dg u v w+dg v u w-dg w u v) :
    ContDiff ℝ 5 Γ := by
  let S : ℝ×Coord→Matrix (Fin 4) (Fin 4) ℝ := fun p=>frozenCovectorMatrix (g p)
  let Y : Coord→L[ℝ]ℝ×Coord := ContinuousLinearMap.inr ℝ ℝ Coord
  have R (p : ℝ×Coord) : HasFDerivAt (fun y : Coord=>(p.1,y)) Y p.2 := by
    have h := (Y.hasFDerivAt (x:=p.2)).const_add (p.1,0)
    simpa [Y,Prod.mk_add_mk] using h
  have D (i j k : Fin 4) :
      ContDiff ℝ 5 (fun p : ℝ×Coord=>fderiv ℝ (fun y=>g (p.1,y)) p.2 (axis i) (axis j) (axis k)) := by
    let E : EdgeMetric Coord→L[ℝ]ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ (axis k)).comp
        (ContinuousLinearMap.apply ℝ (Coord→L[ℝ]ℝ) (axis j))
    let f : ℝ×Coord→ℝ := E ∘ g
    have hf : ContDiff ℝ 6 f := E.contDiff.comp hg
    have df : ContDiff ℝ 5 (fderiv ℝ f) := hf.fderiv_right (by decide : (5:ℕ∞ω)+1≤6)
    have hdf := df.clm_apply (contDiff_const (c:=Y (axis i)))
    have Eq : (fun p : ℝ×Coord=>fderiv ℝ (fun y=>g (p.1,y)) p.2 (axis i) (axis j) (axis k)) =
        (fun p=>fderiv ℝ f p (Y (axis i))) := by
      funext p
      have d : HasFDerivAt (fun x : Coord=>g (p.1,x))
          ((fderiv ℝ g p).comp Y) p.2 :=
        (hg.differentiable (by decide) p).hasFDerivAt.comp p.2 (R p)
      have df₀ : HasFDerivAt f (E.comp (fderiv ℝ g p)) p :=
        E.hasFDerivAt.comp p (hg.differentiable (by decide) p).hasFDerivAt
      rw [d.fderiv,df₀.fderiv]
      rfl
    rw [Eq]
    exact hdf
  have F (i j : Fin 4) : ContDiff ℝ 5 (fun p=>S p i j) := by
    change ContDiff ℝ 5 (fun p=>g p (axis j) (axis i))
    exact (((hg.of_le (show (5:ℕ∞ω)≤6 by decide)).clm_apply (contDiff_const (c:=axis j)))).clm_apply
      (contDiff_const (c:=axis i))
  let rhs (i j : Fin 4) (p : ℝ×Coord) (k : Fin 4) :=
    let B := fderiv ℝ (fun y=>g (p.1,y)) p.2
    (B (axis i) (axis j) (axis k)+B (axis j) (axis i) (axis k)-B (axis k) (axis i) (axis j))/2
  have RHS (i j k : Fin 4) : ContDiff ℝ 5 (fun p=>rhs i j p k) := by
    unfold rhs
    exact (((D i j k).add (D j i k)).sub (D k i j)).div_const 2
  have Sys (p : ℝ×Coord) (i j : Fin 4) : Γ p (axis i) (axis j)=(S p)⁻¹.mulVec (rhs i j p) := by
    have E : (S p).mulVec (Γ p (axis i) (axis j))=rhs i j p := by
      rw [show S p=frozenCovectorMatrix (g p) from rfl,frozenCovectorMatrix_mulVec]
      funext k
      have h := koszul p.1 p.2 (axis i) (axis j) (axis k)
      dsimp [rhs] at h ⊢
      linarith
    rw [←E,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hd p)),
      Matrix.one_mulVec]
  have γCoord (i j k : Fin 4) : ContDiff ℝ 5 (fun p=>Γ p (axis i) (axis j) k) := by
    simp only [Sys,Matrix.mulVec,dotProduct]
    exact ContDiff.sum (fun l _=>(chart_matrix_inverse_C5 S F hd k l).mul (RHS i j l))
  have Read (p : ℝ×Coord) :
      Γ p=∑ i : Fin 4,∑ j : Fin 4,(coordDual i).smulRight ((coordDual j).smulRight
        (Γ p (axis i) (axis j))) := by
    ext v w k
    have V := congrArg (fun z : Coord=>Γ p z w k) (coord_axis_sum v)
    have W (i : Fin 4) := congrArg (fun z : Coord=>Γ p (axis i) z k) (coord_axis_sum w)
    simp only [map_sum,map_smul,evalSum,evalSmul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at V W
    simp only [evalSum,ContinuousLinearMap.smulRight_apply,
      evalSmul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      coordDual,ContinuousLinearMap.proj_apply]
    rw [←V]
    exact Finset.sum_congr rfl (fun i _=>by rw [←W i,Finset.mul_sum])
  rw [show Γ=(fun p=>∑ i : Fin 4,∑ j : Fin 4,(coordDual i).smulRight ((coordDual j).smulRight
    (Γ p (axis i) (axis j)))) from funext Read]
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  exact ((contDiff_const (c:=coordDual i)).smulRight
    ((contDiff_const (c:=coordDual j)).smulRight (contDiff_pi.mpr (γCoord i j))))

/-- For the original smooth nondegenerate metric family, no independent
connection smoothness hypothesis is needed for the compact BVP. C⁶ of the
metric suffices for the mixed two-scale/three-time jet calculation. -/
theorem original_smooth_metric_common_BVP
    {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}
    (G : PhysicalGeodesicHistory R) (g6 : ContDiff ℝ 6 G.g)
    (nd : ∀ p,(frozenCovectorMatrix (G.g p)).det≠0)
    (t c b d : ℝ) (ht : 0≤t) (hc : 0≤c) (hb : 0≤b) (hd : 0≤d) :
    Nonempty (ActualCommonPrimitiveChart G.Γ G.g t c b d) :=
  original_common_primitive_BVP_chart G.Γ G.g
    (actual_physical_Koszul_connection_C5 G.g G.Γ g6 nd G.connection_koszul)
    (g6.of_le (by decide)) G.metric_symm t c b d ht hc hb hd

#print axioms actual_physical_Koszul_connection_C5
#print axioms original_smooth_metric_common_BVP
end
end SAQG.Sections.Gravity.ReggeInterpolation
