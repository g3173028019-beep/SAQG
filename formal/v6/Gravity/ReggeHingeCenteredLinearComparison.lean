import Gravity.ReggeActualCircuitTaylorSum
import Gravity.ReggeDefectScale

/-! The hinge-centred constant subtraction in the actual Taylor sum
does not alter the flat linear comparator. The surviving expression is
literally the already verified weak-limit hinge functional for g−η,
with the same test, proper flat areas, ordered hinges and sample. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open AffineStar SimplexStokes
open scoped BigOperators Matrix ContDiff
noncomputable section
set_option maxHeartbeats 750000

theorem PhysicalDevelopedRegistry.defect_constant_metric_zero {T H : Type}
    (D : PhysicalDevelopedRegistry T H) (q : EdgeMetric Coord) (h : H) :
    D.defect (fun _ => q) h=0 := by
  have e : actualAffineStrain q 0 (0:Coord)=(fun _ => q) := by
    funext x
    change q+0=q
    exact add_zero q
  rw [←e]
  exact D.defect_annihilates_actual_affine q 0 0 (by simp) h

theorem PhysicalDevelopedRegistry.defect_subtract_constant_metric {T H : Type}
    (D : PhysicalDevelopedRegistry T H) (g : Coord→EdgeMetric Coord) (hg : Continuous g)
    (q : EdgeMetric Coord) (h : H) :
    D.defect (fun x => g x-q) h=D.defect g h := by
  rw [D.defect_sub g (fun _ => q) hg continuous_const,D.defect_constant_metric_zero q h,sub_zero]

theorem PhysicalGeodesicHistory.centered_taylor_comparison_eq_sampledLinear
    {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H} [∀ n,Fintype (H n)]
    (G : PhysicalGeodesicHistory R) (z : ∀ n,H n→Ref 2) (φ : Coord→ℝ) (t : ℝ)
    (hg : Continuous (fun x => G.g (t,x))) (η : EdgeMetric Coord) (n : ℕ) :
    (∑ h : H n,2*φ (R.hingeSample z n h)*R.taylorFlatArea n h*
      (R.registry n).defect (G.taylorPerturbation t (R.hingeSample z n h)) h)=
      R.sampledLinearHingeSum (fun x => G.g (t,x)-η) φ z n := by
  unfold PhysicalFiniteRefinement.sampledLinearHingeSum
  apply Finset.sum_congr rfl
  intro h _
  dsimp only [PhysicalGeodesicHistory.taylorPerturbation,PhysicalFiniteRefinement.taylorFlatArea,
    PhysicalFiniteRefinement.hingeSample]
  have e (q : EdgeMetric Coord) := (R.registry n).defect_subtract_constant_metric
    (fun x => G.g (t,x)) hg q h
  unfold PhysicalGeodesicHistory.taylorPerturbation
  rw [e,e]
  ring

theorem PhysicalGeodesicHistory.taylorCircuit_affine_zero_at_flat
    {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}
    (G : PhysicalGeodesicHistory R) (n : ℕ) (h : H n) (t : ℝ) (c : Coord)
    (hd : DifferentiableAt ℝ (fun x => G.g (t,x)) c) :
    fderiv ℝ (G.taylorCircuit n h) (R.taylorFlatLengths n h) (G.taylorAffineTerm n h t c)=0 := by
  let D := R.registry n
  let P := physicalAnchor D.A (D.ref h)
  let x := P.triangle.tangent (refAxis 0)
  let y := P.triangle.tangent (refAxis 1)
  have E : P.triangle.gram.det=flatPair x x*flatPair y y-(flatPair x y)^2 := by
    rw [Matrix.det_fin_two]
    simp only [ProperParam.gram_apply,←flatPair_apply,x,y]
    rw [flatPair_comm (P.triangle.tangent (refAxis 1)) (P.triangle.tangent (refAxis 0)),pow_two]
  have hdet := (D.anchorTriangle_gram_pos h).ne'
  change P.triangle.gram.det≠0 at hdet
  rw [E] at hdet
  have hSym := FlatDevelopedJet.metric_fderiv_symmetric (fun q => G.g (t,q)) c hd
    (fun q => G.metric_symm (t,q))
  have hZero := actualNormalizedLengthDefect_annihilates_affine_at_eta
    (D.indexedIncidence h) (finRotate _) (G.pos n h) (D.localHingeScale h)
    (D.localHingeScale_pos h).ne' 0 (fderiv ℝ (fun q => G.g (t,q)) c) c hSym
    (D.indexedIncidence_matches h) (G.orientation_registered n h) hdet
  have hAff : actualAffineStrain 0 (fderiv ℝ (fun q => G.g (t,q)) c) c=
      (fun x => (fderiv ℝ (fun q => G.g (t,q)) c) (x-c)) := by
    funext x
    change (0:EdgeMetric Coord)+(fderiv ℝ (fun q : Coord => G.g (t,q)) c) (x-c)=_
    exact zero_add ((fderiv ℝ (fun q : Coord => G.g (t,q)) c) (x-c))
  rw [hAff] at hZero
  simpa only [PhysicalGeodesicHistory.taylorCircuit,PhysicalFiniteRefinement.taylorFlatLengths,
    PhysicalGeodesicHistory.taylorAffineTerm,D] using hZero

theorem PhysicalGeodesicHistory.frozenLengths_sub_flat_bound
    {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}
    (G : PhysicalGeodesicHistory R) (n : ℕ) (h : H n) (t : ℝ) (c : Coord) :
    ‖G.taylorFrozenLengths n h t c-R.taylorFlatLengths n h‖≤‖G.g (t,c)-flatPairContinuous‖ := by
  let D := R.registry n
  let a := D.localHingeScale h
  let P := G.g (t,c)-flatPairContinuous
  have ha : 0<a := D.localHingeScale_pos h
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg P)).2
  intro i
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg P)).2
  intro j
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg P)).2
  intro k
  let S := (D.indexedIncidence h i).after
  let e := S.vertex k-S.vertex j
  have hE : ‖e‖≤a := (S.side_length_le j k).trans (D.indexedAfter_size_le_hingeScale h i)
  have hEval : ‖P e e‖≤‖P‖*a*a :=
    ((P e).le_opNorm e).trans
      (mul_le_mul ((P.le_opNorm e).trans (mul_le_mul_of_nonneg_left hE (norm_nonneg P)))
        hE (norm_nonneg _) (by positivity))
  change ‖(a^2)⁻¹*G.g (t,c) e e-(a^2)⁻¹*flatPair e e‖≤‖P‖
  rw [←mul_sub,show G.g (t,c) e e-flatPair e e=P e e from rfl,norm_mul,
    Real.norm_of_nonneg (show 0≤(a^2)⁻¹ by positivity)]
  exact (mul_le_mul_of_nonneg_left hEval (by positivity)).trans_eq (by field_simp [ha.ne'])

#print axioms PhysicalDevelopedRegistry.defect_constant_metric_zero
#print axioms PhysicalGeodesicHistory.centered_taylor_comparison_eq_sampledLinear
#print axioms PhysicalGeodesicHistory.taylorCircuit_affine_zero_at_flat
#print axioms PhysicalGeodesicHistory.frozenLengths_sub_flat_bound
end
end SAQG.Sections.Gravity.ReggeInterpolation
