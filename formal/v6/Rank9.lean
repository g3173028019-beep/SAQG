import Rank9Pair
/-! §9, lines 2526–2546: actual physical rank.  No rank, derivative
identification or nondegeneracy is assumed. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection.Quiet9
open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialSpatialRank
open SAQG.Quantum.MaterialRankClosure (Reference)
open SAQG.Quantum.MaterialTwelveRows (nativeNormalBasis SourceRange)
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietMaterialReference hiding Tangent
open Filter
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 2500
attribute [local irreducible] movingLaboratory movingU movingInv

open SAQG.Quantum.MaterialTwelveRows (Vector meridianVector)
open SAQG.Quantum.MaterialExtrinsic (transported testC testZ transported_testC transported_testZ)
open SAQG.Quantum.MaterialRankClosure (actualResponse actualResponse_entries actual_six_spatial_determinant)


theorem nativeRead_meridian (p : ChartParameters) (y db df : ℝ) (h : SourceRange (rankRef p y)) :
    nativeRead p y (meridianVector (rankRef p y) db df) =
    SAQG.Quantum.MaterialRankClosure.meridianColumn (rankRef p y) db df := by
  have hz : Block (Kz p.k p.θ) := EulerRight_block _ _ _ _ _
  have h0 := T0_block p.κ
  have hy := t3_generator_block
  have hx := Kx_block p.κ p.k p.θ (shearRate p.a p.b)
  have e0 {K : M3} (u : Block K) := block_bracket_zero p.κ y h0 u
  have ez {K : M3} (u : Block K) := block_bracket_zero p.κ y hz u
  have eK : pair p.κ (T0 p.κ) (Kz p.k p.θ) = 0 := T0_Euler_orthogonal _ _ _ _ _ _
  have eK' := (pair_symm p.κ (Kz p.k p.θ) (T0 p.κ)).trans eK
  have hκ : 0 < p.κ := h.κpos
  rw [SAQG.Quantum.MaterialRankClosure.meridianColumn_eq _ _ _ h.dpos h.radius]
  funext i
  fin_cases i <;>
    simp [nativeRead,nativeForm,SAQG.Quantum.MaterialTwelveRows.targetPair,rankRef,
      meridianVector,accX,latB,l,-neg_smul,pair_add_left,pair_add_right,pair_smul_left,
      pair_smul_right,e0 hy,e0 hx,e0 hz,ez hy,ez hx,ez hz,eK,eK',pair_Kz_t2,pair_T0_t2,
      pair_Kz_Kz p y h,pair_T0_self _ hκ]
  · have ha : 0 < p.a := h.apos
    have hd : 0 < p.d := h.dpos
    have hh : 0 < B p.S0 p.d 0 := equator_positive_radius _ _ h.radius
    have hab : p.a^2+p.b^2=1 := h.mix
    unfold F2 shearRate meridianFsRate
    field_simp
    ring_nf
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    linear_combination df * B p.S0 p.d 0 * hab
  · ring

theorem rank_identification (p : ChartParameters) (y : ℝ) (h : SourceRange (rankRef p y)) :
    rankMatrix p y = actualResponse (rankRef p y) := by
  ext i j
  rw [nativeRead_actual p y h.dpos.ne' h.radius,actualResponse,Matrix.of_apply]
  fin_cases j
  · exact congrFun (nativeRead_meridian p y 1 0 h) i
  · exact congrFun (nativeRead_meridian p y 0 1 h) i
  · exact congrFun (nativeRead_off p y testC h.dpos h.radius (test_Rc_off _ _)) i
  · exact congrFun (nativeRead_off p y testZ h.dpos h.radius (test_Rz_off _ _)) i
  · exact congrFun (nativeRead_width p y) i
  · exact congrFun (nativeRead_latitude p y) i

theorem rank_det (p : ChartParameters) (y : ℝ) (h : SourceRange (rankRef p y)) :
    (rankMatrix p y).det ≠ 0 := by
  rw [rank_identification p y h]
  exact actual_six_spatial_determinant _ h.dpos h.radius h.κpos h.k_ne h.θpos h.θπ h.apos h.bpos h.mix

#print axioms rank_normal
#print axioms rank_identification
#print axioms rank_det

end
end SAQG.Sections.Gravity.MaterialGramConnection.Quiet9

