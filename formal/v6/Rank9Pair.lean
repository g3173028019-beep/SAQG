import Rank9Geometry
/-! Native-column pairings, evaluated against the actual second forms. -/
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


theorem pair_rank_off (κ : ℝ) {R K : M3} (hR : Off R) (hK : Block K) :
    pair κ R K = 0 := by
  simp [pair,trace_block_off _ _ hR hK]

theorem block_bracket_zero (κ y : ℝ) {X K : M3} (hX : Block X) (hK : Block K) :
    pair κ X (bracket K (J y)) = 0 := by
  have h : Block (bracket X K) := by
    intro i j hij
    simp [bracket,block_mul hX hK i j hij,block_mul hK hX i j hij]
  have e : pair κ X (bracket K (J y)) = pair κ (bracket X K) (J y) := by
    simp only [pair,bracket,Matrix.mul_sub,Matrix.sub_mul,Matrix.trace_sub]
    rw [← Matrix.mul_assoc X,← Matrix.mul_assoc X,Matrix.trace_mul_cycle X (J y) K]
  rw [e,pair_symm,actual_J_block_orthogonal κ y _ h]

theorem Kx_block (κ k θ l : ℝ) : Block (Kx κ k θ l) := by
  intro i j h
  simp [Kx,T0_block κ i j h,Kz,EulerRight_block 0 θ k 0 k i j h]

theorem pair_Kz_t2 (κ k θ : ℝ) : pair κ (Kz k θ) t2 = 0 := by
  rw [actual_Kz,sub_eq_add_neg,← neg_smul,pair_smul_left,pair_add_left,pair_smul_left,
    pair_smul_left,pair_t3_t2,pair_symm κ t1 t2,pair_t2_t1]
  ring

theorem pair_Kz_Kz (p : ChartParameters) (y : ℝ) (h : SourceRange (rankRef p y)) :
    pair p.κ (Kz p.k p.θ) (Kz p.k p.θ) = p.a^2 := by
  have a : p.a^2 = p.κ*p.k^2*(1+Real.cos p.θ) := h.compact_axial
  rw [a]
  simpa only [Kz,normSq,add_zero,zero_add,mul_zero,zero_smul,mul_one,sub_zero,one_pow,zero_pow
    (by decide : (2:ℕ)≠0)] using Euler_line_element p.κ p.k 0 p.θ 0 1 0 0

theorem nativeRead_off (p : ChartParameters) (y : ℝ) (R : M3)
    (hd : 0 < p.d) (hh : 0 < p.S0^2-p.d^2) (hR : Off R) :
    nativeRead p y ⟨0,0,0,0,0,transported R y⟩ =
    SAQG.Quantum.MaterialRankClosure.compactColumn (rankRef p y) R := by
  have h : Off (transported R y) := by
    unfold transported Ad
    rw [t3,E_diagonal,E_diagonal]
    intro i j hij
    simp [Matrix.diagonal_mul,Matrix.mul_diagonal,hR i j hij]
  have e0 := pair_rank_off p.κ h (T0_block p.κ)
  have e2 := pair_rank_off p.κ h t2_generator_block
  have ez : pair p.κ (transported R y) (Kz p.k p.θ) = 0 :=
    pair_rank_off p.κ h (EulerRight_block _ _ _ _ _)
  have eJ : opVelocity J y = bracket t3 (J y) :=
    (SAQG.Quantum.MaterialExtrinsic.actual_J_angular_derivative y).deriv
  rw [SAQG.Quantum.MaterialRankClosure.compactColumn_eq _ _ hd hh hR]
  funext i
  fin_cases i <;> simp [nativeRead,nativeForm,SAQG.Quantum.MaterialTwelveRows.targetPair,rankRef,
    accX,latB,-neg_smul,l,pair_add_right,pair_smul_right,e0,e2,ez,eJ] <;>
    rw [pair_symm p.κ (transported R y)] <;> ring

theorem nativeRead_width (p : ChartParameters) (y : ℝ) :
    nativeRead p y ⟨0,0,0,0,1,0⟩ = SAQG.Quantum.MaterialRankClosure.widthColumn (rankRef p y) := by
  funext i
  rw [SAQG.Quantum.MaterialRankClosure.widthColumn,
    ((actual_width_normal_derivative 0).mul_const _).deriv]
  fin_cases i <;> simp [nativeRead,nativeForm,SAQG.Quantum.MaterialTwelveRows.targetPair,
    SAQG.Quantum.MaterialRankClosure.widthRateProducts,widthScale,pair,rankRef]; ring

theorem nativeRead_latitude (p : ChartParameters) (y : ℝ) :
    nativeRead p y ⟨0,0,0,0,0,t2⟩ = SAQG.Quantum.MaterialRankClosure.latitudeColumn (rankRef p y) := by
  have h0 : pair p.κ t2 (T0 p.κ) = 0 := (pair_symm _ _ _).trans (pair_T0_t2 _)
  have hz : pair p.κ t2 (Kz p.k p.θ) = 0 := (pair_symm _ _ _).trans (pair_Kz_t2 _ _ _)
  have hzp : Block (Kz p.k p.θ) := EulerRight_block _ _ _ _ _
  have ez := block_bracket_zero p.κ y t2_generator_block hzp
  have ex := block_bracket_zero p.κ y t2_generator_block (Kx_block p.κ p.k p.θ (l p))
  have ey := block_bracket_zero p.κ y t2_generator_block t3_generator_block
  funext i
  rw [SAQG.Quantum.MaterialRankClosure.latitudeColumn,
    ((actual_latitude_derivative _ _ _).mul_const _).deriv]
  fin_cases i <;> simp [nativeRead,nativeForm,SAQG.Quantum.MaterialTwelveRows.targetPair,rankRef,
    accX,latB,-neg_smul,pair_add_right,pair_smul_right,h0,hz,ez,ex,ey,pair_t2_self,
    SAQG.Quantum.MaterialRankClosure.latRateProducts,latScale] <;> (try unfold l) <;> ring

#print axioms nativeRead_off
#print axioms nativeRead_latitude

end
end SAQG.Sections.Gravity.MaterialGramConnection.Quiet9

