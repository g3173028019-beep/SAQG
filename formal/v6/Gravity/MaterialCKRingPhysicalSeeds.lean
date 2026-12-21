import Gravity.MaterialCKRingParity

/-! The literal middle-frame E1, E2 and compensated E3 induce genuine
physical tangent sections on the registered circle. W_s is required
for the body currents, while the terrestrial components are periodic.
These sections are the actual three reference seed vectors. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Matrix NormedSpace
open scoped Matrix Matrix.Norms.Operator ComplexConjugate
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Quantum.MaterialExtrinsic
open SAQG.Quantum.MaterialPhaseBounds
open SAQG.Quantum.MaterialRankClosure (Reference)
open SAQG.Quantum.MaterialCauchyControl
open SAQG.Quantum.MaterialTwelveRows (Vector meridianVector slipVector phaseVector slip_transport SourceRange B0)
open SAQG.Sections.Gravity.QuietMaterialReference

private theorem Ws_block_commuting (X : M3) (hX : Block X) : Commute Ws X := by
  change Ws*X=X*Ws
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Ws,Matrix.diagonal_mul,Matrix.mul_diagonal,neg_mul,mul_neg] at *
  all_goals (rw [hX _ _ (by decide)]; simp)

private theorem Ws_off_ad (X : M3) (hX : Off X) : Ws*X*Ws=-X := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Ws,Matrix.diagonal_mul,Matrix.mul_diagonal,neg_mul,mul_neg] at *
  all_goals (rw [hX _ _ (by decide)]; simp)

private theorem Ws_block_ad (X : M3) (hX : Block X) : Ws*X*Ws=X := by
  rw [(Ws_block_commuting X hX).eq,Matrix.mul_assoc,source_return_involutive,Matrix.mul_one]

private theorem Ws_ad_add (X Y : M3) : Ws*(X+Y)*Ws=Ws*X*Ws+Ws*Y*Ws := by
  rw [Matrix.mul_add,Matrix.add_mul]

private theorem Ws_ad_smul (a : ℝ) (X : M3) : Ws*(a • X)*Ws=a • (Ws*X*Ws) := by
  rw [Matrix.mul_smul,Matrix.smul_mul]

private theorem Ws_comm_exp (X : M3) (a : ℝ) (hX : Block X) : Commute Ws (E X a) := by
  have h : SemiconjBy Ws (a • X) (a • X) := by
    change Ws*(a • X)=(a • X)*Ws
    rw [Matrix.mul_smul,Matrix.smul_mul,(Ws_block_commuting X hX).eq]
  exact h.exp_right

private theorem Ws_comm_G (a θ b : ℝ) : Commute Ws (G a θ b) :=
  ((Ws_comm_exp _ _ t3_generator_block).mul_right (Ws_comm_exp _ _ t2_generator_block)).mul_right
    (Ws_comm_exp _ _ t3_generator_block)

private theorem Ws_comm_GInv (a θ b : ℝ) : Commute Ws (GInv a θ b) :=
  (Ws_comm_exp _ _ t3_generator_block).mul_right
    ((Ws_comm_exp _ _ t2_generator_block).mul_right (Ws_comm_exp _ _ t3_generator_block))

private theorem phase_current_block (p : Reference) : Block (normalizedPhaseCurrent p.d p.κ p.θ) := by
  intro i j hij
  unfold normalizedPhaseCurrent phaseCurrent
  simp only [Matrix.smul_apply,EulerRight_block 0 p.θ 1 0 (-1) i j hij,smul_zero]

private theorem meridian_current_block (p : Reference) (u v : ℝ) :
    Block (meridianVector p u v).compact := by
  intro i j hij
  change (((-meridianFsRate*v) • T0 p.κ+(shearRate p.a p.b*v) • Kz p.k p.θ : M3) i j)=0
  unfold Kz
  simp only [Matrix.add_apply,Matrix.smul_apply,T0_block p.κ i j hij,
    EulerRight_block _ _ _ _ _ i j hij,smul_zero,add_zero]

private theorem E1_compact_return (p : Reference) (y : ℝ) :
    (slipVector (quietRefAt p (y+2*Real.pi))).compact=Ws*(slipVector (quietRefAt p y)).compact*Ws := by
  change transported (SAQG.Quantum.MaterialTwelveRows.slipR (quietRefAt p (y+2*Real.pi))) (y+2*Real.pi)=
    Ws*transported (SAQG.Quantum.MaterialTwelveRows.slipR (quietRefAt p y)) y*Ws
  rw [show transported (SAQG.Quantum.MaterialTwelveRows.slipR (quietRefAt p (y+2*Real.pi))) (y+2*Real.pi)=
      (-2/p.d^2:ℝ) • J (y+2*Real.pi) from slip_transport _,
    show transported (SAQG.Quantum.MaterialTwelveRows.slipR (quietRefAt p y)) y=
      (-2/p.d^2:ℝ) • J y from slip_transport _,original_quiet_compact_J_antiperiod,Ws_ad_smul,
      Ws_off_ad _ (actual_J_off y)]

private theorem E2_compact_return (p : Reference) (y : ℝ) :
    (phaseVector (quietRefAt p (y+2*Real.pi))).compact=Ws*(phaseVector (quietRefAt p y)).compact*Ws :=
  (Ws_block_ad _ (phase_current_block p)).symm

private theorem compensations_return (p : Reference) (y : ℝ) :
    compensatingB (quietRefAt p (y+2*Real.pi))=compensatingB (quietRefAt p y) ∧
    compensatingf (quietRefAt p (y+2*Real.pi))=compensatingf (quietRefAt p y) ∧
    H0Q (quietRefAt p (y+2*Real.pi))=H0Q (quietRefAt p y) := by
  have h : originA (quietRefAt p (y+2*Real.pi))=originA (quietRefAt p y) :=
    original_actual_R0_compensation_periodic p y
  constructor
  · change originA (quietRefAt p (y+2*Real.pi))/B0 p=originA (quietRefAt p y)/B0 p
    rw [h]
  constructor
  · change -p.d*originA (quietRefAt p (y+2*Real.pi))/(B0 p)^2=
      -p.d*originA (quietRefAt p y)/(B0 p)^2
    rw [h]
  · change p.S0^2*originA (quietRefAt p (y+2*Real.pi))/(B0 p)^2=
      p.S0^2*originA (quietRefAt p y)/(B0 p)^2
    rw [h]

private theorem E3_compact_return (p : Reference) (y : ℝ) :
    (E3 (quietRefAt p (y+2*Real.pi))).compact=Ws*(E3 (quietRefAt p y)).compact*Ws := by
  let a := quietRefAt p (y+2*Real.pi)
  let b := quietRefAt p y
  have ⟨hB,hf,hQ⟩ := compensations_return p y
  have hmer : (meridianVector a (compensatingB a) (compensatingf a)).compact=
      (meridianVector b (compensatingB b) (compensatingf b)).compact := by
    dsimp only [a,b]
    rw [hB,hf]
    rfl
  change ((meridianVector a (compensatingB a) (compensatingf a)).compact+R0 a)+
      (-H0Q a) • (phaseVector a).compact=
    Ws*(((meridianVector b (compensatingB b) (compensatingf b)).compact+R0 b)+
      (-H0Q b) • (phaseVector b).compact)*Ws
  have hR : R0 a= -R0 b := original_oriented_R0_returns_antiperiodically p y
  have hLast : H0Q a=H0Q b := hQ
  have hPhase : (phaseVector a).compact=(phaseVector b).compact := rfl
  have hpb : Block (phaseVector b).compact := phase_current_block b
  rw [hmer,hR,hLast,hPhase,Ws_ad_add,Ws_ad_add,Ws_ad_smul,
    Ws_block_ad _ (meridian_current_block _ _ _),Ws_off_ad _ (actual_R0_off _),
    Ws_block_ad _ hpb]

def quietPhysicalSeed (p : Reference) (i : Fin 3) (y : ℝ) : Tangent :=
  quietNativeToActual p.η y p.θ (![slipVector (quietRefAt p y),phaseVector (quietRefAt p y),
    E3 (quietRefAt p y)] i)

private theorem native_ring_body_return (η θ y : ℝ) (A B : Vector)
    (hC : A.compact=Ws*B.compact*Ws)
    (hT : A.time=B.time) (hL : A.longitudinal=B.longitudinal)
    (hR : A.radial=B.radial) (hA : A.azimuthal=B.azimuthal) (hN : A.arcNormal=B.arcNormal) :
    quietNativeToActual η (y+2*Real.pi) θ A=physicalDeckTangent (quietNativeToActual η y θ B) := by
  apply Prod.ext
  · funext i
    fin_cases i <;> simp [quietNativeToActual,physicalDeckTangent,boostedTime,boostedLong,
      hT,hL,hR,hA,hN,Real.sin_add_two_pi,Real.cos_add_two_pi]
  · change GInv 0 θ 0*A.compact*G 0 θ 0=Ws*(GInv 0 θ 0*B.compact*G 0 θ 0)*Ws
    rw [hC]
    calc
      _ = (GInv 0 θ 0*Ws)*B.compact*(Ws*G 0 θ 0) := by simp only [Matrix.mul_assoc]
      _ = (Ws*GInv 0 θ 0)*B.compact*(G 0 θ 0*Ws) := by
        rw [←(Ws_comm_GInv 0 θ 0).eq,(Ws_comm_G 0 θ 0).eq]
      _ = _ := by simp only [Matrix.mul_assoc]

private theorem E3_physical_return (p : Reference) (y : ℝ) :
    quietNativeToActual p.η (y+2*Real.pi) p.θ (E3 (quietRefAt p (y+2*Real.pi)))=
    physicalDeckTangent (quietNativeToActual p.η y p.θ (E3 (quietRefAt p y))) := by
  have ⟨hB,hf,_⟩ := compensations_return p y
  apply native_ring_body_return p.η p.θ y _ _ (E3_compact_return p y)
  all_goals simp only [E3,H0,addV,smulV,meridianVector,phaseVector,mul_zero,add_zero]
  · rw [hf]
    rfl
  · exact hB

attribute [local irreducible] quietNativeToActual physicalDeckTangent

theorem original_quiet_source_three_seeds_literal_deck (p : Reference) (i : Fin 3) (y : ℝ) :
    quietPhysicalSeed p i (y+2*Real.pi)=physicalDeckTangent (quietPhysicalSeed p i y) := by
  fin_cases i
  · change quietNativeToActual p.η (y+2*Real.pi) p.θ (slipVector (quietRefAt p (y+2*Real.pi)))=
      physicalDeckTangent (quietNativeToActual p.η y p.θ (slipVector (quietRefAt p y)))
    exact native_ring_body_return p.η p.θ y _ _ (E1_compact_return p y) rfl rfl rfl rfl rfl
  · change quietNativeToActual p.η (y+2*Real.pi) p.θ (phaseVector (quietRefAt p (y+2*Real.pi)))=
      physicalDeckTangent (quietNativeToActual p.η y p.θ (phaseVector (quietRefAt p y)))
    exact native_ring_body_return p.η p.θ y _ _ (E2_compact_return p y) rfl rfl rfl rfl rfl
  · exact E3_physical_return p y

#print axioms original_quiet_source_three_seeds_literal_deck
end SAQG.Sections.Gravity.MaterialGramConnection
