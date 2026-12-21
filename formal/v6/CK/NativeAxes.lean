import CK.NativeGlue
/-! Exact re-indexing of temporal, meridional and axial chart coordinates.
The periodic angle is untouched and is the third transverse component. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK
open scoped Matrix
noncomputable section
set_option maxHeartbeats 470000
abbrev StageSpace := ℝ×ℝ×ℝ
def nativeStageAxis (σ : Equiv.Perm (Fin 3)) : LiftedTube ≃ₗ[ℝ] TX StageSpace where
  toFun p := (p.1 (σ 0),p.1 (σ 1),p.1 (σ 2),p.2)
  invFun p := (WithLp.toLp 2 (fun i=> ![p.1,p.2.1,p.2.2.1] (σ.symm i)),p.2.2.2)
  left_inv p := by
    apply Prod.ext
    · ext i
      change ![p.1 (σ 0),p.1 (σ 1),p.1 (σ 2)] (σ.symm i)=p.1 i
      have H (k : Fin 3) : ![p.1 (σ 0),p.1 (σ 1),p.1 (σ 2)] k=p.1 (σ k) := by fin_cases k <;> rfl
      rw [H,Equiv.apply_symm_apply]
    · rfl
  right_inv p := by
    change (![p.1,p.2.1,p.2.2.1] (σ.symm (σ 0)),![p.1,p.2.1,p.2.2.1] (σ.symm (σ 1)),
      ![p.1,p.2.1,p.2.2.1] (σ.symm (σ 2)),p.2.2.2)=p
    simp only [Equiv.symm_apply_apply];rfl
  map_add' p q := rfl
  map_smul' a p := rfl
def nativeStageChart (σ : Equiv.Perm (Fin 3)) : LiftedTube ≃L[ℝ] TX StageSpace :=
  (nativeStageAxis σ).toContinuousLinearEquiv
theorem stages_keep_initial_circle (σ : Equiv.Perm (Fin 3)) (y : ℝ) :
    (nativeStageChart σ ((0:Lateral),y)).1=0 := rfl
theorem stages_read_original_coordinates (σ : Equiv.Perm (Fin 3)) (p : LiftedTube) :
    nativeStageChart σ p=(p.1 (σ 0),p.1 (σ 1),p.1 (σ 2),p.2) := rfl
theorem stages_read_actual_angle (σ : Equiv.Perm (Fin 3)) (p : LiftedTube) :
    nativeStageChart σ (materialAngularDeck p)=
      ((nativeStageChart σ p).1,(nativeStageChart σ p).2.1,
        (nativeStageChart σ p).2.2.1,(nativeStageChart σ p).2.2.2+2*Real.pi) := rfl
#print axioms stages_keep_initial_circle
#print axioms stages_read_original_coordinates
#print axioms stages_read_actual_angle
end
end SAQG.Sections.Gravity.MaterialExterior
