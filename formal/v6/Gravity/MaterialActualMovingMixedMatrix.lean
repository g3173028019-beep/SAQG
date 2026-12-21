import Gravity.MaterialActualMovingConnectionJet
import Gravity.MaterialActualMixedRankPersistence

/-! The finite normalized moving mixed array is the very same
covariant B_{ti} readout of the literal launch field, not an abstract
family whose convergence is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
open scoped BigOperators Matrix Matrix.Norms.Operator Topology
open Matrix
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def actualLaunchQuietMixedRows (κ : ℝ) (U Ui : H→M3) (Y : H→Tangent)
    (E : Fin 3→Tangent) (d : Fin 3→H) (q : H) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of (fun i j=>targetPair κ (E i) (covariant U Ui Y (d j) q))

def actualLaunchLapseCorrectionRows (κ : ℝ) (Y : H→Tangent)
    (E : Fin 3→Tangent) (d : Fin 3→H) (q : H) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of (fun i j=>targetPair κ (E i) (Y q) *
    scalarPartial (fun x=>targetPair κ (Y x) (Y x)) (d j) q)

def actualLaunchMovingMixedRows (κ ε : ℝ) (U Ui : H→M3) (X Y : H→Tangent)
    (E : Fin 3→Tangent) (d : Fin 3→H) (q : H) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of (fun i j=>targetPair κ (actualCorrectedMovingNormal κ ε (X q) (Y q) (E i))
    (covariant U Ui (fun x=>actualMaterialLaunchVelocity κ ε (X x) (Y x)) (d j) q))

theorem original_actual_scalar_partial_launch_lapse
    (κ ε : ℝ) (Y : H→Tangent) (q d : H) (hY : DifferentiableMaterialTest Y q)
    (hPos : 0<1+ε^2*targetPair κ (Y q) (Y q)) :
    scalarPartial (fun x=>actualMaterialLaunchLapse κ ε (Y x)) d q =
      ε^2*scalarPartial (fun x=>targetPair κ (Y x) (Y x)) d q /
        (2*actualMaterialLaunchLapse κ ε (Y q)) := by
  let P := fun x=>targetPair κ (Y x) (Y x)
  have hp := (actual_target_pair_differentiable κ hY hY).hasFDerivAt
  have hd := ((hp.const_mul (ε^2)).const_add 1).sqrt hPos.ne'
  change fderiv ℝ (fun x=>Real.sqrt (1+ε^2*P x)) q d=_
  have e := congrArg (fun L : H→L[ℝ]ℝ=>L d) hd.fderiv
  change fderiv ℝ (fun x=>Real.sqrt (1+ε^2*P x)) q d =
    (1/(2*Real.sqrt (1+ε^2*P q)))*(ε^2*scalarPartial P d q) at e
  rw [e]
  unfold actualMaterialLaunchLapse
  ring

/-- Exact equality of the actual normalized matrix with the analytic
ε-rank template. At ε=0 the scaled template is the true projected
quiet seed derivative, so the later persistence theorem can consume an
actual computed ring determinant instead of a proxy matrix. -/
theorem original_actual_moving_mixed_matrix_is_rank_template
    (κ ε : ℝ) (U Ui : H→M3) (X Y : H→Tangent) (E : Fin 3→Tangent)
    (d : Fin 3→H) (q : H)
    (hX : DifferentiableMaterialTest X q) (hY : DifferentiableMaterialTest Y q)
    (hPos : 0<1+ε^2*targetPair κ (Y q) (Y q))
    (ht : targetPair κ (X q) (X q)= -1)
    (he : ∀ i,targetPair κ (E i) (X q)=0)
    (hEA : ∀ i j,targetPair κ (E i) (covariant U Ui X (d j) q)=0)
    (hXA : ∀ j,targetPair κ (X q) (covariant U Ui X (d j) q)=0)
    (hXZ : ∀ j,targetPair κ (X q) (covariant U Ui Y (d j) q)=0) :
    actualLaunchMovingMixedRows κ ε U Ui X Y E d q =
      ε • materialMixedLaunchTemplate (actualLaunchQuietMixedRows κ U Ui Y E d q)
        (actualLaunchLapseCorrectionRows κ Y E d q) (targetPair κ (Y q) (Y q)) ε := by
  ext i j
  have R := original_actual_material_moving_connection_mixed_read κ ε U Ui X Y (E i)
      (d j) q hX hY hPos ht (he i) (hEA i j) (hXA j) (hXZ j)
  let m := actualMaterialLaunchLapse κ ε (Y q)
  have hm : m≠0 := (Real.sqrt_pos.2 hPos).ne'
  have m2 : m^2=1+ε^2*targetPair κ (Y q) (Y q) := Real.sq_sqrt hPos.le
  let A := targetPair κ (E i) (covariant U Ui Y (d j) q)
  let B := targetPair κ (E i) (Y q)
  let D := scalarPartial (fun x=>targetPair κ (Y x) (Y x)) (d j) q
  change _=ε*(A-ε^2/(2*(1+ε^2*targetPair κ (Y q) (Y q)))*(B*D))
  have L : (actualLaunchMovingMixedRows κ ε U Ui X Y E d q) i j =
      ε*(A-B*(ε^2*D/(2*m))/m) := by
    exact R.trans (by
      dsimp only
      rw [original_actual_scalar_partial_launch_lapse κ ε Y q (d j) hY hPos])
  rw [L,←m2]
  field_simp [hm]

#print axioms original_actual_scalar_partial_launch_lapse
#print axioms original_actual_moving_mixed_matrix_is_rank_template
end SAQG.Sections.Gravity.MaterialGramConnection
