import Gravity.MaterialQuietActualMixed
import Gravity.MaterialQuietXZCompact
import Gravity.MaterialLiteralYYRow

/-! The actual first two mixed angular cross rows on native off-block
columns, in the same ambient target as the material CK matrix. -/
open Matrix
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
noncomputable section
set_option maxHeartbeats 1050000

private theorem bracket_native_conjugation (B C X Y : M3) (h : B*C=1) :
    bracket (C*X*B) (C*Y*B)=C*bracket X Y*B := by
  have hm (W V : M3) : (C*W*B)*(C*V*B)=C*(W*V)*B := by
    calc
      _ = C*W*(B*C)*V*B := by simp only [Matrix.mul_assoc]
      _ = _ := by simp [h,Matrix.mul_assoc]
  rw [bracket,hm,hm,bracket,Matrix.mul_sub,Matrix.sub_mul]

def actualOffBlockColumn (p : ChartParameters) (R : M3) : Tangent :=
  (0,GInv 0 p.θ 0*R*G 0 p.θ 0)

private theorem lower_offblock_compact_only (κ : ℝ) (N B : M3) (w : Laboratory) :
    targetPair κ (0,N) (w,B)=pair κ N B := by
  simp [targetPair,laboratoryPair]

private theorem true_lower_native_compact (p : ChartParameters) (K J R : M3) :
    -2*pair p.κ (GInv 0 p.θ 0*R*G 0 p.θ 0)
      ((-1/2:ℝ) • bracket (GInv 0 p.θ 0*K*G 0 p.θ 0)
        (GInv 0 p.θ 0*J*G 0 p.θ 0))=pair p.κ (bracket K J) R := by
  have h := G_inverse 0 p.θ 0
  rw [pair_smul_right,bracket_native_conjugation _ _ _ _ h,pair_conjugation p.κ _ _ _ _ h,
    pair_symm p.κ R]
  ring

/-- Exact coefficients of the two source mixed angular rows, read
directly by lowering true covariant second forms on the physical
off-block controls. In particular there is no row formula assumed. -/
theorem actual_quiet_offblock_mixed_spatial_rows (p : ChartParameters) (y : ℝ)
    (hd : p.d≠0) (hB : 0<p.S0^2-p.d^2)
    (hA : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (materialRingPoint y,0))
    (R : M3) :
    let q : MovingInput := (materialRingPoint y,0)
    let N := actualOffBlockColumn p R
    let u := nativeQuietDirection 0 0 1 0
    let w := nativeQuietDirection 0 1 0 0
    let v := nativeQuietDirection 0 0 0 1
    (-2:ℝ)*targetPair p.κ N (secondForm (movingLaboratory p) (movingU p) (movingInv p) u v q)=
      pair p.κ (bracket (Kx p.κ p.k p.θ (shearRate p.a p.b)) (J y)) R ∧
    (-2:ℝ)*targetPair p.κ N (secondForm (movingLaboratory p) (movingU p) (movingInv p) w v q)=
      pair p.κ (bracket (Kz p.k p.θ) (J y)) R := by
  dsimp only
  let q : MovingInput := (materialRingPoint y,0)
  let v := nativeQuietDirection 0 0 0 1
  let u := nativeQuietDirection 0 0 1 0
  let w := nativeQuietDirection 0 1 0 0
  let L := movingLaboratory p
  let U := movingU p
  let I := movingInv p
  have h1 := actual_quiet_spatial_angular_compact_second p 0 0 0 y 0 1 hA
  have h2 := actual_quiet_spatial_angular_compact_second p 0 0 0 y 1 0 hA
  dsimp only at h1 h2
  have hJ := literal_quiet_angular_compact_current p y hA.compact
  obtain ⟨hX,hZ⟩ := literal_quiet_transverse_compact_currents p y hd hB hA.compact
  change (secondForm L U I u v q).2=(-1/2:ℝ) • bracket (lieRate U I u q) (lieRate U I v q) at h1
  change (secondForm L U I w v q).2=(-1/2:ℝ) • bracket (lieRate U I w q) (lieRate U I v q) at h2
  change lieRate U I v q=_ at hJ
  change lieRate U I u q=_ at hX
  change lieRate U I w q=_ at hZ
  rw [hJ,hX] at h1
  rw [hJ,hZ] at h2
  constructor
  · change -2*targetPair p.κ (0,GInv 0 p.θ 0*R*G 0 p.θ 0)
      ((secondForm L U I u v q).1,(secondForm L U I u v q).2)=_
    rw [lower_offblock_compact_only,h1]
    exact true_lower_native_compact p _ _ _
  · change -2*targetPair p.κ (0,GInv 0 p.θ 0*R*G 0 p.θ 0)
      ((secondForm L U I w v q).1,(secondForm L U I w v q).2)=_
    rw [lower_offblock_compact_only,h2]
    exact true_lower_native_compact p _ _ _

#print axioms actual_quiet_offblock_mixed_spatial_rows
end
end SAQG.Sections.Gravity.MaterialGramConnection
