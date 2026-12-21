import Gravity.MaterialQuietActualAngular

/-! The actual covariant second forms of two quiet radial/axial
directions remain in the block subalgebra. Their off-block traces
vanish by the exact zero-offset source factorization. -/
open Matrix Filter
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
noncomputable section
set_option maxHeartbeats 1450000

private theorem block_Et3 (a : ℝ) : Block (E t3 a) := by
  rw [t3,E_diagonal]
  exact diag_block _

private theorem block_Et2 (a : ℝ) : Block (E t2 a) := by
  rw [t2_rotation]
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [lower] at *

private theorem block_ET0 (κ a : ℝ) : Block (E (T0 κ) a) := by
  rw [T0,E_diagonal]
  exact diag_block _

theorem literal_G_block (a θ b : ℝ) : Block (G a θ b) :=
  block_mul (block_mul (block_Et3 a) (block_Et2 θ)) (block_Et3 b)

theorem literal_GInv_block (a θ b : ℝ) : Block (GInv a θ b) :=
  block_mul (block_Et3 (-b)) (block_mul (block_Et2 (-θ)) (block_Et3 (-a)))

private theorem block_derivative_of_eventually {F : ℝ→M3} {A : M3} {s : ℝ}
    (hF : HasDerivAt F A s) (h : ∀ᶠ w : ℝ in 𝓝 s, Block (F w)) : Block A := by
  intro i j hij
  let L := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
  have hD := L.hasFDerivAt.comp_hasDerivAt s hF
  have h0 : (fun w => (F w) i j)=ᶠ[𝓝 s] fun _ => 0 :=
    h.mono (fun _ hw => hw i j hij)
  change HasDerivAt (fun w => (F w) i j) (A i j) s at hD
  rw [← hD.deriv,h0.deriv_eq,(hasDerivAt_const s (0:ℂ)).deriv]

private def BquietInv (p : ChartParameters) (x z : ℝ) : M3 :=
  let a := p.k*axialSource p ((0,x,z,0),0)
  GInv a p.θ a * E (T0 p.κ) (-centralSource p ((0,x,z,0),0))

private theorem block_BquietInv (p : ChartParameters) (x z : ℝ) :
    Block (BquietInv p x z) := block_mul (literal_GInv_block _ _ _) (block_ET0 _ _)

private theorem block_Bquiet (p : ChartParameters) (x z : ℝ) :
    Block (literalQuietB p x z) := block_mul (block_ET0 _ _) (literal_G_block _ _ _)

private theorem Bquiet_right_inverse (p : ChartParameters) (x z : ℝ) :
    literalQuietB p x z*BquietInv p x z=1 := by
  unfold literalQuietB BquietInv
  dsimp only
  simp only [Matrix.mul_assoc]
  rw [←Matrix.mul_assoc (G _ _ _) (GInv _ _ _),G_inverse,Matrix.one_mul,E_cancel]

private theorem literal_middle_BquietInv (p : ChartParameters) (t x z y : ℝ) :
    movingInv p ((t,x,z,y),0)*P0 y=BquietInv p x z := by
  let C := movingInv p ((t,x,z,y),0)*P0 y
  let B := literalQuietB p x z
  let D := BquietInv p x z
  calc
    C=C*1 := (Matrix.mul_one _).symm
    _=C*(B*D) := by rw [Bquiet_right_inverse p x z]
    _=(C*B)*D := (Matrix.mul_assoc _ _ _).symm
    _=D := by rw [show C*B=1 from literal_quiet_inv_body p t x z y,Matrix.one_mul]

theorem literal_quiet_transverse_body_is_block (p : ChartParameters) (t x z y dz dx : ℝ)
    (h : AnalyticAt ℝ (movingU p) ((t,x,z,y),0)) :
    Block (lieRate (movingU p) (movingInv p) (nativeQuietDirection 0 dz dx 0) ((t,x,z,y),0)) := by
  let q : MovingInput := ((t,x,z,y),0)
  let v := nativeQuietDirection 0 dz dx 0
  let L := straight q v
  let B (s : ℝ) := P0Inverse y*movingU p (L s)
  let I := movingInv p
  have hL : L 0=q := by simp [L,straight]
  have hD := (h.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (quiet_native_straight_deriv q v) hL.symm).const_mul (P0Inverse y)
  have hB : ∀ᶠ s : ℝ in 𝓝 0, Block (B s) := by
    filter_upwards with s
    have hl : L s=((t,x+s*dx,z+s*dz,y),0) := by
      simpa only [mul_zero,add_zero] using literal_quiet_straight t x z y 0 dz dx 0 s
    change Block (P0Inverse y*movingU p (L s))
    rw [hl,literal_quiet_compact_separated,←Matrix.mul_assoc,(actual_inverse y).1,Matrix.one_mul]
    exact block_Bquiet p _ _
  have HB : Block (P0Inverse y*fderiv ℝ (movingU p) q v) := block_derivative_of_eventually hD hB
  have HC : Block (I q*P0 y) := by
    rw [show I q*P0 y=BquietInv p x z from literal_middle_BquietInv p t x z y]
    exact block_BquietInv p x z
  have he : (I q*P0 y)*(P0Inverse y*fderiv ℝ (movingU p) q v)=I q*fderiv ℝ (movingU p) q v := by
    rw [Matrix.mul_assoc,←Matrix.mul_assoc (P0 y),(actual_inverse y).2,Matrix.one_mul]
  change Block (I q*fderiv ℝ (movingU p) q v)
  rw [←he]
  exact block_mul HC HB

theorem actual_quiet_transverse_second_is_block
    (p : ChartParameters) (t x z y dz dx ez ex : ℝ)
    (hF : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) ((t,x,z,y),0)) :
    let q : MovingInput := ((t,x,z,y),0)
    let u := nativeQuietDirection 0 dz dx 0
    let v := nativeQuietDirection 0 ez ex 0
    Block ((secondForm (movingLaboratory p) (movingU p) (movingInv p) u v q).2) := by
  dsimp only
  let q : MovingInput := ((t,x,z,y),0)
  let u := nativeQuietDirection 0 dz dx 0
  let v := nativeQuietDirection 0 ez ex 0
  let L := straight q u
  let U := movingU p
  let I := movingInv p
  let X := lieRate U I u
  let Y := lieRate U I v
  have hL : L 0=q := by simp [L,straight]
  have hnear : ∀ᶠ s : ℝ in 𝓝 0, AnalyticAt ℝ U (L s) := by
    have ht := (quiet_native_straight_deriv q u).continuousAt.tendsto
    rw [show straight q u 0=q from hL] at ht
    exact ht.eventually hF.compact.eventually_analyticAt
  have hN : ∀ᶠ s : ℝ in 𝓝 0, Block (Y (L s)) := by
    filter_upwards [hnear] with s hs
    have hl : L s=((t,x+s*dx,z+s*dz,y),0) := by
      simpa only [mul_zero,add_zero] using literal_quiet_straight t x z y 0 dz dx 0 s
    change Block (lieRate U I v (L s))
    rw [hl] at hs ⊢
    exact literal_quiet_transverse_body_is_block p t (x+s*dx) (z+s*dz) y ez ex hs
  have hD := ((lieRate_analytic hF.compact hF.inverse v).differentiableAt.hasFDerivAt).comp_hasDerivAt_of_eq
    0 (quiet_native_straight_deriv q u) hL.symm
  have hB : Block (fderiv ℝ Y q u) := block_derivative_of_eventually hD hN
  have hx : Block (X q) := literal_quiet_transverse_body_is_block p t x z y dz dx hF.compact
  have hy : Block (Y q) := literal_quiet_transverse_body_is_block p t x z y ez ex hF.compact
  change Block (compactCovRate (X q) (Y q) (fderiv ℝ Y q u))
  intro i j hij
  unfold compactCovRate bracket
  simp [hB i j hij,block_mul hx hy i j hij,block_mul hy hx i j hij]

#print axioms literal_quiet_transverse_body_is_block
#print axioms actual_quiet_transverse_second_is_block
end
end SAQG.Sections.Gravity.MaterialGramConnection
