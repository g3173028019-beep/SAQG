import Quiet9Base

/-! In the actual compact chart the compensated meridian varies only the
central phase. Its body current is constant along the axial line. We
also prove that the actual axial body derivative commutes with it. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection.Quiet9
open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietMaterialReference hiding Tangent
open Filter
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 2200
attribute [local irreducible] movingLaboratory movingU movingInv


private theorem central_gens (κ : ℝ) : Commute (T0 κ) t2 ∧ Commute (T0 κ) t3 := by
  constructor
  · change T0 κ * t2 = t2 * T0 κ
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T0,t2,Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm]
  · change T0 κ * t3 = t3 * T0 κ
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T0,t3,mul_comm]

private theorem central_G (κ a θ b : ℝ) : Commute (T0 κ) (G a θ b) := by
  obtain ⟨h₂,h₃⟩ := central_gens κ
  exact (((h₃.smul_right a).exp_right).mul_right ((h₂.smul_right θ).exp_right)).mul_right
    ((h₃.smul_right b).exp_right)

private theorem central_GInv (κ a θ b : ℝ) : Commute (T0 κ) (GInv a θ b) := by
  obtain ⟨h₂,h₃⟩ := central_gens κ
  exact ((h₃.smul_right (-b)).exp_right).mul_right
    (((h₂.smul_right (-θ)).exp_right).mul_right ((h₃.smul_right (-a)).exp_right))

theorem path_U (p : ChartParameters) (y z x : ℝ) :
    movingU p (path p y z x) =
    P0 y * E (T0 p.κ) (C p x) * G (p.k*z) p.θ (p.k*z) := by
  have e := zero_offsets_actual_compact p (0,x,z-p.b*F p x/p.a,y)
  unfold movingU path
  rw [e]
  simp [referenceCompact,cy,centralSource,axialSource,cx,cz,F,C]

theorem z_U (p : ChartParameters) (y z : ℝ) :
    movingU p (atZ y z) = P0 y * G (p.k*z) p.θ (p.k*z) := by
  simpa only [path_zero,C_zero,E_zero,Matrix.mul_one] using path_U p y z 0

theorem w_rate (p : ChartParameters) (y z : ℝ) (hd : p.d ≠ 0) (hh : 0 < p.S0^2-p.d^2) :
    lieRate (movingU p) (movingInv p) (w p) (atZ y z) = meridianFsRate • T0 p.κ := by
  have D := (analytic_z p y z hd hh).compact.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    0 (path_deriv p y z hd hh) (path_zero p y z).symm
  have E' := (E_derivative (T0 p.κ) 0).scomp_of_eq 0
    (source_rates p hd hh).2.1 (C_zero p).symm
  simp only [E_zero,Matrix.one_mul,Function.comp_def] at E'
  let g := G (p.k*z) p.θ (p.k*z)
  have D' := (E'.const_mul (P0 y)).mul_const g
  change HasDerivAt (fun x => movingU p (path p y z x))
    (fderiv ℝ (movingU p) (atZ y z) (w p)) 0 at D
  simp only [path_U] at D
  have rate := D.unique D'
  have hg : T0 p.κ * g = g * T0 p.κ := central_G _ _ _ _
  have inv : movingInv p (atZ y z) * (P0 y * g) = 1 := by
    rw [show P0 y * g = movingU p (atZ y z) from (z_U p y z).symm]
    exact moving_actual_inverse _ _
  unfold lieRate directionalRate
  rw [rate,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc (P0 y),
      hg,← Matrix.mul_assoc (P0 y),← Matrix.mul_assoc,inv,Matrix.one_mul]

theorem z_central (p : ChartParameters) (y : ℝ) (hd : p.d ≠ 0) (hh : 0 < p.S0^2-p.d^2) :
    Commute (T0 p.κ) (lieRate (movingU p) (movingInv p) d2 (atZ y 0)) := by
  let q := atZ y 0
  let a := movingInv p q
  have h0 : a * (P0 y * G 0 p.θ 0) = 1 := by
    have h := moving_actual_inverse p (atZ y 0)
    rw [z_U,mul_zero] at h
    exact h
  have hi : a * P0 y = GInv 0 p.θ 0 := by
    rw [← Matrix.mul_one (a * P0 y),← G_inverse 0 p.θ 0,← Matrix.mul_assoc,
      Matrix.mul_assoc a (P0 y),h0,Matrix.one_mul]
  have hcomm (z : ℝ) : T0 p.κ * (a * movingU p (atZ y z)) =
      (a * movingU p (atZ y z)) * T0 p.κ := by
    rw [z_U,← Matrix.mul_assoc a,hi]
    exact (central_GInv _ _ _ _).mul_right (central_G _ _ _ _)
  have D := (analytic_z p y 0 hd hh).compact.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    0 (atZ_deriv y) rfl
  change HasDerivAt (fun z => movingU p (atZ y z)) (fderiv ℝ (movingU p) q d2) 0 at D
  have L := ((D.const_mul a).const_mul (T0 p.κ))
  have R := (D.const_mul a).mul_const (T0 p.κ)
  simp only [hcomm] at L
  exact L.unique R

theorem compact_wz (p : ChartParameters) (y : ℝ) (hd : p.d ≠ 0) (hh : 0 < p.S0^2-p.d^2) :
    (form p y d2 (w p)).2 = 0 := by
  let J := lieRate (movingU p) (movingInv p)
  have h := analytic_z p y 0 hd hh
  have D := (lieRate_analytic h.compact h.inverse (w p)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    0 (atZ_deriv y) rfl
  change HasDerivAt (fun z => J (w p) (atZ y z)) (fderiv ℝ (J (w p)) (atZ y 0) d2) 0 at D
  have W (z : ℝ) : J (w p) (atZ y z) = meridianFsRate • T0 p.κ := w_rate p y z hd hh
  simp only [W] at D
  have hZ : T0 p.κ * J d2 (atZ y 0) = J d2 (atZ y 0) * T0 p.κ := z_central p y hd hh
  change compactCovRate (J d2 (atZ y 0)) (J (w p) (atZ y 0))
    (fderiv ℝ (J (w p)) (atZ y 0) d2) = 0
  rw [W,D.unique (hasDerivAt_const _ _)]
  simp [compactCovRate,bracket,hZ]

#print axioms compact_wz
end
end SAQG.Sections.Gravity.MaterialGramConnection.Quiet9

