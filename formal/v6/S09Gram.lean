import S09Arc

/-! Linearize all six true spatial Gram forcings, including the full
compact target curvature. No prescribed first derivative of B_tt. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection.S09
open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open Filter
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2200


def Vanishes (f : ℝ → ℝ) : Prop := f 0 = 0 ∧ HasDerivAt f 0 0

theorem pair_deriv (κ : ℝ) {X Y : ℝ→Tangent} {A B : Tangent}
    (hX : HasDerivAt X A 0) (hY : HasDerivAt Y B 0) :
    HasDerivAt (fun ε=>targetPair κ (X ε) (Y ε))
      (targetPair κ A (Y 0)+targetPair κ (X 0) B) 0 := by
  let pr (i : Fin 5) : Tangent→L[ℝ]ℝ :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 5=>ℝ) i).comp (ContinuousLinearMap.fst ℝ Laboratory M3)
  have G : HasDerivAt (fun e => (X e).2) A.2 0 :=
    (ContinuousLinearMap.snd ℝ Laboratory M3).hasFDerivAt.comp_hasDerivAt 0 hX
  have H : HasDerivAt (fun e => (Y e).2) B.2 0 :=
    (ContinuousLinearMap.snd ℝ Laboratory M3).hasFDerivAt.comp_hasDerivAt 0 hY
  exact ordinary_laboratory_pair_derivative κ (J:=0)
    (fun i => (pr i).hasFDerivAt.comp_hasDerivAt 0 hX)
    (fun i => (pr i).hasFDerivAt.comp_hasDerivAt 0 hY)
    (by simp only [bracket,Matrix.zero_mul,Matrix.mul_zero,sub_zero,smul_zero]; exact G)
    (by simp only [bracket,Matrix.zero_mul,Matrix.mul_zero,sub_zero,smul_zero]; exact H)

theorem compact_curvature_silent (κ : ℝ) (u w : Tangent) {v : ℝ → Tangent} {d : Tangent}
    (hv : HasDerivAt v d 0) (hz : (v 0).2=0) :
    Vanishes (fun e => targetPair κ (targetCurvature (v e) u (v e)) w) := by
  have h : HasDerivAt (fun e => (v e).2) d.2 0 :=
    (ContinuousLinearMap.snd ℝ Laboratory M3).hasFDerivAt.comp_hasDerivAt 0 hv
  have A := ((h.mul_const u.2).fun_sub (h.const_mul u.2))
  have C := (A.fun_mul h).fun_sub (h.fun_mul A)
  have C' : HasDerivAt (fun e => bracket (bracket (v e).2 u.2) (v e).2) 0 0 := by
    simp only [hz,Matrix.zero_mul,Matrix.mul_zero,sub_zero,zero_add] at C
    exact C
  have D : HasDerivAt (fun e => targetCurvature (v e) u (v e)) 0 0 := by
    have G := C'.const_smul (-1/4:ℝ)
    rw [smul_zero] at G
    exact (hasDerivAt_const (0:ℝ) (0:Laboratory)).prodMk G
  have z : targetCurvature (v 0) u (v 0) = 0 := by
    simp [targetCurvature,bracket,hz]
  constructor
  · dsimp only
    rw [z]
    exact (targetLowering κ w).map_zero
  · have H := (targetLowering κ w).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 D
    change HasDerivAt (fun e => targetPair κ (targetCurvature (v e) u (v e)) w) ((targetLowering κ w) 0) 0 at H
    rw [map_zero] at H
    exact H

/-- Native first-jet data at a quiet spatial cut. v and m are the actual
time and mixed coordinate derivatives. d and dm are their amplitude
derivatives. Width vanishing pertains to the launch and its spatial jet,
not to the requested acceleration. -/
structure Launch (p : ChartParameters) where
  x : Spacetime
  s : Fin 3 → MI
  v : ℝ → MI
  m : Fin 3 → ℝ → MI
  d : MI
  dm : Fin 3 → MI
  a0 : p.a ≠ 0
  norm : p.a^2+p.b^2=1
  hF : field p (x,0)
  phase : AnalyticAt ℝ (actualCircularArcPhase p) (x,0)
  quietSpace : ∀ i, (s i).2=0
  v0 : v 0=T
  m0 : ∀ i, m i 0=0
  dv : HasDerivAt v d 0
  dmi : ∀ i, HasDerivAt (m i) (dm i) 0
  dW : d.2 2=0
  dmW : ∀ i, (dm i).2 2=0

namespace Launch
variable {p : ChartParameters} (b : Launch p)
abbrev q := ((b.x,0):MI)
def jet (e : ℝ) : LowerCKJet := ⟨b.q,b.v e,b.s,fun _ _=>0,fun i=>b.m i e⟩
def a := phaseRate p b.q b.d
def l (i : Fin 3) := phaseRate p b.q (b.s i)
def speed (e : ℝ) := -(Real.sinh p.η)^2 + e * (-(2 * Real.sinh p.η * b.a))
def candidate (e : ℝ) := b.speed e • N p b.q
def V (e : ℝ) := vel p b.q (b.v e)
def M (i : Fin 3) (e : ℝ) := actualLowerMixed p (b.jet e) i
def M' (i : Fin 3) := vel p b.q (b.dm i) + form p b.q b.d (b.s i)
def S (i : Fin 3) := vel p b.q (b.s i)

theorem noWidth (i : Fin 3) : (b.s i).2 2=0 := by rw [b.quietSpace]; rfl

theorem zeroCompact : (b.V 0).2 = 0 := by
  unfold V
  rw [b.v0]
  change (targetVelocity (movingLaboratory p) (movingU p) (movingInv p) T b.q).2 = 0
  rw [original_actual_quiet_time_velocity_vector p b.q b.a0 b.norm b.hF]
  rfl

theorem vDeriv : HasDerivAt b.V (vel p b.q b.d) 0 :=
  (vel p b.q).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 b.dv

theorem mDeriv (i : Fin 3) : HasDerivAt (b.M i) (b.M' i) 0 :=
  ((vel p b.q).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (b.dmi i)).fun_add
    ((formLin p b.q (b.s i)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 b.dv)

theorem mZero (i : Fin 3) : b.M i 0 = (-(Real.sinh p.η*b.l i)) • N p b.q := by
  change vel p b.q (b.m i 0) + form p b.q (b.v 0) (b.s i) = _
  rw [b.m0,b.v0,map_zero,zero_add,symmForm p b.hF]
  unfold form
  rw [original_actual_quiet_time_second_form_full_width p b.q _ b.a0 b.norm b.hF b.phase (b.noWidth i)]
  simp [literalQuietArcRadius,q,l,phaseRate,N]

theorem mPrimeWidth (i : Fin 3) :
    targetPair p.κ (b.M' i) (N p b.q) = -(b.a*b.l i) := by
  rw [M',targetPair_add_left,(arc_velocity p b.q b.phase _).1,b.dmW,
    arc_second p b.q b.hF b.phase,zero_add]
  simp [R,literalQuietArcRadius,q,a,l]

theorem sWidth (i j : Fin 3) :
    targetPair p.κ (N p b.q) (actualLowerSpatial p (b.jet 0) i j) = -(b.l i*b.l j) := by
  change targetPair p.κ _ (vel p b.q 0 + form p b.q (b.s i) (b.s j)) = _
  rw [map_zero,zero_add,targetPair_symm,arc_second p b.q b.hF b.phase]
  simp [R,literalQuietArcRadius,q,l]

theorem speedDeriv : HasDerivAt b.speed (-(2 * Real.sinh p.η * b.a)) 0 := by
  unfold speed
  simpa only [id_eq,one_mul] using
    ((hasDerivAt_id (0:ℝ)).mul_const (-(2 * Real.sinh p.η * b.a))).const_add (-(Real.sinh p.η)^2)

theorem gram (i j : Fin 3) :
    Vanishes (fun e => (2*targetPair p.κ (b.M i e) (b.M j e) +
      2*targetPair p.κ (targetCurvature (b.V e) (b.S i) (b.V e)) (b.S j)) -
      2*targetPair p.κ (b.candidate e) (actualLowerSpatial p (b.jet e) i j)) := by
  have C := compact_curvature_silent p.κ (b.S i) (b.S j) b.vDeriv b.zeroCompact
  have k (e : ℝ) : targetPair p.κ (b.candidate e) (actualLowerSpatial p (b.jet e) i j) =
      b.speed e * (-(b.l i*b.l j)) := by
    rw [candidate,pairL]
    exact congrArg (b.speed e * ·) (b.sWidth i j)
  simp_rw [k]
  constructor
  · have Z := C.1
    dsimp only at Z ⊢
    rw [Z,b.mZero,b.mZero,pairL,pairR,width_unit]
    unfold speed
    ring
  · have D := (((pair_deriv p.κ (b.mDeriv i) (b.mDeriv j)).const_mul 2).fun_add
      (C.2.const_mul 2)).fun_sub ((b.speedDeriv.mul_const (-(b.l i*b.l j))).const_mul 2)
    rw [b.mZero,b.mZero,pairL,pairR,targetPair_symm p.κ (N p b.q) (b.M' j),
      b.mPrimeWidth,b.mPrimeWidth] at D
    convert D using 1
    ring

#print axioms gram
end Launch
end
end SAQG.Sections.Gravity.MaterialGramConnection.S09
