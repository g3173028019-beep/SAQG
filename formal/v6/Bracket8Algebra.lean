import Gravity.ADM
import Mathlib.LinearAlgebra.Matrix.Trace

/-! §8.6. Coordinate matrix calculation at an arbitrary point of a spatial
cut. The momentum is contravariant of density weight one. Its lower-index
form is q P q and its trace is tr(q P). The input spatial curvature
variation is spelled out below, including the lapse derivatives. -/
namespace SAQG.Sections.Gravity.CompactADM
open Matrix
noncomputable section
set_option maxHeartbeats 2400000
abbrev I := Fin 3
abbrev Mat := Matrix I I ℝ

/-- f = F sqrt(det q), λ = 1/2 for the Einstein normal generator. -/
def normalDensity (q P : Mat) (f lam R N : ℝ) : ℝ :=
  N*((trace (q*P*q*P)-lam*(trace (q*P))^2)/f-f*R)

def momentumEuler (q P : Mat) (f lam N : ℝ) : Mat :=
  (2*N/f) • (q*P*q-(lam*trace (q*P)) • q)

theorem momentum_variation (q P Z : Mat) (f lam R N : ℝ) :
    HasDerivAt (fun s : ℝ=>normalDensity q (P+s • Z) f lam R N)
      (trace (momentumEuler q P f lam N * Z)) 0 := by
  let b := trace (q*P*q*Z)
  let c := trace (q*Z*q*Z)
  let t := trace (q*P)
  let u := trace (q*Z)
  have cross : trace (q*Z*q*P)=b := by
    unfold b
    rw [Matrix.mul_assoc (q*Z),Matrix.trace_mul_comm (q*Z),←Matrix.mul_assoc]
  have eq : (fun s : ℝ=>normalDensity q (P+s • Z) f lam R N)=
      fun s=>N*((trace (q*P*q*P)+2*s*b+s^2*c-lam*(t+s*u)^2)/f-f*R) := by
    funext s
    unfold normalDensity
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,trace_add,trace_smul,
      smul_eq_mul,cross]
    unfold t u b c
    ring
  rw [eq]
  have d := (hasDerivAt_id' (0:ℝ))
  have L := (((((hasDerivAt_const (0:ℝ) (trace (q*P*q*P))).add
    ((d.const_mul 2).mul_const b)).add ((d.pow 2).mul_const c)).sub
    ((((d.mul_const u).const_add t).pow 2).const_mul lam)).div_const f)
  convert (L.sub_const (f*R)).const_mul N using 1
  unfold momentumEuler
  simp only [Matrix.smul_mul,Matrix.sub_mul,trace_sub,trace_smul,smul_eq_mul]
  unfold t u b c
  ring

/-- H = D_i D_j N, u = q⁻¹. A collects every term of δH/δq
multiplying the undifferentiated lapse. It can depend on the fields. -/
def curvatureLapse (u H : Mat) : Mat := trace (u*H) • u - u*H*u
def metricEuler (A u H : Mat) (f N : ℝ) : Mat := N • A + f • curvatureLapse u H

def canonicalPairing (q u P A HN HM : Mat) (f lam N M : ℝ) : ℝ :=
  trace (metricEuler A u HN f N * momentumEuler q P f lam M) -
  trace (metricEuler A u HM f M * momentumEuler q P f lam N)

theorem trace_cancellation (q u P H : Mat) (lam : ℝ)
    (qu : q*u=1) (uq : u*q=1) :
    trace (curvatureLapse u H * (q*P*q-(lam*trace (q*P)) • q)) =
      -trace (H*P)+(1-2*lam)*trace (q*P)*trace (u*H) := by
  have e1 : trace (u*(q*P*q))=trace (q*P) := by
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc,uq,Matrix.one_mul,trace_mul_comm]
  have e2 : trace (u*H*u*(q*P*q))=trace (H*P) := by
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc,Matrix.mul_assoc (u*H) u q,uq,Matrix.mul_one,
      trace_mul_comm _ q,←Matrix.mul_assoc,←Matrix.mul_assoc,qu,Matrix.one_mul]
  have e3 : trace (u*H*u*q)=trace (u*H) := by rw [Matrix.mul_assoc,uq,Matrix.mul_one]
  have e4 : trace (u*q)=3 := by rw [uq,trace_one]; norm_num [I]
  unfold curvatureLapse
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,trace_sub,trace_smul,
    smul_eq_mul,e1,e2,e3,e4]
  ring

theorem antisymmetrized_pairing (q u P A HN HM : Mat) (f lam N M : ℝ)
    (qu : q*u=1) (uq : u*q=1) (hf : f≠0) :
    canonicalPairing q u P A HN HM f lam N M =
      2*(N*trace (HM*P)-M*trace (HN*P)
        -(1-2*lam)*trace (q*P)*(N*trace (u*HM)-M*trace (u*HN))) := by
  unfold canonicalPairing metricEuler momentumEuler
  simp only [Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul,trace_smul,trace_add,smul_eq_mul,
    trace_cancellation q u P HN lam qu uq,trace_cancellation q u P HM lam qu uq]
  field_simp
  ring

theorem einstein_pairing (q u P A HN HM : Mat) (f N M : ℝ)
    (qu : q*u=1) (uq : u*q=1) (hf : f≠0) :
    canonicalPairing q u P A HN HM f (1/2) N M =
      2*(N*trace (HM*P)-M*trace (HN*P)) := by
  rw [antisymmetrized_pairing _ _ _ _ _ _ _ _ _ _ qu uq hf]
  ring

#print axioms momentum_variation
#print axioms trace_cancellation
#print axioms antisymmetrized_pairing
#print axioms einstein_pairing
end
end SAQG.Sections.Gravity.CompactADM
