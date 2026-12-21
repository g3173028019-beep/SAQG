import Gravity.MaterialNativeColumnLift
import Quantum.CompactBody

/-! Actual quiet coordinate tangents in the same Cartesian/body frame
as the independent source columns. -/
open Matrix Set Filter
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialRankClosure
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Quantum.MaterialTwelveRows (Vector tangentTriple SourceRange)
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
noncomputable section
set_option maxHeartbeats 1150000

def nativeQuietDirection (t z x y : ℝ) : MovingInput := ((t,x,z,y),0)

theorem quiet_native_straight_deriv (q u : MovingInput) : HasDerivAt (straight q u) u 0 := by
  have h := ((hasDerivAt_id (0:ℝ)).smul_const u).const_add q
  change HasDerivAt (straight q u) (1 • u) 0 at h
  simpa only [one_smul] using h

theorem quiet_native_straight_at_ring (r t z x y s : ℝ) :
    straight (materialRingPoint r,0) (nativeQuietDirection t z x y) s =
    ((s*t,s*x,s*z,r+s*y),0) := by
  simp [straight,materialRingPoint,nativeQuietDirection,mul_comm]

theorem quiet_native_affine_rate (r v : ℝ) :
    HasDerivAt (fun s : ℝ => r+s*v) v 0 := by
  simpa [id_eq] using (((hasDerivAt_id (0:ℝ)).mul_const v).const_add r)

theorem quiet_native_meridian_linear_rates (p : Reference) (R dx : ℝ)
    (hp : SourceRange p) (hR : 0<R)
    (hTube : ∀ u∈Ioo (-R) R, 0<S p.S0 u^2-p.d^2) :
    HasDerivAt (fun s : ℝ => B p.S0 p.d (s*dx)) 0 0 ∧
    HasDerivAt (fun s : ℝ => f p.S0 p.d (s*dx)) 0 0 ∧
    HasDerivAt (fun s : ℝ => Z p.S0 p.d (s*dx)) dx 0 := by
  have hz : (0:ℝ)∈Ioo (-R) R := ⟨by linarith,hR⟩
  have hdx : HasDerivAt (fun s : ℝ => s*dx) dx 0 := by simpa using quiet_native_affine_rate 0 dx
  have h := equator_values p.S0 p.d
  have hB := (B_hasDeriv p.S0 p.d 0 (hTube 0 hz)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hdx (by simp)
  have hf := (f_hasDeriv p.S0 p.d 0 (hTube 0 hz) hp.dpos.ne').hasFDerivAt.comp_hasDerivAt_of_eq
    0 hdx (by simp)
  have hZ := (Z_hasDeriv p.S0 p.d R 0 hz hR hTube).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hdx (by simp)
  change HasDerivAt (fun s => B p.S0 p.d (s*dx)) (dx*B₁ p.S0 p.d 0) 0 at hB
  change HasDerivAt (fun s => f p.S0 p.d (s*dx)) (dx*f₁ p.S0 p.d 0) 0 at hf
  change HasDerivAt (fun s => Z p.S0 p.d (s*dx)) (dx*Z₁ p.S0 p.d 0) 0 at hZ
  rw [h.2.1,mul_zero] at hB
  rw [h.2.2.1,mul_zero] at hf
  rw [h.2.2.2,mul_one] at hZ
  exact ⟨hB,hf,hZ⟩

/-- The actual flat part of every quiet spacetime tangent is the lab part
of the native frame map; this differentiates the source's meridian
functions and genuine arc/polar field, not just the induced metric. -/
theorem quiet_native_lab_tangent_actual (p : Reference) (η R dt dz dx dy : ℝ)
    (hp : SourceRange p) (hR : 0<R)
    (hTube : ∀ u∈Ioo (-R) R, 0<S p.S0 u^2-p.d^2)
    (hF : AnalyticFieldAt (movingLaboratory (physicalQuietParams p η))
      (movingU (physicalQuietParams p η)) (movingInv (physicalQuietParams p η))
      (materialRingPoint p.y,0)) :
    (targetVelocity (movingLaboratory (physicalQuietParams p η))
      (movingU (physicalQuietParams p η)) (movingInv (physicalQuietParams p η))
      (nativeQuietDirection dt dz dx dy) (materialRingPoint p.y,0)).1 =
    (quietNativeToActual η p.y p.θ (tangentTriple p dt dz dx dy)).1 := by
  obtain ⟨hB,hf,hZ⟩ := quiet_native_meridian_linear_rates p R dx hp hR hTube
  let L := p.b*dz-p.a*meridianFsRate*dx
  let τ (s : ℝ) := s*dt
  let ℓ (s : ℝ) := p.b*(s*dz)-p.a*((f p.S0 p.d (s*dx)+Z p.S0 p.d (s*dx))/Real.sqrt 2)
  have hτ : HasDerivAt τ dt 0 := by simpa [τ] using quiet_native_affine_rate 0 dt
  have hℓ : HasDerivAt ℓ L 0 := by
    have hz : HasDerivAt (fun s : ℝ => s*dz) dz 0 := by simpa using quiet_native_affine_rate 0 dz
    have h := (hz.const_mul p.b).fun_sub (((hf.fun_add hZ).div_const (Real.sqrt 2)).const_mul p.a)
    convert h using 1 <;> first | rfl | (simp [L,meridianFsRate,div_eq_mul_inv]; ring)
  have hℓ0 : ℓ 0=0 := by simp [ℓ,f,Z]
  let T (s : ℝ) := Real.cosh η*τ s+Real.sinh η*ℓ s
  let Arc (s : ℝ) := Real.sinh η*τ s+Real.cosh η*ℓ s
  have hT : HasDerivAt T (Real.cosh η*dt+Real.sinh η*L) 0 :=
    (hτ.const_mul _).fun_add (hℓ.const_mul _)
  have hArc : HasDerivAt Arc (Real.sinh η*dt+Real.cosh η*L) 0 :=
    (hτ.const_mul _).fun_add (hℓ.const_mul _)
  have hArc0 : Arc 0=0 := by simp [Arc,τ,hℓ0]
  have hφ := quiet_native_affine_rate p.y dy
  have hc := hArc.cos
  have hs := hArc.sin.const_add 2
  have hRc := hB.fun_mul hφ.cos
  have hRs := hB.fun_mul hφ.sin
  funext i
  let q : MovingInput := (materialRingPoint p.y,0)
  let u := nativeQuietDirection dt dz dx dy
  have hL := (hF.lab i).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    0 (quiet_native_straight_deriv q u) (by simp [straight,q])
  have he : ∀ s : ℝ,
      movingLaboratory (physicalQuietParams p η) (straight q u s) i=
      (![T s,Real.cos (Arc s),2+Real.sin (Arc s),
        B p.S0 p.d (s*dx)*Real.cos (p.y+s*dy),
        B p.S0 p.d (s*dx)*Real.sin (p.y+s*dy)] : Fin 5→ℝ) i := by
    intro s
    rw [quiet_native_straight_at_ring]
    fin_cases i <;> simp [movingLaboratory,movingActualField,physicalQuietParams,ct,cx,cy,cz,
      tSource,arcSource,ℓ,τ,T,Arc]
  have hEv : (fun s => movingLaboratory (physicalQuietParams p η) (straight q u s) i)
      =ᶠ[𝓝 (0:ℝ)] (fun s => (![T s,Real.cos (Arc s),2+Real.sin (Arc s),
        B p.S0 p.d (s*dx)*Real.cos (p.y+s*dy),
        B p.S0 p.d (s*dx)*Real.sin (p.y+s*dy)] : Fin 5→ℝ) i) :=
    Eventually.of_forall he
  have hL' := hL.congr_of_eventuallyEq hEv.symm
  change fderiv ℝ (fun z => movingLaboratory (physicalQuietParams p η) z i) q u=_
  fin_cases i
  · exact hL'.unique hT
  · simpa [quietNativeToActual,tangentTriple,hArc0] using hL'.unique hc
  · simpa [quietNativeToActual,tangentTriple,hArc0,L,boostedLong] using hL'.unique hs
  · simpa [quietNativeToActual,tangentTriple,SAQG.Quantum.MaterialTwelveRows.B0,
      mul_assoc,mul_comm,mul_left_comm] using hL'.unique hRc
  · simpa [quietNativeToActual,tangentTriple,SAQG.Quantum.MaterialTwelveRows.B0,
      mul_assoc,mul_comm,mul_left_comm] using hL'.unique hRs

#print axioms quiet_native_lab_tangent_actual
end
end SAQG.Sections.Gravity.MaterialGramConnection

