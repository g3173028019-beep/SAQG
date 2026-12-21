import Dynamics.FractionsSpinPreparation
import Dynamics.FractionsJacobiSpectral
import Dynamics.FractionsAxialSpectrum

/-! Exact first edge of the original positive finite prepared law.
The original atom is kept; all eigen-gaps of the residual Jacobi
register lie strictly above it, even though the measured residual
need not have a gap. The two spin readouts use their original d=N+1. -/
namespace SAQG.Full.Dynamics.Fractions
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1200000

def finiteGapRegister (J : JacobiCoefficients) (R : ℕ) (y₀ cStar : ℝ) : Option (Fin R)→ℝ
  | none => y₀
  | some i => jacobiGap J R (y₀+cStar) cStar i

def finiteSupportWeights (J : JacobiCoefficients) (R : ℕ) (hR : 0<R)
    (p₀ : ℝ) : Option (Fin R)→ℝ
  | none => p₀
  | some i => (1-p₀)*jacobiWeights J R hR i

private theorem symmetricExposure_minimum {N : ℕ} (k : Fin (N+1)) :
    symmetricExposure (0:Fin (N+1))≤symmetricExposure k := by
  unfold symmetricExposure
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp

private theorem symmetricExposure_strict_minimum {N : ℕ} (k : Fin (N+1))
    (hk : k≠0) : symmetricExposure (0:Fin (N+1))<symmetricExposure k := by
  unfold symmetricExposure
  apply div_lt_div_of_pos_right _ (by positivity)
  have hk₀ : 0<k.val := Nat.pos_of_ne_zero (fun e => hk (Fin.ext e))
  have hkR : 0<(k.val:ℝ) := by exact_mod_cast hk₀
  simp only [Fin.val_zero,Nat.cast_zero,zero_add]
  linarith

theorem actual_prepared_rigid_first_edge
    {μ : Measure ℝ} (A : MeasuredJacobi μ)
    (support : ∀ᵐ t ∂μ,t∈Ioo (0:ℝ) 1) (R : ℕ) (hR : 0<R)
    (active : ∀ j : Fin R,A.active j.val)
    (NA NB : ℕ) (M p₀ y₀ cStar x a b : ℝ) (hD : 0<y₀+cStar) (ha : 0<a) (hb : 0<b) :
    let I := Option (Fin R)×Fin (NA+1)×Fin (NB+1)
    let z : I→ℝ := fun k => finiteGapRegister A.J R y₀ cStar k.1+x+
      a*symmetricExposure k.2.1+b*symmetricExposure k.2.2
    let w : I→ℝ := fun k => finiteSupportWeights A.J R hR p₀ k.1 /
      (((NA:ℝ)+1)*((NB:ℝ)+1))
    let s₁ := 4*(y₀+x+a/(2*((NA:ℝ)+1))+b/(2*((NB:ℝ)+1)))
    ∀ᶠ s in 𝓝[>] s₁,finiteRigidAxialSpectrum M a b w z s=
      ((M*a*b*p₀)/(8*Real.pi*((NA:ℝ)+1)*((NB:ℝ)+1)))*(Real.sqrt (1-s₁/s))⁻¹ := by
  classical
  intro I z w s₁
  let key : I := (none,0,0)
  have hy (j : Fin R) :
      y₀<finiteGapRegister A.J R y₀ cStar (some j) :=
    A.jacobiGap_strict_above_atom support R active j y₀ cStar hD
  have hlt : ∀ k≠key,z key<z k := by
    rintro ⟨o,i,j⟩ hne
    have hai := mul_le_mul_of_nonneg_left (symmetricExposure_minimum i) ha.le
    have hbj := mul_le_mul_of_nonneg_left (symmetricExposure_minimum j) hb.le
    cases o with
    | some s =>
        change y₀+x+a*symmetricExposure (0:Fin (NA+1))+b*symmetricExposure (0:Fin (NB+1))<
          finiteGapRegister A.J R y₀ cStar (some s)+x+a*symmetricExposure i+b*symmetricExposure j
        linarith only [hy s,hai,hbj]
    | none =>
        change y₀+x+a*symmetricExposure (0:Fin (NA+1))+b*symmetricExposure (0:Fin (NB+1))<
          y₀+x+a*symmetricExposure i+b*symmetricExposure j
        by_cases hi : i=0
        · have hj : j≠0 := by intro hj; exact hne (by simp [key,hi,hj])
          have hJ := mul_lt_mul_of_pos_left (symmetricExposure_strict_minimum j hj) hb
          rw [hi]
          linarith only [hJ]
        · have hI := mul_lt_mul_of_pos_left (symmetricExposure_strict_minimum i hi) ha
          linarith only [hI,hbj]
  have hs : s₁=4*z key := by
    dsimp only [s₁,z,key,finiteGapRegister,symmetricExposure,Fin.val_zero,Nat.cast_zero,zero_add]
    have ha' : (NA:ℝ)+1≠0 := by positivity
    have hb' : (NB:ℝ)+1≠0 := by positivity
    field_simp [ha',hb']
    ring
  rw [hs]
  filter_upwards [finiteRigidAxialSpectrum_first_edge M a b w z key hlt] with s he
  rw [he]
  congr 1
  dsimp only [w,key,finiteSupportWeights]
  field_simp [Real.pi_ne_zero,show (NA:ℝ)+1≠0 by positivity, show (NB:ℝ)+1≠0 by positivity]

#print axioms actual_prepared_rigid_first_edge
end
end SAQG.Full.Dynamics.Fractions
