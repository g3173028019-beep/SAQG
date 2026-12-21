import Dynamics.FractionsFiniteEdge
import Dynamics.FractionsSection19

/-! The exact prepared spectrum and static estimate use the same
finite joint population. No spectral weights or loads are refitted
when converting its positive inertia to the reciprocal quadrature. -/
namespace SAQG.Full.Dynamics.Fractions
open Set Filter MeasureTheory
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000

def finitePreparedRigidAxial (J : JacobiCoefficients) (R : ℕ) (hR : 0<R) (NA NB : ℕ)
    (M p₀ y₀ cStar x a b s : ℝ) : ℝ :=
  let I := Option (Fin R)×Fin (NA+1)×Fin (NB+1)
  let z : I→ℝ := fun k => finiteGapRegister J R y₀ cStar k.1+x+
    a*symmetricExposure k.2.1+b*symmetricExposure k.2.2
  let w : I→ℝ := fun k => finiteSupportWeights J R hR p₀ k.1 /
    (((NA:ℝ)+1)*((NB:ℝ)+1))
  finiteRigidAxialSpectrum M a b w z s

private theorem midpointFin {N : ℕ} (f : ℝ→ℝ) :
    midpointAverage (N+1) f=(∑ r : Fin (N+1),f (symmetricExposure r))/((N:ℝ)+1) := by
  unfold midpointAverage symmetricExposure midpointFraction
  simp only [Nat.cast_add,Nat.cast_one]
  rw [Fin.sum_univ_eq_sum_range (fun r : ℕ => f (((r:ℝ)+1/2)/((N:ℝ)+1)))]

private theorem twoMidpoint_add (dA dB : ℕ) (f g : ℝ→ℝ→ℝ) :
    twoMidpointAverage dA dB (fun u v => f u v+g u v)=
      twoMidpointAverage dA dB f+twoMidpointAverage dA dB g := by
  simp only [twoMidpointAverage,midpointAverage,Finset.sum_add_distrib,add_div]

private theorem twoMidpoint_mul (dA dB : ℕ) (r : ℝ) (f : ℝ→ℝ→ℝ) :
    twoMidpointAverage dA dB (fun u v => r*f u v)=r*twoMidpointAverage dA dB f := by
  simp only [twoMidpointAverage,midpointAverage,←Finset.mul_sum,mul_div_assoc]

theorem finitePreparedRigidAxial_inertia (J : JacobiCoefficients) (R : ℕ) (hR : 0<R)
    (NA NB : ℕ) (M p₀ y₀ cStar x a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hw : 0<y₀+x)
    (hGap : ∀ i : Fin R,y₀≤jacobiGap J R (y₀+cStar) cStar i) :
    (∫ s in Ioi 0,finitePreparedRigidAxial J R hR NA NB M p₀ y₀ cStar x a b s/(2*Real.pi*s^2))=
      (M*a*b/(32*Real.pi^2))*normalizedSection19Finite J R hR (NA+1) (NB+1) p₀ y₀ cStar x a b := by
  classical
  let I := Option (Fin R)×Fin (NA+1)×Fin (NB+1)
  let y := finiteGapRegister J R y₀ cStar
  let W := finiteSupportWeights J R hR p₀
  let z : I→ℝ := fun k => y k.1+x+a*symmetricExposure k.2.1+b*symmetricExposure k.2.2
  let w : I→ℝ := fun k => W k.1/(((NA:ℝ)+1)*((NB:ℝ)+1))
  let G := fun u v => ∑ k : Option (Fin R),W k/(y k+x+a*u+b*v)
  have hY (k : Option (Fin R)) : y₀≤y k := by
    cases k with
    | none => exact le_rfl
    | some i => exact hGap i
  have hZ (k : I) : 0<z k := by
    dsimp only [z]
    linarith only [hw,hY k.1,mul_nonneg ha (symmetricExposure_is_strict k.2.1).1.le,
      mul_nonneg hb (symmetricExposure_is_strict k.2.2).1.le]
  change (∫ s in Ioi 0,finiteRigidAxialSpectrum M a b w z s/(2*Real.pi*s^2))=_
  rw [finiteRigidAxialSpectrum_true_inertia M a b _ _ hZ]
  congr 1
  have hQ : (∑ k : I,w k/z k)=twoMidpointAverage (NA+1) (NB+1) G := by
    have eq (k : Option (Fin R)) (i : Fin (NA+1)) (j : Fin (NB+1)) :
        w (k,i,j)/z (k,i,j)=(W k/(y k+x+a*symmetricExposure i+b*symmetricExposure j)) /
          ((NB:ℝ)+1)/((NA:ℝ)+1) := by
      dsimp only [w,z]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    unfold I
    rw [Fintype.sum_prod_type_right]
    simp only [Fintype.sum_prod_type,twoMidpointAverage,midpointFin]
    simp_rw [eq,←Finset.sum_div]
    rfl
  rw [hQ]
  have hG (u v : ℝ) : G u v =
      p₀*rigidProductReciprocal (y₀+x) a b u v+(1-p₀)*
        (∑ i : Fin R,jacobiWeights J R hR i*(jacobiGap J R (y₀+cStar) cStar i+(x+a*u+b*v))⁻¹) := by
    unfold G
    rw [Fintype.sum_option]
    simp only [W,y,finiteSupportWeights,finiteGapRegister,rigidProductReciprocal]
    have he (i : Fin R) : jacobiGap J R (y₀+cStar) cStar i+x+a*u+b*v=
        jacobiGap J R (y₀+cStar) cStar i+(x+a*u+b*v) := by ring
    simp_rw [he,div_eq_mul_inv,mul_assoc,←Finset.mul_sum]
  have hG' := funext (fun u => funext (hG u))
  rw [hG',twoMidpoint_add,twoMidpoint_mul,twoMidpoint_mul]
  rfl

#print axioms finitePreparedRigidAxial_inertia
end
end SAQG.Full.Dynamics.Fractions
