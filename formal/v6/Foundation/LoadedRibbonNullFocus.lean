import Foundation.LoadedRestAcoustic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Original §3 (~596–628): local focusing sign from the actual
ambient pushed loaded-sheet tensor and the two projected causal
characteristics. At the contraction point use the stated proper
orthonormal ambient Lorentz frame. The proof does not infer proper
normalization or assume a timelike rest frame of the loaded stress. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1300000
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino
noncomputable section

def physicalSpatialSq (u : StressSpacetime) : ℝ := ∑ i : Fin 3,(u i.succ)^2

def physicalCovectorPair (k u : StressSpacetime) : ℝ := ∑ i : Fin 4,k i*u i

def futurePhysicalVector (u : StressSpacetime) : Prop :=
  0≤u 0 ∧ physicalSpatialSq u≤(u 0)^2

def futurePhysicalNullCovector (k : StressSpacetime) : Prop :=
  k 0≤0 ∧ physicalSpatialSq k=(k 0)^2

theorem projected_future_contraction_nonpos (k u : StressSpacetime)
    (hK : futurePhysicalNullCovector k) (hU : futurePhysicalVector u) :
    physicalCovectorPair k u≤0 := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
    (fun i =>k i.succ) (fun i=>u i.succ)
  change (∑ i : Fin 3,k i.succ*u i.succ)^2≤physicalSpatialSq k*physicalSpatialSq u at hc
  rw [hK.2] at hc
  have hb := hc.trans (mul_le_mul_of_nonneg_left hU.2 (sq_nonneg (k 0)))
  have he : (k 0)^2*(u 0)^2=(-(k 0)*u 0)^2 := by ring
  rw [he] at hb
  have hh := le_of_sq_le_sq hb (mul_nonneg (neg_nonneg.mpr hK.1) hU.1)
  unfold physicalCovectorPair
  rw [Fin.sum_univ_succ]
  linarith

theorem actual_covector_tensor_pair (k u v : StressSpacetime) :
    ambientStressPair (fun i j=>k i*k j) u v=physicalCovectorPair k u*physicalCovectorPair k v := by
  simp only [ambientStressPair,physicalCovectorPair,Fin.sum_univ_four]
  ring

theorem original_loaded_sheet_null_focusing (T κ : ℝ) (hT : 0≤T) (hκ : 0≤κ)
    (g : StressSpacetime→StressCovariant) (X : NullEmbedChart→StressSpacetime)
    (U : SmoothSU3 NullEmbedChart) (p : NullEmbedChart) (k : StressSpacetime)
    (hFrame : ∀ u : StressSpacetime, ambientStressPair (g (X p)) u u =
        -(u 0)^2+physicalSpatialSq u)
    (hk : futurePhysicalNullCovector k)
    (hFU : 0≤(nullEmbedJet X p nullU) 0) (hFV : 0≤(nullEmbedJet X p nullV) 0)
    (hU : (ambientRibbonGamma κ g X U p).tt=0) (hV : (ambientRibbonGamma κ g X U p).ss=0)
    (hUV : (ambientRibbonGamma κ g X U p).ts<0) :
    let u := nullEmbedJet X p nullU
    let v := nullEmbedJet X p nullV
    let D := ∑ i,∑ j,ambientRibbonStressComponent T κ g X U i j p*(k i*k j)
    D=2*T*physicalCovectorPair k u*physicalCovectorPair k v ∧ 0≤D := by
  let u := nullEmbedJet X p nullU
  let v := nullEmbedJet X p nullV
  let Γ := ambientRibbonGamma κ g X U p
  let q := ambientStressPullback g X p
  have UU : q.tt= -(u 0)^2+physicalSpatialSq u := hFrame u
  have VV : q.ss= -(v 0)^2+physicalSpatialSq v := hFrame v
  have nU := realCutTracePair_self_nonneg (current U p nullU) (current_skewHermitian U p nullU)
  have nV := realCutTracePair_self_nonneg (current U p nullV) (current_skewHermitian U p nullV)
  change q.tt+κ*cutTracePair (current U p nullU) (current U p nullU)=0 at hU
  change q.ss+κ*cutTracePair (current U p nullV) (current U p nullV)=0 at hV
  have F₁ : futurePhysicalVector u := by
    refine ⟨hFU,?_⟩
    linarith [mul_nonneg hκ nU]
  have F₂ : futurePhysicalVector v := by
    refine ⟨hFV,?_⟩
    linarith [mul_nonneg hκ nV]
  let D := ∑ i,∑ j,ambientRibbonStressComponent T κ g X U i j p*(k i*k j)
  have out : D=2*T*physicalCovectorPair k u*physicalCovectorPair k v := by
    have E := ambientRibbonStressComponent_contract T κ g X U (fun _ i j=>k i*k j) p
      (fun i j=>mul_comm _ _)
    apply E.trans
    change (T/Real.sqrt (-Γ.det))*auxiliaryCofactor Γ
      (ambientStressPullback (fun _ i j=>k i*k j) X p)=_
    have a : Γ.tt=0 := hU
    have b : Γ.ss=0 := hV
    have c : Γ.ts<0 := hUV
    have d : Real.sqrt (-Γ.det)=-Γ.ts := by
      unfold Sym2.det
      rw [a,b,zero_mul,zero_sub,neg_neg,←pow_two,Real.sqrt_sq_eq_abs,abs_of_neg c]
    unfold auxiliaryCofactor
    rw [d,a,b]
    simp only [zero_mul,zero_sub,add_zero,neg_neg]
    change (T/(-Γ.ts))* (-(2*Γ.ts*ambientStressPair (fun i j=>k i*k j) u v)) = _
    rw [actual_covector_tensor_pair]
    field_simp [c.ne]
  refine ⟨out,?_⟩
  change 0≤D
  rw [out,mul_assoc]
  exact mul_nonneg (mul_nonneg (by norm_num) hT) (mul_nonneg_of_nonpos_of_nonpos
    (projected_future_contraction_nonpos k u hk F₁) (projected_future_contraction_nonpos k v hk F₂))

#print axioms projected_future_contraction_nonpos
#print axioms original_loaded_sheet_null_focusing
end
end SAQG.Foundation.WessZumino
