import Gravity.Section08MovingOriginScaleJet
import Gravity.ReggeActualCircuitTaylorSum

/-! Actual scale zero and scale-linear coefficient on a registered
hinge. The same maximal incident scale is used in the true physical
BVP energy readback, the frozen data, and the affine line integral. -/
open Filter Set MeasureTheory
open scoped Topology ContDiff Interval
namespace SAQG.Sections.Gravity.ReggeInterpolation
open AffineStar GeodesicBVP GeodesicRescaled
noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1700000

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

abbrev CommonWedgeControls (P : Type) := (Vtx→Vtx→P) × (EdgeData→L[ℝ] WedgeGram)

def commonWedgeLengths {P : Type} (U : UniformChart (ℝ×(P×ℝ)) Coord)
    (a : ℝ) (q : CommonWedgeControls P) (t : ℝ) : EdgeData :=
  fun j k=>U.normalizedEnergy (a,(q.1 j k,t))

def commonHingeCircuit {P : Type} (U : UniformChart (ℝ×(P×ℝ)) Coord)
    (_G : PhysicalGeodesicHistory R)
    (m : ∀ n (h : H n),Fin ((R.registry n).walk h).length→CommonWedgeControls P)
    (n : ℕ) (h : H n) (a t : ℝ) : HingeCircuitData R n h :=
  fun i=>commonWedgeLengths U a (m n h i) t

def normalizedHingeOriginOffset (S : AffineCell) (a : ℝ) (c : Coord) (j : Vtx) : Coord :=
  a⁻¹ • (S.vertex j-c)
def normalizedHingeEdgeVector (S : AffineCell) (a : ℝ) (j k : Vtx) : Coord :=
  a⁻¹ • (S.vertex k-S.vertex j)

theorem actual_normalized_affine_hinge_moment
    (S : AffineCell) (a : ℝ) (na : a≠0) (c : Coord) (j k : Vtx)
    (B : Coord→L[ℝ]EdgeMetric Coord) :
    let b := normalizedHingeOriginOffset S a c j
    let d := normalizedHingeEdgeVector S a j k
    (a^2)⁻¹*physicalMoment S (fun x=>B (x-c)) j k=
      a*B (b+(1/2:ℝ) • d) d d := by
  let b := normalizedHingeOriginOffset S a c j
  let d := normalizedHingeEdgeVector S a j k
  have E₁ : a • b=S.vertex j-c := by
    rw [show b=a⁻¹ • (S.vertex j-c) from rfl,smul_smul,mul_inv_cancel₀ na,one_smul]
  have E₂ : a • d=S.vertex k-S.vertex j := by
    rw [show d=a⁻¹ • (S.vertex k-S.vertex j) from rfl,smul_smul,mul_inv_cancel₀ na,one_smul]
  have E (t : ℝ) : S.along j k t-c=a • (b+t • d) := by
    unfold AffineCell.along
    rw [smul_add,E₁,smul_comm a t,E₂]
    abel
  have M (u v : Coord) : (a • B u) v=a • B u v := rfl
  have N (u v w : Coord) : (a • B u v) w=a*B u v w := rfl
  have Sm (u v w : Coord) : B (a • u) (a • v) (a • w)=a^3*B u v w := by
    rw [map_smul B,M,N,map_smul (B u),N,map_smul (B u v),smul_eq_mul]
    ring
  have fa : (fun t=>B (S.along j k t-c) (S.vertex k-S.vertex j) (S.vertex k-S.vertex j))=
      fun t=>a^3*(B b d d+B d d d*t) := by
    funext t
    rw [E,←E₂,Sm]
    have Y : B (b+t • d) d d=B b d d+t*B d d d := by
      simp only [map_add,map_smul]
      rfl
    rw [Y]
    ring
  unfold physicalMoment
  rw [fa,intervalIntegral.integral_const_mul]
  have H : IntervalIntegrable (fun t : ℝ=>B d d d*t) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  rw [intervalIntegral.integral_add intervalIntegrable_const H,
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id]
  have Y : B (b+(1/2:ℝ) • d) d d=B b d d+(1/2)*B d d d := by
    simp only [map_add,map_smul]
    rfl
  change _=a*B (b+(1/2:ℝ) • d) d d
  rw [Y]
  norm_num
  field_simp [na]

/-- Geodesic realization of the same independent circuit’s true scale
zero and directional derivative. The supplied chart registration says
which actual metric, start, and edge direction feed the common BVP.
It is not a hypothesized angle or length expansion. -/
theorem original_actual_hinge_circuit_zero_and_affine_scale_jet {P : Type}
    (U : UniformChart (ℝ×(P×ℝ)) Coord) (G : PhysicalGeodesicHistory R)
    (m : ∀ n (h : H n),Fin ((R.registry n).walk h).length→CommonWedgeControls P)
    (n : ℕ) (h : H n) (t : ℝ) (c : Coord) (M κ : ℝ) (hM : 0≤M)
    (hSmoothg : ContDiff ℝ 1 (fun x=>G.g (t,x)))
    (reg : ∀ i j k, let p := (m n h i).1 j k; let S := ((R.registry n).indexedIncidence h i).after
      let a := (R.registry n).localHingeScale h
      ∀ᶠ s in 𝓝 (0:ℝ),U.scale (s,(p,t))=s ∧
        U.origin (s,(p,t))=c+s • normalizedHingeOriginOffset S a c j ∧
        U.direction (s,(p,t))=normalizedHingeEdgeVector S a j k ∧
        ∀ x,U.g ((s,(p,t)),x)=G.g (t,x))
    (bounds : ∀ i j k, let p := (m n h i).1 j k
      ∀ᶠ s in 𝓝 (0:ℝ),∃ B : MetricTubeBounds U (s,(p,t)),B.M≤M ∧ B.κ≤κ) :
    commonHingeCircuit U G m n h 0 t=G.taylorFrozenLengths n h t c ∧
      HasDerivAt (fun s=>commonHingeCircuit U G m n h s t)
        (((R.registry n).localHingeScale h)⁻¹ • G.taylorAffineTerm n h t c) 0 := by
  let D := R.registry n
  let a := D.localHingeScale h
  let X := D.indexedIncidence h
  have na : a≠0 := (D.localHingeScale_pos h).ne'
  constructor
  · funext i j k
    let p := (m n h i).1 j k
    let d := normalizedHingeEdgeVector (X i).after a j k
    obtain ⟨hs,hc,hd,hm⟩ := (reg i j k).self_of_nhds
    change U.normalizedEnergy (0,(p,t))=_
    rw [U.normalizedEnergy_zero _ hs,hc,hd,hm,zero_smul,add_zero]
    change G.g (t,c) d d=(a^2)⁻¹*G.g (t,c)
        ((X i).after.vertex k-(X i).after.vertex j) ((X i).after.vertex k-(X i).after.vertex j)
    unfold d normalizedHingeEdgeVector
    rw [map_smul (G.g (t,c))]
    have E (L : Coord→L[ℝ]ℝ) (x : Coord) : (a⁻¹ • L) x=a⁻¹ * L x := rfl
    rw [E,map_smul,smul_eq_mul,←mul_assoc,←mul_inv,←pow_two]
  · apply hasDerivAt_pi.2
    intro i
    apply hasDerivAt_pi.2
    intro j
    apply hasDerivAt_pi.2
    intro k
    let p := (m n h i).1 j k
    let b := normalizedHingeOriginOffset (X i).after a c j
    let d := normalizedHingeEdgeVector (X i).after a j k
    let C := fderiv ℝ (fun x=>G.g (t,x)) c
    have hgd : ContDiff ℝ 1 (fun x=>G.g (t,x) d d) :=
      (hSmoothg.clm_apply contDiff_const).clm_apply contDiff_const
    have H := U.actual_moving_origin_scale_derivative (p,t) c b d (fun x=>G.g (t,x)) M κ hM
      (reg i j k) (bounds i j k) hgd
    have hD (v : Coord) : fderiv ℝ (fun x=>G.g (t,x) d d) c v=C v d d :=
      FlatDevelopedJet.twice_eval_fderiv _ c v d d (hSmoothg.differentiable (by decide) c)
    rw [hD] at H
    change HasDerivAt (fun s=>U.normalizedEnergy (s,(p,t)))
      (a⁻¹*((a^2)⁻¹*physicalMoment (X i).after (fun x=>C (x-c)) j k)) 0
    rw [actual_normalized_affine_hinge_moment (X i).after a na c j k C,
      ←mul_assoc,inv_mul_cancel₀ na,one_mul]
    exact H

#print axioms actual_normalized_affine_hinge_moment
#print axioms original_actual_hinge_circuit_zero_and_affine_scale_jet
end
end SAQG.Sections.Gravity.ReggeInterpolation
