import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Tactic

/-! Hilbert-space layer of rev:massform and rev:square.
For the manuscript take Y=L²(dν), G the sum of the two incoming L²(ds)
spaces, v the joint overlap profile, and z(t)=ητ/t as an actual vector in Y.
In particular the perturbation need not come from quadrature or a finite
dimension. The unbounded diagonal mass form and its dynamics are not assumed
to be bounded here. -/
namespace SAQG.Release.Hilbert
open scoped InnerProductSpace
open ContinuousLinearMap

variable {Y G : Type*} [NormedAddCommGroup Y]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

noncomputable def overlap (v g : G) : ℂ := inner ℂ v g

noncomputable def baseNormSq (x : Y × G) : ℝ := ‖x.1‖^2 + ‖x.2‖^2

noncomputable def incidentNorm (χ : ℝ) (v : G) (x : Y × G) : ℝ :=
  baseNormSq x - χ*‖overlap v x.2‖^2

theorem overlap_sq_le (v g : G) : ‖overlap v g‖^2 ≤ ‖v‖^2 * ‖g‖^2 := by
  unfold overlap
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm v g) 2

theorem norm_equiv (χ : ℝ) (hχ : 0 ≤ χ) (v : G) (x : Y × G) :
    (1-χ*‖v‖^2)*baseNormSq x ≤ incidentNorm χ v x ∧
      incidentNorm χ v x ≤ baseNormSq x := by
  unfold incidentNorm baseNormSq
  have hcs := mul_le_mul_of_nonneg_left (overlap_sq_le v x.2) hχ
  have hx := mul_nonneg (mul_nonneg hχ (sq_nonneg ‖v‖)) (sq_nonneg ‖x.1‖)
  have hy := mul_nonneg hχ (sq_nonneg ‖overlap v x.2‖)
  constructor <;> nlinarith

theorem norm_positive (χ : ℝ) (hχ : 0 ≤ χ) (v : G) (κ : 0 < 1-χ*‖v‖^2)
    (x : Y × G) (hx : x ≠ 0) : 0 < incidentNorm χ v x := by
  refine (mul_pos κ ?_).trans_le (norm_equiv χ hχ v x).1
  unfold baseNormSq
  have H : 0 < ‖x.1‖ ∨ 0 < ‖x.2‖ := by
    by_contra! h
    apply hx
    exact Prod.ext (norm_eq_zero.mp ((norm_nonneg _).antisymm' h.1))
      (norm_eq_zero.mp ((norm_nonneg _).antisymm' h.2))
  rcases H with h | h
  · exact add_pos_of_pos_of_nonneg (pow_pos h _) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos h _)

variable [NormedSpace ℂ Y]

/-- A genuine bounded-linear triangular shift. The sign of z distinguishes the
operator and its inverse, not a new approximation to the support law. -/
noncomputable def recordShift (z : Y) (v : G) : Y × G →L[ℂ] Y × G :=
  let last : Y × G →L[ℂ] G := ContinuousLinearMap.snd ℂ Y G
  ((ContinuousLinearMap.fst ℂ Y G) + ((innerSL ℂ v).smulRight z).comp last).prod last

theorem recordShift_apply (z : Y) (v : G) (x : Y × G) :
    recordShift z v x = (x.1 + overlap v x.2 • z, x.2) := rfl

theorem recordShift_inverse (z : Y) (v : G) (x : Y × G) :
    recordShift (-z) v (recordShift z v x) = x := by
  rw [recordShift_apply, recordShift_apply]
  simp [smul_neg]

/-- The bounded equivalence that pulls the diagonal mass form back. -/
noncomputable def recordShiftEquiv (z : Y) (v : G) : (Y × G) ≃L[ℂ] (Y × G) where
  toLinearEquiv :=
    { toLinearMap := (recordShift z v).toLinearMap
      invFun := recordShift (-z) v
      left_inv := recordShift_inverse z v
      right_inv := fun x => by simpa using recordShift_inverse (-z) v x }
  continuous_toFun := (recordShift z v).continuous
  continuous_invFun := (recordShift (-z) v).continuous

/-- Closed graph transfer for the square-root operator representing a
nonnegative closed diagonal form. The weighted multiplication domain in the
concrete continuum is part of the diagonal operator, not all of Hilbert space.
-/
theorem closed_mass_graph {A : Type*} [TopologicalSpace A]
    (diagGraph : Set ((Y × G) × A)) (hdiag : IsClosed diagGraph) (z : Y) (v : G) :
    IsClosed ((fun x : (Y × G) × A => (recordShift z v x.1, x.2)) ⁻¹' diagGraph) :=
  hdiag.preimage (((recordShift z v).continuous.comp continuous_fst).prodMk continuous_snd)

/-- rev:square: the elastic spectral weight cannot cancel if the measured
mixed channel is nonzero. Parameter w is the resolvent test vector in the
released spectral space. -/
theorem elastic_weight_bound (g w : G) (hw : w ≠ 0) :
    ‖overlap w g‖^2 / ‖w‖^2 ≤ ‖g‖^2 := by
  exact (div_le_iff₀ (pow_pos (norm_pos_iff.mpr hw) _)).2
    ((overlap_sq_le w g).trans_eq (mul_comm _ _))

/-- Exact lower bound at z=0 with the identified inverse moment. The identities
concerning I and J₂ carry the hypothesis of spectral normalization from
rev:inverse; no variance sign is silently chosen. -/
theorem elastic_zero_spacelike_bound (g w : G) (hw : w ≠ 0) (F I J₂ : ℝ)
    (_hF : 0 < F) (hdrive : ‖overlap w g‖^2 = 9*I^6)
    (hmoment : ‖w‖^2 = (J₂-I^2)/F) :
    9*F*I^6/(J₂-I^2) ≤ ‖g‖^2 := by
  have hh := elastic_weight_bound g w hw
  rw [hdrive, hmoment, div_div_eq_mul_div] at hh
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hh

#print axioms overlap_sq_le
#print axioms norm_equiv
#print axioms norm_positive
#print axioms recordShift_apply
#print axioms recordShift_inverse
#print axioms closed_mass_graph
#print axioms elastic_weight_bound
#print axioms elastic_zero_spacelike_bound
end SAQG.Release.Hilbert
