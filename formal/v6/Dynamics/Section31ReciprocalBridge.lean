import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Tactic

/-! The original §31 measurement at a common frequency. No mixing of
data from different physical specimens or common settings is used. -/
namespace SAQG.Full.Dynamics.Section31
noncomputable section

/-- Source electrical/mechanical response at one fixed frequency:
load displacement ξ, orthonormal-frame shear H, live reaction stress τ. -/
structure BridgeReadout where
  xi : ℂ
  shear : ℂ
  reaction : ℂ

def BridgeReadout.satisfies (L : BridgeReadout) (k d a c kR X P e : ℂ) : Prop :=
  k*L.xi+a*L.reaction=X ∧
  d*L.shear+c*L.reaction=P ∧
  L.reaction=kR*(a*L.xi+c*L.shear+e)

/-- Complex transpose reciprocity, with the original drive normalization.
No Hermitian-conjugation hypothesis at nonzero frequency is needed. -/
theorem measured_bridge_reciprocity (kp dh ar cr kr : ℂ) (p x : BridgeReadout)
    (P : p.satisfies kp dh ar cr kr 0 1 0)
    (X : x.satisfies kp dh ar cr kr 1 0 0) :
    x.shear=p.xi := by
  rcases P with ⟨P₁,P₂,P₃⟩
  rcases X with ⟨X₁,X₂,X₃⟩
  calc
    x.shear = x.xi*(kp*p.xi+ar*p.reaction)+x.shear*(dh*p.shear+cr*p.reaction) := by
      rw [P₁,P₂]; ring
    _ = p.xi*(kp*x.xi+ar*x.reaction)+p.shear*(dh*x.shear+cr*x.reaction) := by
      rw [P₃,X₃]; ring
    _ = p.xi := by rw [X₁,X₂]; ring

/-- The independently calibrated reference, same on the three linear
runs, recovers the literal held shear. A blind monitor is excluded only
by the source's nonzero transmission condition. -/
theorem measured_bridge_null (kp dh ar cr kr gain : ℂ) (p x e : BridgeReadout)
    (P : p.satisfies kp dh ar cr kr 0 1 0)
    (X : x.satisfies kp dh ar cr kr 1 0 0)
    (E : e.satisfies kp dh ar cr kr 0 0 1)
    (A : ar≠0) (O : gain*e.xi≠0) :
    p.shear-e.shear*(gain*p.xi/(gain*e.xi)) = dh⁻¹ ∧
    p.shear-e.shear*(x.shear/e.xi) = dh⁻¹ ∧ dh≠0 := by
  have G : gain≠0 := left_ne_zero_of_mul O
  have E0 : e.xi≠0 := right_ne_zero_of_mul O
  have Q : gain*p.xi/(gain*e.xi)=x.shear/e.xi := by
    rw [measured_bridge_reciprocity kp dh ar cr kr p x P X]
    field_simp
  let α := gain*p.xi/(gain*e.xi)
  have C : p.xi-α*e.xi=0 := by
    dsimp [α]
    field_simp
    ring
  rcases P with ⟨P₁,P₂,_⟩
  rcases E with ⟨E₁,E₂,_⟩
  have N : p.reaction-α*e.reaction=0 := by
    apply (mul_eq_zero.mp (show ar*(p.reaction-α*e.reaction)=0 by
      linear_combination P₁-α*E₁-kp*C)).resolve_left A
  have D : dh*(p.shear-α*e.shear)=1 := by
    linear_combination P₂-α*E₂-cr*N
  have D0 : dh≠0 := by
    intro Z
    rw [Z,zero_mul] at D
    exact zero_ne_one D
  have V : p.shear-e.shear*α=dh⁻¹ := by
    apply (mul_left_cancel₀ D0)
    rw [mul_inv_cancel₀ D0, mul_comm e.shear α, D]
  exact ⟨V,Q ▸ V,D0⟩

/-- Direct load–shear mixing and reference contact terms are allowed in
the measured blocks. The equality on j-drives expresses precisely no
uncalibrated direct feedthrough into the shear equation. -/
theorem measured_two_reaction_nulls (dh hP : ℂ) (YP : Fin 2 → ℂ)
    (Yj : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ))
    (Hj reaction : (Fin 2 → ℂ) →ₗ[ℂ] ℂ)
    (P : dh*hP+reaction YP=1)
    (J : ∀ j, dh*Hj j+reaction (Yj j)=0) :
    hP-Hj (Yj.symm YP)=dh⁻¹ ∧ dh≠0 := by
  have Z := J (Yj.symm YP)
  rw [Yj.apply_symm_apply] at Z
  have K : dh*(hP-Hj (Yj.symm YP))=1 := by linear_combination P-Z
  have D0 : dh≠0 := by intro D; rw [D,zero_mul] at K; exact zero_ne_one K
  refine ⟨(mul_left_cancel₀ D0 ?_),D0⟩
  rw [K,mul_inv_cancel₀ D0]

/-- The real support is removed *after* inversion of the held transfer. -/
theorem isolated_absorption_ignores_real_support (K C : ℂ) (R : ℝ)
    (H : C=(K+(R:ℂ))⁻¹) : -2*(C⁻¹).im= -2*K.im := by
  rw [H,inv_inv]
  simp

theorem displacement_imaginary_part_does_not_isolate_absorption :
    ((1-Complex.I:ℂ)⁻¹).im≠((1-Complex.I+(1:ℂ))⁻¹).im := by
  norm_num [Complex.inv_im,Complex.normSq_apply]

/-- The live reference transfer derived from the actual elastic potential
and Fourier wave operator, with a nonzero physical denominator. The
input `z` is the complex frequency before taking the retarded lip. -/
theorem causal_reference_elastic_transfer
    (k₁ k₂ I v k g : ℝ) (z e y τ : ℂ)
    (D : (↑(k₁+k₂):ℂ)+(I:ℂ)*((↑(v^2*k^2):ℂ)-z^2)≠0)
    (Y : ((↑(k₁+k₂):ℂ)+(I:ℂ)*((↑(v^2*k^2):ℂ)-z^2))*y=(↑(k₁*g):ℂ)*e)
    (H : τ=(↑(g*k₁):ℂ)*((g:ℂ)*e-y)) :
    τ=(↑(g^2*k₁):ℂ)*
      ((k₂:ℂ)+(I:ℂ)*((↑(v^2*k^2):ℂ)-z^2))/
      ((↑(k₁+k₂):ℂ)+(I:ℂ)*((↑(v^2*k^2):ℂ)-z^2))*e := by
  have Q : y=(↑(k₁*g):ℂ)*e /
      ((↑(k₁+k₂):ℂ)+(I:ℂ)*((↑(v^2*k^2):ℂ)-z^2)) := by
    apply (eq_div_iff D).2
    simpa only [mul_comm y] using Y
  rw [H,Q]
  push_cast
  push_cast at D
  field_simp
  ring

/-- On the genuinely retarded upper half-plane the isolated reference
transfer has no poles for positive stiffness and inertia. -/
theorem causal_reference_upper_halfplane_no_poles
    (k₁ k₂ I v k : ℝ) (z : ℂ)
    (A : 0<k₁) (B : 0<k₂) (J : 0<I) (Z : 0<z.im) :
    (↑(k₁+k₂):ℂ)+(I:ℂ)*((↑(v^2*k^2):ℂ)-z^2)≠0 := by
  intro H
  have E := congrArg Complex.im H
  simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
    Complex.sub_im,pow_two,Complex.zero_im,zero_sub,zero_mul,add_zero,zero_add] at E
  have V : z.re=0 := by
    by_contra N
    have Q : z.re*z.im+z.im*z.re≠0 := by
      rw [mul_comm z.im z.re,←two_mul]
      exact mul_ne_zero (by norm_num) (mul_ne_zero N Z.ne')
    exact (mul_ne_zero J.ne' (neg_ne_zero.2 Q)) E
  have K := congrArg Complex.re H
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
    Complex.sub_re,pow_two,Complex.zero_re,zero_mul,sub_zero,V,mul_zero,zero_sub] at K
  have T : 0<I*(v^2*k^2+z.im*z.im) := by positivity
  linarith

#print axioms measured_bridge_reciprocity
#print axioms measured_bridge_null
#print axioms measured_two_reaction_nulls
#print axioms isolated_absorption_ignores_real_support
#print axioms displacement_imaginary_part_does_not_isolate_absorption
#print axioms causal_reference_elastic_transfer
#print axioms causal_reference_upper_halfplane_no_poles

end
end SAQG.Full.Dynamics.Section31
