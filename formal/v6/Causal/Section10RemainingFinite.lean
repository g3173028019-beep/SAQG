import Causal.Section10TriadMomentum
import Causal.Section10LiveCap

/-! Exact small endpoints of §10: signed gauge propagation through
identified faces, the removed field-space exact derivative, and the
genuine cylinder mode rather than a supplied eigenvalue. -/
open Matrix
open scoped Matrix Matrix.Norms.Operator
namespace SAQG.Causal.Section10
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
local notation "Triad" => Matrix (Fin 3) (Fin 3) ℝ

theorem original_connected_cell_gauge_mismatch_propagates
    {C : Type*} (e : C → Triad) (h : ∀ c, (e c).det ≠ 0)
    (x : C → Option (Fin 3) → ℝ)
    (closure : ∀ c, ∑ face, x c face • faceCofactor (e c) face = 0)
    (Shared : C → C → Prop)
    (seam : ∀ a b, Shared a b → ∃ (i j : Option (Fin 3)), x a i=x b j)
    {a b : C} (Path : Relation.ReflTransGen Shared a b) (i j : Option (Fin 3)) :
    x a i = x b j := by
  have H (c : C) (i : Option (Fin 3)) : x c i=x c none := by
    cases i with
    | none => rfl
    | some i => exact (original_affine_tetra_cell_gauge_leaves_common_mismatch
        (e c) (h c) (x c)).1 (closure c) i
  rw [H a,H b]
  induction Path with
  | refl => rfl
  | tail prev edge IH =>
    obtain ⟨k,l,E⟩ := seam _ _ edge
    simpa only [H] using IH.trans ((H _ _).symm.trans (E.trans (H _ _)))

private def triadTraceCLM : Triad →L[ℝ] ℝ :=
  (Matrix.traceLinearMap (R:=ℝ) (α:=ℝ) (n:=Fin 3)).toContinuousLinearMap

theorem original_boundary_field_space_exact_differential
    (F : ℝ) (E K : ℝ → Triad) (E' K' : Triad) (x : ℝ)
    (DE : HasDerivAt E E' x) (DK : HasDerivAt K K' x) :
    HasDerivAt (fun t => 2*F*triadCovectorPairing (E t) (K t))
      (2*F*triadCovectorPairing (E x) K' + 2*F*triadCovectorPairing (K x) E') x := by
  have T := triadTransposeCLM.hasFDerivAt.comp_hasDerivAt x DE
  have U := T.mul DK
  have W := (triadTraceCLM.hasFDerivAt.comp_hasDerivAt x U).const_mul (2*F)
  refine W.congr_deriv ?_
  change 2*F * ((E'ᵀ*K x+ (E x)ᵀ*K').trace) = _
  rw [Matrix.trace_add]
  unfold triadCovectorPairing
  have G : (E'ᵀ*K x).trace=((K x)ᵀ*E').trace := by
    rw [← Matrix.trace_transpose (E'ᵀ*K x),Matrix.transpose_mul,Matrix.transpose_transpose]
  rw [G]
  ring

def circularModeWave (k : ℝ) (m : ℤ) (u φ : ℝ) : ℂ :=
  Complex.exp ((((k*u+(m:ℝ)*φ):ℝ):ℂ)*Complex.I)

private theorem circleMode_one_deriv (k c x : ℝ) :
    HasDerivAt (fun y : ℝ => Complex.exp ((((k*y+c):ℝ):ℂ)*Complex.I))
      (((k:ℂ)*Complex.I)*Complex.exp ((((k*x+c):ℝ):ℂ)*Complex.I)) x := by
  have A : HasDerivAt (fun y : ℝ => k*y+c) k x := by
    simpa using ((hasDerivAt_id x).const_mul k).add_const c
  simpa only [mul_comm] using (A.ofReal_comp.mul_const Complex.I).cexp

private theorem circleMode_two_deriv (k c x : ℝ) :
    deriv (deriv (fun y : ℝ => Complex.exp ((((k*y+c):ℝ):ℂ)*Complex.I))) x =
      -((k:ℂ)^2)*Complex.exp ((((k*x+c):ℝ):ℂ)*Complex.I) := by
  have A : deriv (fun y : ℝ => Complex.exp ((((k*y+c):ℝ):ℂ)*Complex.I)) =
    (fun y : ℝ => (((k:ℂ)*Complex.I)*Complex.exp ((((k*y+c):ℝ):ℂ)*Complex.I))) :=
    funext fun y => (circleMode_one_deriv k c y).deriv
  rw [A,((circleMode_one_deriv k c x).const_mul ((k:ℂ)*Complex.I)).deriv]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem original_live_cap_cylinder_mode_spectrum (k : ℝ) (m : ℤ) (u φ : ℝ) :
    flatCylinderNegativeLaplacian (circularModeWave k m) u φ =
      (((k:ℂ)^2+(m:ℂ)^2)) * circularModeWave k m u φ := by
  have E : circularModeWave k m u =
      fun y => Complex.exp (((((m:ℝ)*y+k*u):ℝ):ℂ)*Complex.I) := by
    funext y
    unfold circularModeWave
    rw [add_comm]
  rw [flatCylinderNegativeLaplacian, E]
  change -deriv (deriv (fun x : ℝ => Complex.exp ((((k*x+(m:ℝ)*φ):ℝ):ℂ)*Complex.I))) u -
    deriv (deriv (fun x : ℝ => Complex.exp (((((m:ℝ)*x+k*u):ℝ):ℂ)*Complex.I))) φ = _
  rw [circleMode_two_deriv, circleMode_two_deriv]
  beta_reduce
  rw [add_comm ((m:ℝ)*φ)]
  push_cast
  ring

theorem original_live_cap_selected_angular_mode
    (ħ Ω J : ℝ) (m : ℤ) (u φ : ℝ) :
    flatCylinderNegativeLaplacian (circularModeWave (2*J/ħ) m) u φ =
      (((4*(J/ħ)^2+(m:ℝ)^2:ℝ):ℂ)) * circularModeWave (2*J/ħ) m u φ ∧
    liveCapModeEnergy ħ Ω J m = ħ*Ω*Real.sqrt (4*(J/ħ)^2+(m:ℝ)^2) := by
  refine ⟨?_,rfl⟩
  rw [original_live_cap_cylinder_mode_spectrum]
  congr 1
  push_cast
  ring

end
end SAQG.Causal.Section10

#print axioms SAQG.Causal.Section10.original_connected_cell_gauge_mismatch_propagates
#print axioms SAQG.Causal.Section10.original_boundary_field_space_exact_differential
#print axioms SAQG.Causal.Section10.original_live_cap_cylinder_mode_spectrum
#print axioms SAQG.Causal.Section10.original_live_cap_selected_angular_mode
