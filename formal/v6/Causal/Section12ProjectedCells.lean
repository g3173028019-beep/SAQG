import Causal.Section12TiltedAngular
import Mathlib.Tactic.Module
/-! Abstract coordinate-independent Gram algebra applied only to the
registered five-ray bipyramid in the native binding file. -/
namespace SAQG.Causal.Section12
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
def rayDrop (L : V →ₗ[ℝ] ℝ) (v : V) : V →ₗ[ℝ] V :=
  LinearMap.id - ((L v)⁻¹ • L).smulRight v

@[simp] theorem rayDrop_read (L : V→ₗ[ℝ]ℝ) (v x : V) :
    rayDrop L v x=x-(L x/L v)•v := by
  simp [rayDrop,div_eq_inv_mul]

theorem rayDrop_kills (L : V→ₗ[ℝ]ℝ) (v : V) (hv : L v≠0) :
    rayDrop L v v=0 := by simp [hv]

theorem gram_drop (g : V→ₗ[ℝ]V→ₗ[ℝ]ℝ) (v u w : V) (gv : g v v≠0)
    (gs : g v u=g u v) :
    g (rayDrop (g v) v u) (rayDrop (g v) v w)=g u w-g u v*g v w/g v v := by
  simp only [rayDrop_read,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [gs];field_simp;ring

/-- Native pole Schur quotient with its finite (y-x)² length still present;
subtracting xT from both shell vectors changes neither projected vector. -/
theorem finite_pole_gram (g : V→ₗ[ℝ]V→ₗ[ℝ]ℝ) (v u w : V) (x d : ℝ)
    (gd : d≠0) (gv : g v v≠0) (gs : g v u=g u v) :
    g (u-x•v) (w-x•v) - g (u-x•v) (d•v)*g (d•v) (w-x•v)/g (d•v) (d•v)=
      g (rayDrop (g v) v u) (rayDrop (g v) v w) := by
  rw [gram_drop g v u w gv gs]
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  field_simp;ring

/-- General two-stage projection of the actual affine shell relations,
including BOTH polar d factors; no symmetry of the action is used. -/
theorem twice_projected_relations (F : V→ₗ[ℝ]V) (e₁ e₂ e₃ z : V)
    (eq : e₁+e₂+e₃=0) (h : ℝ) :
  F (e₁-h•z)+F (e₂-h•z)+F (e₃-h•z)=(-3*h)•F z ∧
  F (z-h•z)=(1-h)•F z ∧ F (-z-h•z)=-(1+h)•F z := by
  simp only [map_sub,map_neg,map_smul]
  have H := congrArg F eq
  simp only [map_add,map_zero] at H
  have h₃ : F e₃=-(F e₁+F e₂) := eq_neg_of_add_eq_zero_left (by rw [add_comm];exact H)
  rw [h₃]
  constructor
  · module
  constructor <;> module

#print axioms rayDrop_kills
#print axioms gram_drop
#print axioms finite_pole_gram
#print axioms twice_projected_relations
end
end SAQG.Causal.Section12
