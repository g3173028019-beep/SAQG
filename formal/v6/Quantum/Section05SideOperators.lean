import Quantum.Section05SpinRest
import Quantum.Section05JunctionIncidence
import Mathlib.Algebra.Module.LinearMap.Prod

/-! §5.1 org:ports on the whole two-side carrier, before selecting a
return eigenchannel. Conditional side exchange flips the minus
return sector and leaves the plus sector alone. -/
noncomputable section
open Matrix
open scoped Matrix
namespace SAQG.Quantum.Section05
variable {E : Type*} [AddCommGroup E] [Module ℂ E]

def returnPlus (S : Module.End ℂ E) : Module.End ℂ E :=
  (1/2:ℂ) • (1+S)
def returnMinus (S : Module.End ℂ E) : Module.End ℂ E :=
  (1/2:ℂ) • (1-S)

def exactSidePauli : Module.End ℂ (E×E) :=
  (-(LinearMap.fst ℂ E E)).prod (LinearMap.snd ℂ E E)
def actualConditionalSidePauli (S : Module.End ℂ E) : Module.End ℂ (E×E) :=
  (-(S.comp (LinearMap.fst ℂ E E))).prod (S.comp (LinearMap.snd ℂ E E))

def actualSideA : Module.End ℂ (E×E) :=
  (1/2:ℂ) • (1+exactSidePauli)
def actualSideB (S : Module.End ℂ E) : Module.End ℂ (E×E) :=
  (1/2:ℂ) • (1+actualConditionalSidePauli S)

def conditionalInterchange (S : Module.End ℂ E) : Module.End ℂ (E×E) :=
  ((returnPlus S).comp (LinearMap.fst ℂ E E)+(returnMinus S).comp (LinearMap.snd ℂ E E)).prod
  ((returnMinus S).comp (LinearMap.fst ℂ E E)+(returnPlus S).comp (LinearMap.snd ℂ E E))

private theorem half_add (v : E) : (1/2:ℂ) • (v+v)=v := by
  rw [← two_smul ℂ v,smul_smul,show (1/2:ℂ)*2=1 by norm_num,one_smul]

private theorem side_apply_A (v w : E) : actualSideA (v,w)=(0,w) := by
  change ((1/2:ℂ) • (v + -v),(1/2:ℂ) • (w+w))=_
  rw [add_neg_cancel,smul_zero,half_add]

private theorem side_apply_B (S : Module.End ℂ E) (v w : E) :
    actualSideB S (v,w)=(returnMinus S v,returnPlus S w) := by
  change ((1/2:ℂ) • (v + -S v),(1/2:ℂ) • (w+S w))=
    ((1/2:ℂ) • (v-S v),(1/2:ℂ) • (w+S w))
  rw [sub_eq_add_neg]

private theorem side_apply_C (S : Module.End ℂ E) (v w : E) :
    conditionalInterchange S (v,w)=(returnPlus S v+returnMinus S w,
      returnMinus S v+returnPlus S w) := rfl

private theorem sign_sector_projects (S : Module.End ℂ E) (hS : ∀ v,S (S v)=v) (v : E) :
    returnPlus S (returnPlus S v)=returnPlus S v ∧
    returnMinus S (returnMinus S v)=returnMinus S v ∧
    returnPlus S (returnMinus S v)=0 ∧ returnMinus S (returnPlus S v)=0 ∧
    returnPlus S v+returnMinus S v=v := by
  have P (v : E) : returnPlus S v=(1/2:ℂ) • (v+S v) := rfl
  have M (v : E) : returnMinus S v=(1/2:ℂ) • (v-S v) := rfl
  have ep : S (returnPlus S v)=returnPlus S v := by rw [P,map_smul,map_add,hS,add_comm]
  have em : S (returnMinus S v)=-(returnMinus S v) := by
    rw [M,map_smul,map_sub,hS,← smul_neg,neg_sub]
  refine ⟨by rw [P (returnPlus S v),ep,half_add],?_,?_,?_,?_⟩
  · rw [M (returnMinus S v),em,sub_neg_eq_add,half_add]
  · rw [P (returnMinus S v),em,add_neg_cancel,smul_zero]
  · rw [M (returnPlus S v),ep,sub_self,smul_zero]
  · rw [P,M,← smul_add]
    have V : v+S v+(v-S v)=v+v := by abel
    rw [V,half_add]

theorem actual_two_side_commuting_projectors (S : Module.End ℂ E) (hS : ∀ v,S (S v)=v) :
    actualSideA*actualSideA=(actualSideA : Module.End ℂ (E×E)) ∧
      actualSideB S*actualSideB S=actualSideB S ∧
      actualSideA*actualSideB S=actualSideB S*actualSideA := by
  constructor
  · apply LinearMap.ext
    rintro ⟨v,w⟩
    simp [side_apply_A]
  constructor
  · apply LinearMap.ext
    rintro ⟨v,w⟩
    simp [side_apply_B,(sign_sector_projects S hS v).2.1,
      (sign_sector_projects S hS w).1]
  · apply LinearMap.ext
    rintro ⟨v,w⟩
    simp [side_apply_B,side_apply_A]

theorem actual_side_interchange_builds_B (S : Module.End ℂ E) (hS : ∀ v,S (S v)=v) :
    conditionalInterchange S*conditionalInterchange S=1 ∧
      conditionalInterchange S*actualSideA*conditionalInterchange S=actualSideB S := by
  obtain ⟨P,M,C,C',J⟩ := show (∀ v,returnPlus S (returnPlus S v)=returnPlus S v) ∧
      (∀ v,returnMinus S (returnMinus S v)=returnMinus S v) ∧
      (∀ v,returnPlus S (returnMinus S v)=0) ∧ (∀ v,returnMinus S (returnPlus S v)=0) ∧
      (∀ v,returnPlus S v+returnMinus S v=v) from
    ⟨fun v=>(sign_sector_projects S hS v).1,fun v=>(sign_sector_projects S hS v).2.1,
      fun v=>(sign_sector_projects S hS v).2.2.1,fun v=>(sign_sector_projects S hS v).2.2.2.1,
      fun v=>(sign_sector_projects S hS v).2.2.2.2⟩
  constructor
  · apply LinearMap.ext
    rintro ⟨v,w⟩
    simp [side_apply_C,P,M,C,C',J,add_comm (returnMinus S w)]
  · apply LinearMap.ext
    rintro ⟨v,w⟩
    simp [side_apply_A,side_apply_B,side_apply_C,P,M,C,C']

theorem actual_side_return_eigenloads (S : Module.End ℂ E) (v : E) :
    (S v=v → actualSideB S (v,0)=(0,0) ∧ actualSideB S (0,v)=(0,v)) ∧
      (S v=-v → actualSideB S (v,0)=(v,0) ∧ actualSideB S (0,v)=(0,0)) := by
  constructor
  · intro H
    have HP : returnPlus S v=v := by
      change (1/2:ℂ) • (v+S v)=v
      rw [H,half_add]
    have HM : returnMinus S v=0 := by
      change (1/2:ℂ) • (v-S v)=0
      rw [H,sub_self,smul_zero]
    simp [side_apply_B,HP,HM]
  · intro H
    have HP : returnPlus S v=0 := by
      change (1/2:ℂ) • (v+S v)=0
      rw [H,add_neg_cancel,smul_zero]
    have HM : returnMinus S v=v := by
      change (1/2:ℂ) • (v-S v)=v
      rw [H,sub_neg_eq_add,half_add]
    simp [side_apply_B,HP,HM]

theorem actual_arm_return_involutive (p : ℕ) (hp : 0<p) (v : ArmAmplitude p) :
    preparedArmReturn p (preparedArmReturn p v)=v := by
  have P : (p:ℂ)≠0 := by exact_mod_cast hp.ne'
  have E : (∑ j,preparedArmReturn p v j)=∑ j,v j := by
    simp_rw [actual_arm_return_formula,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [P]
    ring
  funext i
  rw [actual_arm_return_formula, E,actual_arm_return_formula]
  ring

def actualSpinCrossLinear : Module.End ℂ SpinMatrix where
  toFun := spinFermionicCross
  map_add' := by intro X Y; simp [spinFermionicCross,Matrix.transpose_add,add_comm]
  map_smul' := by intro r X; simp [spinFermionicCross,Matrix.transpose_smul,smul_neg]

theorem actual_registered_arm_side_operator (p : ℕ) (hp : 0<p) :
    conditionalInterchange (preparedArmReturn p)*actualSideA*
      conditionalInterchange (preparedArmReturn p)=actualSideB (preparedArmReturn p) :=
  (actual_side_interchange_builds_B _ (actual_arm_return_involutive p hp)).2

theorem actual_spin_cross_side_operator :
    conditionalInterchange actualSpinCrossLinear*actualSideA*
      conditionalInterchange actualSpinCrossLinear=actualSideB actualSpinCrossLinear := by
  apply (actual_side_interchange_builds_B _ ?_).2
  intro X
  change -(-Xᵀ)ᵀ=X
  rw [Matrix.transpose_neg,neg_neg,Matrix.transpose_transpose]

#print axioms actual_two_side_commuting_projectors
#print axioms actual_side_interchange_builds_B
#print axioms actual_side_return_eigenloads
#print axioms actual_registered_arm_side_operator
#print axioms actual_spin_cross_side_operator
end SAQG.Quantum.Section05
