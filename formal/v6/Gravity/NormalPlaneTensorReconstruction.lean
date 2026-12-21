import Gravity.NormalPlaneCofactorKernel
import Gravity.ADM

/-! §29 genuine all-direction reconstruction in the same measured state.
The resolving six directions are explicit unit vectors. Their equality
determines the whole tensor, whereas the three axial tests determine
only the diagonal. The signed trace is not fitted independently. -/
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace SAQG.Full.Gravity.Section29
open SAQG.Gravity
open SAQG.Sections.Gravity

def tensorCofactorWork (D H : Sym3 ℝ) : ℝ :=
  -2*(D.xx*(H.yy*H.zz-H.yz*H.yz)+D.yy*(H.xx*H.zz-H.xz*H.xz)+
  D.zz*(H.xx*H.yy-H.xy*H.xy)+2*D.xy*(H.xz*H.yz-H.zz*H.xy)+
  2*D.xz*(H.xy*H.yz-H.yy*H.xz)+2*D.yz*(H.xy*H.xz-H.xx*H.yz))

def StrainQuadratic.asTensor (q : StrainQuadratic) : Sym3 ℝ :=
  ⟨-q.bc/2,-q.ac/2,-q.ab/2,-q.ef/4,-q.df/4,-q.de/4⟩

def StrainQuadratic.onStrain (q : StrainQuadratic) (H : Sym3 ℝ) : ℝ :=
  q.eval H.xx H.yy H.zz H.xy H.xz H.yz

theorem rankOne_null_actual_tensor (q : StrainQuadratic)
    (h : ∀ x y z, q.rankOne x y z = 0) (H : Sym3 ℝ) :
    q.onStrain H = tensorCofactorWork q.asTensor H := by
  unfold StrainQuadratic.onStrain
  rw [(rankOne_null_iff_cofactor q).mp h]
  unfold tensorCofactorWork StrainQuadratic.asTensor StrainQuadratic.cofactorForm
  ring

def unitAxisSquare (x y z : ℝ) : ℝ := x*x+y*y+z*z
def normalStrain (x y z u v : ℝ) : Sym3 ℝ :=
  ⟨v+(u-v)*x*x,v+(u-v)*y*y,v+(u-v)*z*z,(u-v)*x*y,(u-v)*x*z,(u-v)*y*z⟩
def measuredAxisContraction (D : Sym3 ℝ) (x y z : ℝ) : ℝ :=
  D.xx*x*x+D.yy*y*y+D.zz*z*z+2*D.xy*x*y+2*D.xz*x*z+2*D.yz*y*z
def normalChargeF (D : Sym3 ℝ) (x y z : ℝ) : ℝ :=
  (tr D - measuredAxisContraction D x y z)/2
def normalClockZ (D : Sym3 ℝ) (x y z : ℝ) : ℝ :=
  measuredAxisContraction D x y z / 2

theorem tensor_actual_normal_restriction (D : Sym3 ℝ) (x y z u v : ℝ)
    (hv : unitAxisSquare x y z=1) :
    tensorCofactorWork D (normalStrain x y z u v) =
      -4*normalChargeF D x y z*u*v-4*normalClockZ D x y z*v*v := by
  trans (-4*normalChargeF D x y z*u*v-4*normalClockZ D x y z*v*v +
    2*v*(u-v)*tr D*(1-unitAxisSquare x y z))
  · unfold tensorCofactorWork normalStrain normalChargeF normalClockZ measuredAxisContraction unitAxisSquare tr
    ring
  · simp [hv]

theorem source_normal_condition_implies_rank_one_null (q : StrainQuadratic)
    (h : ∀ x y z : ℝ, unitAxisSquare x y z = 1 → q.rankOne x y z = 0) :
    ∀ x y z, q.rankOne x y z = 0 := by
  intro x y z
  by_cases hS : unitAxisSquare x y z=0
  · have hx : x=0 := sq_eq_zero_iff.mp (by unfold unitAxisSquare at hS; nlinarith [sq_nonneg y,sq_nonneg z])
    have hy : y=0 := sq_eq_zero_iff.mp (by unfold unitAxisSquare at hS; nlinarith [sq_nonneg x,sq_nonneg z])
    have hz : z=0 := sq_eq_zero_iff.mp (by unfold unitAxisSquare at hS; nlinarith [sq_nonneg x,sq_nonneg y])
    simp [hx,hy,hz,StrainQuadratic.rankOne,StrainQuadratic.eval]
  · have hnonneg : 0≤unitAxisSquare x y z := by unfold unitAxisSquare; nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg z]
    let r := Real.sqrt (unitAxisSquare x y z)
    have hr : 0<r := Real.sqrt_pos.2 (lt_of_le_of_ne hnonneg (Ne.symm hS))
    have hrr : r^2=unitAxisSquare x y z := Real.sq_sqrt hnonneg
    have hm : unitAxisSquare (x/r) (y/r) (z/r)=1 := by
      unfold unitAxisSquare at hrr ⊢
      field_simp [hr.ne']
      nlinarith
    have hN := h _ _ _ hm
    have hterm : q.rankOne x y z = r^4*q.rankOne (x/r) (y/r) (z/r) := by
      unfold StrainQuadratic.rankOne StrainQuadratic.eval
      field_simp [hr.ne']
    rw [hterm,hN,mul_zero]

def halfDiag : ℝ := Real.sqrt (1/2)
theorem halfDiag_sq : halfDiag^2 = (1/2:ℝ) := Real.sq_sqrt (by norm_num)

theorem resolving_axes_determine_tensor (D : Sym3 ℝ) (F : ℝ)
    (h0 : normalChargeF D 1 0 0=F) (h1 : normalChargeF D 0 1 0=F)
    (h2 : normalChargeF D 0 0 1=F)
    (h01 : normalChargeF D halfDiag halfDiag 0=F)
    (h02 : normalChargeF D halfDiag 0 halfDiag=F)
    (h12 : normalChargeF D 0 halfDiag halfDiag=F) :
    D = ⟨F,F,F,0,0,0⟩ := by
  have hxx : D.xx=F := by
    simp [normalChargeF,measuredAxisContraction,tr] at h0 h1 h2
    linarith
  have hyy : D.yy=F := by
    simp [normalChargeF,measuredAxisContraction,tr] at h0 h1 h2
    linarith
  have hzz : D.zz=F := by
    simp [normalChargeF,measuredAxisContraction,tr] at h0 h1 h2
    linarith
  have hxy : D.xy=0 := by
    simp [normalChargeF,measuredAxisContraction,tr,hxx,hyy,hzz,mul_assoc,
      show halfDiag*halfDiag=(1/2:ℝ) by simpa [pow_two] using halfDiag_sq] at h01
    linarith
  have hxz : D.xz=0 := by
    simp [normalChargeF,measuredAxisContraction,tr,hxx,hyy,hzz,mul_assoc,
      show halfDiag*halfDiag=(1/2:ℝ) by simpa [pow_two] using halfDiag_sq] at h02
    linarith
  have hyz : D.yz=0 := by
    simp [normalChargeF,measuredAxisContraction,tr,hxx,hyy,hzz,mul_assoc,
      show halfDiag*halfDiag=(1/2:ℝ) by simpa [pow_two] using halfDiag_sq] at h12
    linarith
  rcases D with ⟨a,b,c,d,e,f⟩
  simp_all

theorem all_axis_same_state_adm (q : StrainQuadratic) (F : ℝ)
    (h : ∀ x y z : ℝ, unitAxisSquare x y z = 1 → q.rankOne x y z = 0)
    (hF : ∀ x y z : ℝ, unitAxisSquare x y z = 1 → normalChargeF q.asTensor x y z=F)
    (H : Sym3 ℝ) :
    q.onStrain H = F*kinetic H := by
  rw [rankOne_null_actual_tensor q (source_normal_condition_implies_rank_one_null q h)]
  rw [resolving_axes_determine_tensor q.asTensor F
    (hF 1 0 0 (by norm_num [unitAxisSquare]))
    (hF 0 1 0 (by norm_num [unitAxisSquare]))
    (hF 0 0 1 (by norm_num [unitAxisSquare]))
    (hF halfDiag halfDiag 0 (by unfold unitAxisSquare; nlinarith [halfDiag_sq]))
    (hF halfDiag 0 halfDiag (by unfold unitAxisSquare; nlinarith [halfDiag_sq]))
    (hF 0 halfDiag halfDiag (by unfold unitAxisSquare; nlinarith [halfDiag_sq]))]
  unfold tensorCofactorWork kinetic pair tr
  ring


theorem normal_observations_recover_measured_coefficients
    (q : StrainQuadratic) (x y z Fobs Zobs : ℝ) (ha : unitAxisSquare x y z=1)
    (hn : ∀ x y z : ℝ, unitAxisSquare x y z=1 → q.rankOne x y z=0)
    (h : ∀ u v : ℝ, q.onStrain (normalStrain x y z u v)= -4*Fobs*u*v-4*Zobs*v*v) :
    Fobs=normalChargeF q.asTensor x y z ∧ Zobs=normalClockZ q.asTensor x y z := by
  have eq (u v : ℝ) := (h u v).symm.trans
    ((rankOne_null_actual_tensor q (source_normal_condition_implies_rank_one_null q hn) _).trans
      (tensor_actual_normal_restriction q.asTensor x y z u v ha))
  have h0 := eq 0 1
  have h1 := eq 1 1
  constructor <;> linarith

theorem full_axial_observations_imply_uniform_adm (q : StrainQuadratic)
    (F Z : ℝ → ℝ → ℝ → ℝ)
    (holds : ∀ x y z : ℝ, unitAxisSquare x y z=1 → ∀ u v : ℝ,
      q.onStrain (normalStrain x y z u v) = -4*F x y z*u*v-4*Z x y z*v*v)
    (common : ℝ)
    (hF : ∀ x y z : ℝ, unitAxisSquare x y z=1 → F x y z=common) (H : Sym3 ℝ) :
    q.onStrain H = common*kinetic H := by
  have hn (x y z : ℝ) (hx : unitAxisSquare x y z=1) : q.rankOne x y z=0 := by
    simpa [normalStrain,StrainQuadratic.onStrain,StrainQuadratic.rankOne] using holds x y z hx 1 0
  apply all_axis_same_state_adm q common hn _ H
  intro x y z hx
  rw [← (normal_observations_recover_measured_coefficients q x y z
    (F x y z) (Z x y z) hx hn (holds x y z hx)).1]
  exact hF x y z hx

theorem reconstructed_fixed_lapse_momentum
    (q : StrainQuadratic) (F N volume : ℝ) (hN : N≠0)
    (reconstructed : ∀ H, q.onStrain H = F*kinetic H) (K S : Sym3 ℝ) :
    HasDerivAt (fun x : ℝ => N*volume*q.onStrain (matAdd K (matMul (x/(2*N)) S)))
      (pair (localMomentum (F*volume) K) S) 0 := by
  rw [momentum_pair]
  let a := N*volume*F*kinetic K
  let b := F*volume*(pair K S-tr K*tr S)
  let c := N*volume*F*kinetic S/(2*N)^2
  have hfun : (fun x : ℝ => N*volume*q.onStrain (matAdd K (matMul (x/(2*N)) S)))
      = fun x => a+b*x+c*x^2 := by
    funext x
    rw [reconstructed, kinetic_path]
    dsimp [a,b,c]
    field_simp [hN]
  rw [hfun]
  convert ((hasDerivAt_const 0 a).add ((hasDerivAt_id 0).const_mul b)).add
    (((hasDerivAt_id 0).pow 2).const_mul c) using 1
  · funext x
    simp
  · simp [b]


theorem cofactor_resolution_is_unique (D : Sym3 ℝ)
    (vanishes : ∀ H : Sym3 ℝ, tensorCofactorWork D H=0) :
    D = ⟨0,0,0,0,0,0⟩ := by
  have hn (x y z : ℝ) (hx : unitAxisSquare x y z=1) :
      normalChargeF D x y z=0 := by
    have h0 := (tensor_actual_normal_restriction D x y z 0 1 hx).symm.trans
      (vanishes (normalStrain x y z 0 1))
    have h1 := (tensor_actual_normal_restriction D x y z 1 1 hx).symm.trans
      (vanishes (normalStrain x y z 1 1))
    linarith
  apply resolving_axes_determine_tensor D 0
  · exact hn 1 0 0 (by norm_num [unitAxisSquare])
  · exact hn 0 1 0 (by norm_num [unitAxisSquare])
  · exact hn 0 0 1 (by norm_num [unitAxisSquare])
  · apply hn; unfold unitAxisSquare; nlinarith [halfDiag_sq]
  · apply hn; unfold unitAxisSquare; nlinarith [halfDiag_sq]
  · apply hn; unfold unitAxisSquare; nlinarith [halfDiag_sq]

#print axioms cofactor_resolution_is_unique

#print axioms normal_observations_recover_measured_coefficients
#print axioms full_axial_observations_imply_uniform_adm
#print axioms reconstructed_fixed_lapse_momentum

#print axioms rankOne_null_actual_tensor
#print axioms tensor_actual_normal_restriction
#print axioms source_normal_condition_implies_rank_one_null
#print axioms resolving_axes_determine_tensor
#print axioms all_axis_same_state_adm
end SAQG.Full.Gravity.Section29
