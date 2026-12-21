import Causal.Section12CompactTilt
/-! Connect the compact margin to all original shell-generated tangent
three-planes, including the actual six external tetrahedral caps. -/
namespace SAQG.Causal.FacetTransport.CompactTilt
open Set
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 420000
def timeTip : Vec:=![1,0,0,0]
def leg (R p : ℝ) (i : Link) : Vec:=
  let r:=shellPointXYZ R i
  ![-p,r.1,r.2.1,r.2.2]
def timeForm : Vec→ₗ[ℝ]ℝ:=LinearMap.proj 0
def supportForm (f : Face) : Vec→ₗ[ℝ]ℝ where
  toFun:=face f
  map_add' v w:=by unfold face supportNumerator;simp only [Pi.add_apply];ring
  map_smul' a v:=face_smul a f v
def capForm (R p : ℝ) (f : Face) : Vec→ₗ[ℝ]ℝ:=R•timeForm+p•supportForm f
def capTangent (R p : ℝ) (f : Face) : Submodule ℝ Vec:=
  Submodule.span ℝ (range fun i : {i : Link // i∈shellFace f.1 f.2}=>leg R p i.1)
def internalTangent (R p : ℝ) (f g : Face) : Submodule ℝ Vec:=
  Submodule.span ℝ (insert timeTip (range fun i : {i : Link // i∈shellFace f.1 f.2 ∧ i∈shellFace g.1 g.2}=>leg R p i.1))

theorem cap_tangent_actual (R p : ℝ) (f : Face) {u : Vec} (U : u∈capTangent R p f) : tangent R p u := by
  have E : capTangent R p f≤LinearMap.ker (capForm R p f) := by
    apply Submodule.span_le.mpr;rintro _ ⟨i,rfl⟩
    change R*(-p)+p*supportNumerator _ _ (shellPointXYZ R i.1)=0
    rw [bipyramid_support_plane_table,if_pos i.2];ring
  exact Or.inr (Or.inl ⟨f,E U⟩)
theorem internal_tangent_actual (R p : ℝ) (f g : Face) (F : f≠g) {u : Vec} (U : u∈internalTangent R p f g) : tangent R p u := by
  have E : internalTangent R p f g≤LinearMap.ker (supportForm f-supportForm g) := by
    apply Submodule.span_le.mpr;intro v V
    rcases V with V|⟨i,rfl⟩
    · subst v;change face f timeTip-face g timeTip=0;simp [face,supportNumerator,timeTip]
    · change supportNumerator _ _ (shellPointXYZ R i.1)-supportNumerator _ _ (shellPointXYZ R i.1)=0
      rw [bipyramid_support_plane_table,bipyramid_support_plane_table,if_pos i.2.1,if_pos i.2.2,sub_self]
  exact Or.inr (Or.inr ⟨f,g,F,sub_eq_zero.mp (E U)⟩)
def normalized (v : Vec):=(√(eu v))⁻¹•v
def quadratic (v : Vec) (l : ℝ) (u : Vec):=eu u-l*(dot v u)^2
private theorem ds (a : ℝ) (v w : Vec) : dot (a•v) w=a*dot v w := by
  unfold dot;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;change a*v i*w i=a*(v i*w i);ring
private theorem sd (a : ℝ) (v w : Vec) : dot v (a•w)=a*dot v w := by
  unfold dot;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;change v i*(a*w i)=a*(v i*w i);ring
private theorem es (a : ℝ) (v : Vec) : eu (a•v)=a^2*eu v := by unfold eu;rw [ds,sd];ring
private theorem en (u : Vec) : 0≤eu u:=by unfold eu dot;exact Finset.sum_nonneg (fun i _=>mul_self_nonneg (u i))
private theorem enz {u : Vec} (U : u≠0) : 0<eu u := by
  apply lt_of_le_of_ne (en _);intro Z;apply U;funext i
  have T : u i*u i≤eu u:=Finset.single_le_sum (f:=fun i=>u i*u i) (fun _ _=>mul_self_nonneg _) (Finset.mem_univ i)
  change u i=0;nlinarith
private theorem norm_eu {v : Vec} (E : 0<eu v) : eu (normalized v)=1 := by
  rw [normalized,es,inv_pow,Real.sq_sqrt E.le,inv_mul_cancel₀ E.ne']
theorem actual_compact_spacelike_system {R Y K : ℝ} (R₀ : 0<R) (Y₀ : 0≤Y) (K₀ : 10*Y<R*K) :
    let v:=normalized (V K)
    eu v=1 ∧ ∃ l : ℝ,1<l ∧ quadratic v l v<0 ∧
      (∀ u : Vec,u≠0→dot v u=0→0<quadratic v l u) ∧
      ∀ p : ℝ,p∈Icc 0 Y→∀ u : Vec,u≠0→
      (u 0=0 ∨ (∃ f : Face,u∈capTangent R p f) ∨ (∃ f g : Face,f≠g ∧ u∈internalTangent R p f g))→0<quadratic v l u := by
  have Vn : V K≠0 := by intro F;have A:=congrFun F 1;norm_num [V] at A
  have E:=enz Vn;have N:=norm_eu E
  obtain ⟨l,L,J⟩:=arbitrary_compact_tilt R₀ Y₀ K₀
  refine ⟨N,l,L,?_,?_,?_⟩
  · change eu (normalized (V K))-l*eu (normalized (V K))^2<0;rw [N];linarith
  · intro u U F;unfold quadratic;rw [F];simpa using enz U
  · intro p P u U W
    have T : tangent R p u := by
      rcases W with t|⟨f,t⟩|⟨f,g,n,t⟩;exact Or.inl t;exact cap_tangent_actual _ _ _ t;exact internal_tangent_actual _ _ _ _ n t
    let a:=(√(eu u))⁻¹
    have S : 0<a:=inv_pos.mpr (Real.sqrt_pos.mpr (enz U))
    have B:=J p P (a•u) (norm_eu (enz U)) (tangent_scale R p a T)
    change 0<eu u-l*(dot (normalized (V K)) u)^2
    have T' : 0<eu (a•u)-l*(dot (normalized (V K)) (a•u))^2 := by
      rw [show eu (a•u)=1 from norm_eu (enz U),normalized,ds,show (√(eu (V K)))⁻¹*dot (V K) (a•u)=dot (V K) (a•u)/√(eu (V K)) by ring]
      exact B
    rw [es,sd,mul_pow] at T';apply pos_of_mul_pos_right (a:=(a^2)) _ (sq_nonneg _)
    nlinarith only [T']
#print axioms cap_tangent_actual
#print axioms internal_tangent_actual
#print axioms actual_compact_spacelike_system
end
end SAQG.Causal.FacetTransport.CompactTilt
