import Causal.Section12CompactFacets
namespace SAQG.Causal.FacetTransport.CompactTilt
open Set
open scoped Matrix BigOperators
noncomputable section
def spatialSq (u : Vec):=(u 1)^2+(u 2)^2+(u 3)^2
private theorem tilt_length (K : ℝ):eu (V K)=K^2+55/3 := by
  have s:=Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  norm_num [eu,dot,V,Fin.sum_univ_four]
  field_simp <;> nlinarith
private theorem tilt_spatial (K : ℝ) : spatialSq (normalized (V K))=(55/3)/(K^2+55/3) := by
  have s:=Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  have E : 0<K^2+55/3 := by positivity
  change ((√(eu (V K)))⁻¹*1)^2+((√(eu (V K)))⁻¹*(5/√3))^2+((√(eu (V K)))⁻¹*3)^2=_
  rw [tilt_length]
  simp only [mul_pow,inv_pow,Real.sq_sqrt E.le,div_pow,s,one_pow,mul_one]
  field_simp <;> ring
theorem arbitrarily_close_compact_metric {R Y tol eps : ℝ} (R₀ : 0<R) (Y₀ : 0≤Y) (T : 0<tol) (E : 0<eps) :
    ∃ v : Vec,∃ l : ℝ,eu v=1 ∧ 0<v 0 ∧ spatialSq v<tol^2 ∧ 1<l ∧ l<1+eps ∧ quadratic v l v<0 ∧
      0<quadratic v l timeTip ∧ (∀ u : Vec,u≠0→dot v u=0→0<quadratic v l u) ∧
      ∀ p : ℝ,p∈Icc 0 Y→∀ u : Vec,u≠0→(u 0=0 ∨ (∃ f : Face,u∈capTangent R p f) ∨
        (∃ f g : Face,f≠g ∧ u∈internalTangent R p f g))→0<quadratic v l u := by
  obtain ⟨K,KL⟩:=exists_gt (max (10*Y/R) (5/tol))
  have A : 10*Y<R*K:=by have F:=(div_lt_iff₀ R₀).mp ((le_max_left _ _).trans_lt KL);linarith
  have B : 5<K*tol:=(div_lt_iff₀ T).mp ((le_max_right _ _).trans_lt KL)
  have K₀ : 0<K:= (div_pos (by norm_num : (0:ℝ)<5) T).trans ((le_max_right _ _).trans_lt KL)
  have D : 0<K^2+55/3:=by positivity
  let v:=normalized (V K)
  obtain ⟨N,l₀,L,Q,O,F⟩:=actual_compact_spacelike_system R₀ Y₀ A
  let s:=min ((l₀-1)/2) (eps/2)
  have S : 0<s:=lt_min (by linarith) (by linarith)
  have Sl : 1+s≤l₀:=by have G:=min_le_left ((l₀-1)/2) (eps/2);dsimp [s];linarith
  have Se : 1+s<1+eps:=by have G:=min_le_right ((l₀-1)/2) (eps/2);dsimp [s];linarith
  have smaller (u : Vec):quadratic v l₀ u≤quadratic v (1+s) u:= by
    unfold quadratic;linarith [mul_le_mul_of_nonneg_right Sl (sq_nonneg (dot v u))]
  have Ts : timeTip≠0:=by intro h;have z:=congrFun h 0;norm_num [timeTip] at z
  have tI : timeTip∈internalTangent R 0 (true,0) (false,0) := Submodule.subset_span (mem_insert _ _)
  have pI : (0:ℝ)∈Icc 0 Y:=⟨le_rfl,Y₀⟩
  refine ⟨v,1+s,N,?_,?_,by linarith,Se,?_,(F 0 pI timeTip Ts (Or.inr (Or.inr ⟨_,_,by decide,tI⟩))).trans_le (smaller _),
    fun u n o=>(O u n o).trans_le (smaller _),fun p P u U W=>(F p P u U W).trans_le (smaller _)⟩
  · change (√(eu (V K)))⁻¹*K>0;rw [tilt_length];positivity
  · change spatialSq (normalized (V K))<tol^2;rw [tilt_spatial,div_lt_iff₀ D]
    nlinarith [mul_self_lt_mul_self (by norm_num : (0:ℝ)≤5) B,sq_nonneg tol]
  · change eu v-(1+s)*eu v^2<0;change eu v=1 at N;rw [N];linarith
#print axioms arbitrarily_close_compact_metric
end
end SAQG.Causal.FacetTransport.CompactTilt
