import Causal.UniformActualCutMargins
import Mathlib.Topology.Order.Compact
/-! The manuscript's metric-selection argument on ANY bounded positive-height
range; no inference from a precomputed det table on [1,3]. Coordinates here
are actual Cartesian shell coordinates, with the six original face normals. -/
namespace SAQG.Causal.FacetTransport.CompactTilt
open Set Filter
open scoped BigOperators Matrix Topology
noncomputable section
set_option maxHeartbeats 700000
abbrev Vec:=Fin 4→ℝ
abbrev Face:=Bool×Fin 3
def dot (u v : Vec):=∑ i,u i*v i
def eu (u : Vec):=dot u u
def face (j : Face) (u : Vec):=SAQG.Causal.supportNumerator j.1 j.2 (u 1,u 2,u 3)
def V (K : ℝ) : Vec:=![K,1,5/√3,3]
def tangent (R p : ℝ) (w : Vec):=w 0=0 ∨ (∃ j : Face,R*w 0+p*face j w=0) ∨
    (∃ i j : Face,i≠j ∧ face i w=face j w)
theorem face_smul (a : ℝ) (j : Face) (v : Vec) : face j (a•v)=a*face j v := by
  unfold face supportNumerator;simp [Pi.smul_apply,smul_eq_mul];ring
theorem tangent_scale (R p k : ℝ) {u : Vec} (T : tangent R p u) : tangent R p (k•u) := by
  rcases T with S|⟨j,J⟩|⟨i,j,N,E⟩
  · left;simp [Pi.smul_apply,S]
  · right;left;refine ⟨j,?_⟩;rw [face_smul];change R*(k*u 0)+p*(k*face j u)=0
    linear_combination k*J
  · right;right;exact ⟨i,j,N,by rw [face_smul,face_smul,E]⟩
theorem face_V (j : Face) (K : ℝ) : face j (V K)=(referenceFaceSlope j.1 j.2:ℝ) :=
    actual_chronological_support_clock j.1 j.2
private theorem face_low (j : Face) : (-10:ℝ)≤(referenceFaceSlope j.1 j.2:ℝ) := by
  rcases j with ⟨c,k⟩;cases c <;> fin_cases k <;> norm_num [referenceFaceSlope]
private theorem face_ne {i j : Face} (N : i≠j) : referenceFaceSlope i.1 i.2≠referenceFaceSlope j.1 j.2 := by
  intro E;obtain ⟨e,f⟩:=(reference_facet_clock_distinct ..).mp E;exact N (Prod.ext e f)
theorem actual_V_transverse {R p Y K : ℝ} (R₀ : 0<R) (P₀ : 0≤p) (PY : p≤Y) (KL : 10*Y<R*K) :
    ¬tangent R p (V K) := by
  have K₀ : 0<K := by by_contra! H;nlinarith [mul_nonpos_of_nonneg_of_nonpos R₀.le H]
  rintro (Z|⟨j,Z⟩|⟨i,j,N,F⟩)
  · exact K₀.ne' Z
  · rw [face_V] at Z;change R*K+p*(referenceFaceSlope j.1 j.2:ℝ)=0 at Z
    nlinarith [mul_le_mul_of_nonneg_left (face_low j) P₀]
  · simp only [face_V,Rat.cast_inj] at F;exact face_ne N F
private theorem eu_nn (u : Vec) : 0≤eu u:=by unfold eu dot;exact Finset.sum_nonneg (fun i _=>mul_self_nonneg (u i))
private theorem residual_identity (u v : Vec) (U : eu u=1) :
    eu (v-dot v u • u)=eu v-(dot v u)^2 := by
  change (∑ i,(v i-dot v u*u i)*(v i-dot v u*u i))=_
  have E (i : Fin 4) : (v i-dot v u*u i)*(v i-dot v u*u i)=v i*v i-2*dot v u*(v i*u i)+(dot v u)^2*(u i*u i) := by ring
  simp_rw [E];rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum]
  change eu v-2*dot v u*dot v u+(dot v u)^2*eu u=_;rw [U];ring
private theorem eu_coord (u : Vec) (j : Fin 4) : u j*u j≤eu u:=
  Finset.single_le_sum (f:=fun i=>u i*u i) (fun i _=>mul_self_nonneg _) (Finset.mem_univ j)
private theorem eu_eq_zero {u : Vec} (H : eu u=0) : u=0 := by
  funext i;have A:=eu_coord u i;rw [H] at A;change u i=0;nlinarith [sq_nonneg (u i)]
private theorem strict_gap {R p : ℝ} {u v : Vec} (U : eu u=1) (T : tangent R p u) (Vt : ¬tangent R p v) :
    0<eu v-(dot v u)^2 := by
  rw [←residual_identity u v U];apply lt_of_le_of_ne (eu_nn _) ;intro Z
  have F:=sub_eq_zero.mp (eu_eq_zero Z.symm)
  exact Vt (F ▸ tangent_scale R p (dot v u) T)
private theorem cface (j : Face) : Continuous (face j) := by unfold face supportNumerator;fun_prop
private theorem cdot (v : Vec) : Continuous (dot v) := by unfold dot;fun_prop
private theorem ceu : Continuous eu := by unfold eu dot;fun_prop
private theorem ctangent (R : ℝ) : IsClosed {q : ℝ×Vec | tangent R q.1 q.2} := by
  let A : Set (ℝ×Vec):={q | q.2 0=0}
  let B (i : Face) : Set (ℝ×Vec):={q | R*q.2 0+q.1*face i q.2=0}
  let F (ij : {ij : Face×Face // ij.1≠ij.2}) : Set (ℝ×Vec):={q | face ij.1.1 q.2=face ij.1.2 q.2}
  have E : {q : ℝ×Vec | tangent R q.1 q.2}=A ∪ ((⋃ j,B j)∪(⋃ j,F j)) := by
    ext q;simp only [tangent,A,B,F,mem_setOf_eq,mem_union,mem_iUnion];constructor
    · rintro (h|⟨j,h⟩|⟨i,j,n,h⟩);exact Or.inl h;exact Or.inr (Or.inl ⟨j,h⟩);exact Or.inr (Or.inr ⟨⟨(i,j),n⟩,h⟩)
    · rintro (h|⟨j,h⟩|⟨j,h⟩);exact Or.inl h;exact Or.inr (Or.inl ⟨j,h⟩);exact Or.inr (Or.inr ⟨_,_,j.2,h⟩)
  rw [E];apply IsClosed.union (isClosed_eq (by fun_prop) continuous_const);apply IsClosed.union
  · apply isClosed_iUnion_of_finite;intro i;apply isClosed_eq _ continuous_const
    exact (continuous_const.mul ((continuous_apply 0).comp continuous_snd)).add (continuous_fst.mul ((cface i).comp continuous_snd))
  · apply isClosed_iUnion_of_finite;intro j;exact isClosed_eq ((cface _).comp continuous_snd) ((cface _).comp continuous_snd)

private theorem rank_margin {e m d : ℝ} (E : 0<e) (M : 0<m) (B : m≤e-d^2) :
    0<1-(1+m/(2*e))*(d/√e)^2 := by
  rw [div_pow,Real.sq_sqrt E.le,sub_pos]
  have H : (1+m/(2*e))*d^2<e := by
    rw [show (1+m/(2*e))*d^2=(2*e*d^2+m*d^2)/(2*e) by field_simp <;> ring,div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg M.le (show 0≤e-d^2 by linarith),mul_le_mul_of_nonneg_left B E.le,mul_pos M E]
  rwa [←mul_div_assoc,div_lt_one E]
theorem arbitrary_compact_tilt {R Y K : ℝ} (R₀ : 0<R) (Y₀ : 0≤Y) (K₀ : 10*Y<R*K) :
    ∃ lam : ℝ,1<lam ∧ ∀ p : ℝ,p∈Icc 0 Y→∀ w : Vec,eu w=1→tangent R p w→
      0<1-lam*((dot (V K) w)/√(eu (V K)))^2 := by
  let v:=V K
  let S : Set (ℝ×Vec):=(Icc 0 Y ×ˢ Icc (fun _=>-1) (fun _=>1)) ∩
    ({q | eu q.2=1} ∩ {q | tangent R q.1 q.2})
  have C : IsCompact S := (isCompact_Icc.prod isCompact_Icc).inter_right ((isClosed_eq (ceu.comp continuous_snd) continuous_const).inter (ctangent R))
  have membership (p : ℝ) (P : p∈Icc 0 Y) (u : Vec) (U : eu u=1) (T : tangent R p u) : (p,u)∈S := by
    refine ⟨⟨P,⟨?_,?_⟩⟩,U,T⟩ <;> intro i <;> have J:=eu_coord u i <;> rw [U] at J
    · change -1≤u i;nlinarith [sq_nonneg (u i+1)]
    · change u i≤1;nlinarith [sq_nonneg (u i-1)]
  by_cases N : S.Nonempty
  · have fC : Continuous (fun z : ℝ×Vec=>eu v-(dot v z.2)^2) :=continuous_const.sub (((cdot v).comp continuous_snd).pow 2)
    obtain ⟨z,Z,minim⟩:=C.exists_isMinOn N fC.continuousOn
    let m:=eu v-(dot v z.2)^2
    have M : 0<m:=strict_gap Z.2.1 Z.2.2 (actual_V_transverse R₀ Z.1.1.1 Z.1.1.2 K₀)
    have E : 0<eu v := by dsimp [m] at M;nlinarith [sq_nonneg (dot v z.2)]
    refine ⟨1+m/(2*eu v),lt_add_of_pos_right _ (div_pos M (by positivity)),?_⟩
    intro p P w U T
    have b : m≤eu v-(dot v w)^2:=(isMinOn_iff.mp minim) (p,w) (membership p P w U T)
    exact rank_margin E M b
  · exact ⟨2,by norm_num,fun p P u U T=>False.elim (N ⟨(p,u),membership p P u U T⟩)⟩
#print axioms actual_V_transverse
#print axioms arbitrary_compact_tilt
end
end SAQG.Causal.FacetTransport.CompactTilt
