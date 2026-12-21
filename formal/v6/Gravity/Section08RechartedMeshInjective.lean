import Gravity.ReggeChartShapeTransport
import Gravity.AffineCellBoundary
import Mathlib.Topology.Order.IntermediateValue

/-! A single affine reconstruction of a smooth chart on the actual
common vertices preserves mesh intersections on convex chart patches.
Small errors in the cell Jacobians do not accumulate with the number
of crossed cells, and no global injectivity of the reconstructed map
is assumed. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric AffineStar SimplexStokes
open scoped Topology
noncomputable section
set_option maxHeartbeats 1400000

variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite I]

omit [NormedSpace ℝ E] in
theorem finite_closed_cover_local_pair_bound (K : Set E) (C : I→Set E)
    (closed : ∀ i,IsClosed (C i)) (cover : ∀ x∈K,∃ i,x∈C i)
    (F : E→E) (a : ℝ)
    (localBound : ∀ i x y,x∈C i → y∈C i → ‖F y-F x‖≤a*‖y-x‖)
    (x : E) :
    ∀ᶠ y in 𝓝[K] x,‖F y-F x‖≤a*‖y-x‖ := by
  have A (i : I) : ∀ᶠ y in 𝓝[K] x, y∈C i → x∈C i := by
    by_cases H : x∈C i
    · exact Eventually.of_forall fun _ _=>H
    · have N : (C i)ᶜ∈𝓝 x := (closed i).isOpen_compl.mem_nhds H
      have S : ∀ᶠ y in 𝓝[K] x,y∈(C i)ᶜ := mem_nhdsWithin_of_mem_nhds N
      exact S.mono (fun _ ny hy => (ny hy).elim)
  filter_upwards [Filter.eventually_all.mpr A,self_mem_nhdsWithin] with y HY Y
  obtain ⟨i,hi⟩ := cover y Y
  exact localBound i x y (HY i hi) hi

theorem finite_closed_cover_global_pair_bound (K : Set E) (hK : Convex ℝ K) (C : I→Set E)
    (closed : ∀ i,IsClosed (C i)) (cover : ∀ x∈K,∃ i,x∈C i)
    (F : E→E) (a : ℝ) (ha : 0≤a)
    (localBound : ∀ i x y,x∈C i → y∈C i → ‖F y-F x‖≤a*‖y-x‖)
    (x y : E) (hx : x∈K) (hy : y∈K) : ‖F y-F x‖≤a*‖y-x‖ := by
  have L p := finite_closed_cover_local_pair_bound K C closed cover F a localBound p
  have cF : ContinuousOn F K := by
    apply Metric.continuousOn_iff.mpr
    intro p _ e he
    obtain ⟨r,hr,N⟩ := Metric.mem_nhdsWithin_iff.mp (L p)
    refine ⟨min r (e/(a+1)),lt_min hr (div_pos he (by linarith)),fun q Q hq=>?_⟩
    have N' := N ⟨mem_ball.2 (hq.trans_le (min_le_left _ _)),Q⟩
    change ‖F q-F p‖≤a*‖q-p‖ at N'
    rw [dist_eq_norm] at hq ⊢
    have S := hq.trans_le (min_le_right r (e/(a+1)))
    have J := (lt_div_iff₀ (by linarith : 0<a+1)).mp S
    linarith [norm_nonneg (q-p)]
  let γ : ℝ→E := fun t=>x+t • (y-x)
  have G0 : γ 0=x := by simp [γ]
  have G1 : γ 1=y := by simp [γ]
  have cγ : Continuous γ := by unfold γ; fun_prop
  have M : MapsTo γ (Icc 0 1) K := by
    intro t ht
    have M' : (1-t) • x+t • y∈K := hK hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
    convert M' using 1
    unfold γ
    rw [smul_sub,sub_smul,one_smul]
    abel
  let W : Set ℝ := {t | ‖F (γ t)-F x‖≤a*t*‖y-x‖}
  have cW : ContinuousOn (fun t=>‖F (γ t)-F x‖-a*t*‖y-x‖) (Icc (0:ℝ) 1) :=
    ((cF.comp cγ.continuousOn M).sub continuousOn_const).norm.sub (by fun_prop)
  have wClosed : IsClosed (W ∩ Icc 0 1) := by
    rw [inter_comm]
    convert cW.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a:=(0:ℝ))) using 1
    ext t
    simp [W]
  have W0 : 0∈W := by simp [W,G0]
  have W1 : 1∈W := by
    apply wClosed.mem_of_ge_of_forall_exists_gt W0 (zero_le_one : (0:ℝ)≤1)
    intro t ht
    have htI : t∈Icc (0:ℝ) 1 := Ico_subset_Icc_self ht.2
    have N : ∀ᶠ u in 𝓝[Icc (0:ℝ) 1] t,‖F (γ u)-F (γ t)‖≤a*‖γ u-γ t‖ :=
      ((cγ.continuousOn t htI).tendsto_nhdsWithin M).eventually (L (γ t))
    obtain ⟨d,hd,P⟩ := Metric.mem_nhdsWithin_iff.mp N
    let u := t+min (d/2) ((1-t)/2)
    have htu : t<u := by
      unfold u
      exact lt_add_of_pos_right _ (lt_min (by positivity) (by linarith [ht.2.2]))
    have hu1 : u≤1 := by
      have := min_le_right (d/2) ((1-t)/2)
      dsimp [u]
      linarith [ht.2.2]
    have huD : u∈ball t d := by
      rw [mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr htu)]
      have H := min_le_left (d/2) ((1-t)/2)
      dsimp [u]
      linarith
    have HB := P ⟨huD,⟨htI.1.trans htu.le,hu1⟩⟩
    have equ : γ u-γ t=(u-t) • (y-x) := by dsimp [γ]; rw [sub_smul]; abel
    change ‖F (γ u)-F (γ t)‖≤a*‖γ u-γ t‖ at HB
    rw [equ,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr htu.le)] at HB
    have BC : ‖F (γ t)-F x‖≤a*t*‖y-x‖ := ht.1
    refine ⟨u,?_,htu,hu1⟩
    change ‖F (γ u)-F x‖≤a*u*‖y-x‖
    calc
      _ ≤ ‖F (γ u)-F (γ t)‖+‖F (γ t)-F x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ a*((u-t)*‖y-x‖)+a*t*‖y-x‖ := add_le_add HB BC
      _ = _ := by ring
  change ‖F (γ 1)-F x‖≤a*1*‖y-x‖ at W1
  simpa only [G1,mul_one] using W1

def rechartAffinePiece (S : AffineCell) (Ψ : Coord→Coord) (x : Coord) : Coord :=
  Ψ S.base+S.vertexJacobian Ψ (x-S.base)

theorem rechartAffinePiece_originalVertex (S : AffineCell) (h : 0<S.h)
    (Ψ : Coord→Coord) (i : Vtx) : rechartAffinePiece S Ψ (S.vertex i)=Ψ (S.vertex i) := by
  have h0 : S.vertex none=S.base := by simp [AffineCell.vertex,refVertex]
  unfold rechartAffinePiece
  rw [←h0,S.vertexJacobian_spoke h Ψ i]
  abel

theorem rechartAffinePiece_common_face (S T : AffineCell) (Ψ : Coord→Coord)
    (hS : 0<S.h) (hT : 0<T.h) (z : Coord)
    (h : z∈convexHull ℝ (Set.range S.vertex ∩ Set.range T.vertex)) :
    rechartAffinePiece S Ψ z=rechartAffinePiece T Ψ z := by
  let A := {x | rechartAffinePiece S Ψ x=rechartAffinePiece T Ψ x}
  have cv : Convex ℝ A := by
    intro u hu v hv a b _ _ hab
    have D (U : AffineCell) :
        rechartAffinePiece U Ψ (a • u+b • v)=
          a • rechartAffinePiece U Ψ u+b • rechartAffinePiece U Ψ v := by
      unfold rechartAffinePiece
      rw [show a • u+b • v-U.base=a • (u-U.base)+b • (v-U.base) by
        rw [smul_sub,smul_sub]
        have H : a • U.base+b • U.base=U.base := by rw [←add_smul,hab,one_smul]
        calc
          _ = a • u+b • v-(a • U.base+b • U.base) := by rw [H]
          _ = _ := by abel,map_add,map_smul,map_smul]
      have e : a • Ψ U.base+b • Ψ U.base=Ψ U.base := by rw [←add_smul,hab,one_smul]
      rw [smul_add,smul_add]
      conv_lhs => rw [←e]
      abel
    change rechartAffinePiece S Ψ (a • u+b • v)=rechartAffinePiece T Ψ (a • u+b • v)
    rw [D S,D T,(show rechartAffinePiece S Ψ u=rechartAffinePiece T Ψ u from hu),
      (show rechartAffinePiece S Ψ v=rechartAffinePiece T Ψ v from hv)]
  have inc : Set.range S.vertex ∩ Set.range T.vertex ⊆ A := by
    rintro x ⟨⟨i,rfl⟩,⟨j,hj⟩⟩
    change rechartAffinePiece S Ψ (S.vertex i)=rechartAffinePiece T Ψ (S.vertex i)
    exact (rechartAffinePiece_originalVertex S hS Ψ i).trans
      (hj ▸ rechartAffinePiece_originalVertex T hT Ψ j).symm
  exact convexHull_min inc cv h

theorem original_affine_recharted_mesh_injective (S : I→AffineCell) (Ψ : Coord→Coord)
    (K : Set Coord) (hK : Convex ℝ K) (L : Coord→L[ℝ] Coord) (d a : ℝ)
    (hd : a<d) (ha : 0≤a) (hL : ∀ v,d*‖v‖≤‖L v‖)
    (cover : ∀ x∈K,∃ i,x∈(S i).physicalSimplex)
    (hs : ∀ i,0<(S i).h)
    (faces : ∀ i j x,x∈(S i).physicalSimplex → x∈(S j).physicalSimplex →
      x∈convexHull ℝ (Set.range (S i).vertex ∩ Set.range (S j).vertex))
    (drift : ∀ i,‖(S i).vertexJacobian Ψ-L‖≤a) :
    ∃ F : Coord→Coord,
      (∀ i x,x∈(S i).physicalSimplex → F x=rechartAffinePiece (S i) Ψ x) ∧
      InjOn F K ∧ ∀ x∈K,∀ y∈K,(d-a)*‖y-x‖≤‖F y-F x‖ := by
  classical
  let F : Coord→Coord := fun x=>if h : ∃ i,x∈(S i).physicalSimplex then
    rechartAffinePiece (S (Classical.choose h)) Ψ x else 0
  have re (i : I) (x : Coord) (hx : x∈(S i).physicalSimplex) :
      F x=rechartAffinePiece (S i) Ψ x := by
    unfold F
    have E : ∃ j,x∈(S j).physicalSimplex := ⟨i,hx⟩
    rw [dite_eq_left E]
    exact rechartAffinePiece_common_face _ _ Ψ (hs _) (hs i) x (faces _ i x E.choose_spec hx)
  refine ⟨F,re,?_⟩
  suffices bound : ∀ x∈K,∀ y∈K,(d-a)*‖y-x‖≤‖F y-F x‖ by
    refine ⟨?_,bound⟩
    intro x hx y hy H
    have B := bound x hx y hy
    rw [H,sub_self,norm_zero] at B
    exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      (nonpos_of_mul_nonpos_right B (sub_pos.mpr hd)) (norm_nonneg _)))).symm
  intro x hx y hy
  let e := fun z=>F z-L z
  have eb i x y (hx : x∈(S i).physicalSimplex) (hy : y∈(S i).physicalSimplex) :
      ‖e y-e x‖≤a*‖y-x‖ := by
    have E : e y-e x=((S i).vertexJacobian Ψ-L) (y-x) := by
      simp only [e,re i x hx,re i y hy,rechartAffinePiece,map_sub]
      have B (u : Coord) : ((S i).vertexJacobian Ψ-L) u=(S i).vertexJacobian Ψ u-L u := rfl
      simp only [B]
      abel
    rw [E]
    exact (((S i).vertexJacobian Ψ-L).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (drift i) (norm_nonneg _))
  have EN := finite_closed_cover_global_pair_bound K hK (fun i=>(S i).physicalSimplex)
    (fun i=>(S i).physicalSimplex_compact.isClosed) cover e a ha eb x y hx hy
  have D : L (y-x)=(F y-F x)-(e y-e x) := by unfold e; rw [map_sub]; abel
  have B := hL (y-x)
  rw [D] at B
  have U : ‖F y-F x-(e y-e x)‖≤‖F y-F x‖+a*‖y-x‖ :=
    (norm_sub_le _ _).trans (add_le_add_right EN _)
  have H := B.trans U
  rw [sub_mul]
  linarith only [H]

#print axioms finite_closed_cover_global_pair_bound
#print axioms rechartAffinePiece_common_face
#print axioms original_affine_recharted_mesh_injective
end
end SAQG.Sections.Gravity.ReggeInterpolation
