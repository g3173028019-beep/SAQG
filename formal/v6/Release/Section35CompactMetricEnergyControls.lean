import Release.Section35UniformSlabEnergy
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! On an actual compact coefficient chart, the relative coefficient
bounds used by the mass-independent energy inequality follow by
compactness and strict positive spatial metric, not from a constraint on
the mass or on the particular solution. -/
namespace SAQG.Release.Section35
open Set Metric Matrix BigOperators
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem compact_positive_coefficients_relative_bounds {X : Type*} [TopologicalSpace X]
    (K : Set X) (hK : IsCompact K) (a da J dJ : X→ℝ)
    (aC : ContinuousOn a K) (daC : ContinuousOn da K)
    (JC : ContinuousOn J K) (dJC : ContinuousOn dJ K)
    (ah : ∀ x∈K,0<a x) (Jh : ∀ x∈K,0<J x) :
    ∃ C L : ℝ, 0≤C ∧ 0≤L ∧ ∀ x∈K, -da x≤C*a x ∧ dJ x≤C*J x ∧ J x≤L*a x := by
  have RA := daC.neg.div aC (fun x hx=>(ah x hx).ne')
  have RJ := dJC.div JC (fun x hx=>(Jh x hx).ne')
  have RL := JC.div aC (fun x hx=>(ah x hx).ne')
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn RA
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn RJ
  obtain ⟨L,hL⟩ := hK.exists_bound_of_continuousOn RL
  let C := max 0 (max A B)
  let L' := max 0 L
  refine ⟨C,L',le_max_left _ _,le_max_left _ _,?_⟩
  intro x hx
  have H₁ : ‖-da x/a x‖≤A := hA x hx
  have H₂ : ‖dJ x/J x‖≤B := hB x hx
  have H₃ : ‖J x/a x‖≤L := hL x hx
  have n (r : ℝ) : r≤‖r‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
  exact ⟨(div_le_iff₀ (ah x hx)).mp ((n _).trans (H₁.trans
      ((le_max_left A B).trans (le_max_right _ _)))),
    (div_le_iff₀ (Jh x hx)).mp ((n _).trans (H₂.trans
      ((le_max_right A B).trans (le_max_right _ _)))),
    (div_le_iff₀ (ah x hx)).mp ((n _).trans (H₃.trans (le_max_right _ _)))⟩

/-- An actual positive bilinear tensor on a compact base has a uniform
relative bound for any continuous companion tensor, measured on the
same direction. Homogeneity restores every spatial covector from its
unit normalization. -/
theorem compact_quadratic_relative_bound {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (K : Set X) (hK : IsCompact K) (A B : X→E→ℝ)
    (hA : ∀ x∈K,∀ v≠0,0<A x v)
    (hAh : ∀ x c v,A x (c • v)=c^2*A x v)
    (hBh : ∀ x c v,B x (c • v)=c^2*B x v)
    (AC : ContinuousOn (fun p : X × E=>A p.1 p.2) (K ×ˢ sphere 0 1))
    (BC : ContinuousOn (fun p : X × E=>B p.1 p.2) (K ×ˢ sphere 0 1)) :
    ∃ C≥0,∀ x∈K,∀ v,0≤A x v ∧ |B x v|≤C*A x v := by
  let P := K ×ˢ sphere (0:E) 1
  have Pc : IsCompact P := hK.prod (isCompact_sphere _ _)
  have hA0 (x : X) : A x 0=0 := by simpa using hAh x 0 (0:E)
  have hB0 (x : X) : B x 0=0 := by simpa using hBh x 0 (0:E)
  have norm_unit (v : E) (hv : v≠0) : ‖v‖⁻¹ • v ∈ sphere (0:E) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (norm_nonneg v),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  by_cases H : P.Nonempty
  · obtain ⟨q,hq,hmin⟩ := Pc.exists_isMinOn H AC
    let a := A q.1 q.2
    have a0 : 0<a := hA q.1 hq.1 q.2 (by
      intro eq0
      have Y : q.2∈sphere (0:E) 1 := hq.2
      simp [eq0] at Y)
    obtain ⟨b,hb⟩ := Pc.exists_bound_of_continuousOn BC
    let C := max 0 b/a
    refine ⟨C,by positivity,?_⟩
    intro x hx v
    rcases eq_or_ne v 0 with rfl|hv
    · simp [hA0,hB0]
    · let u := ‖v‖⁻¹ • v
      have Pxu : (x,u)∈P := ⟨hx,norm_unit v hv⟩
      have minA : a≤A x u := hmin Pxu
      have Hv : ‖v‖ • u=v := by
        unfold u
        rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv),one_smul]
      have av : A x v=‖v‖^2*A x u := by rw [←hAh x ‖v‖ u,Hv]
      have bv : B x v=‖v‖^2*B x u := by rw [←hBh x ‖v‖ u,Hv]
      have hb' : |B x u|≤b := by simpa only [Real.norm_eq_abs] using hb (x,u) Pxu
      have U : |B x u|≤C*A x u := by
        apply hb'.trans
        calc
          _ ≤ max 0 b := le_max_right _ _
          _ = C*a := by unfold C; field_simp [a0.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left minA (by unfold C; positivity)
      refine ⟨(hA x hx v hv).le,?_⟩
      rw [av,bv,abs_mul,abs_of_nonneg (sq_nonneg _),←mul_assoc C, mul_comm C (‖v‖^2),mul_assoc]
      exact mul_le_mul_of_nonneg_left U (sq_nonneg _)
  · refine ⟨0,le_rfl,fun x hx v=>?_⟩
    rcases eq_or_ne v 0 with rfl|hv
    · simp [hA0,hB0]
    · exact (H ⟨(x,‖v‖⁻¹ • v),hx,norm_unit v hv⟩).elim

/-- Spatial matrix form of the compact chart bound. The hypothesis of
strict positivity is the inverse spatial metric's positive definite
quadratic form; the time derivative only needs continuous components. -/
theorem compact_spatial_flux_matrix_relative_bound {X : Type*} [TopologicalSpace X]
    (K : Set X) (hK : IsCompact K) (b db : X→Matrix (Fin 3) (Fin 3) ℝ)
    (bC : ∀ i j,ContinuousOn (fun x=>b x i j) K)
    (dbC : ∀ i j,ContinuousOn (fun x=>db x i j) K)
    (hp : ∀ x∈K,∀ v : Fin 3→ℝ,v≠0 → 0 < v ⬝ᵥ (b x *ᵥ v)) :
    ∃ C≥0,∀ x∈K,∀ v : Fin 3→ℝ,0≤v ⬝ᵥ (b x *ᵥ v) ∧
      |v ⬝ᵥ (db x *ᵥ v)|≤C*(v ⬝ᵥ (b x *ᵥ v)) := by
  let A := fun (x : X) (v : Fin 3→ℝ)=>v ⬝ᵥ (b x *ᵥ v)
  let B := fun (x : X) (v : Fin 3→ℝ)=>v ⬝ᵥ (db x *ᵥ v)
  let P := K ×ˢ sphere (0:Fin 3→ℝ) 1
  have H (m : X→Matrix (Fin 3) (Fin 3) ℝ) (h : ∀ i j,ContinuousOn (fun x=>m x i j) K) :
      ContinuousOn (fun p : X × (Fin 3→ℝ)=>p.2 ⬝ᵥ (m p.1 *ᵥ p.2)) P := by
    simp_rw [Matrix.dot_mulVec_eq_sum_sum]
    apply continuousOn_finsetSum _ fun i _=>?_
    apply continuousOn_finsetSum _ fun j _=>?_
    have M : ContinuousOn (fun p : X × (Fin 3→ℝ)=>m p.1 j i) P :=
      (h j i).comp continuous_fst.continuousOn (fun _ hp=>hp.1)
    have V (i : Fin 3) : ContinuousOn (fun p : X × (Fin 3→ℝ)=>p.2 i) P :=
      (continuous_apply i |>.comp continuous_snd).continuousOn
    exact ((V j).mul M).mul (V i)
  have hom (m : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) (v : Fin 3→ℝ) :
      (c • v) ⬝ᵥ (m *ᵥ (c • v))=c^2*(v ⬝ᵥ (m *ᵥ v)) := by
    simp only [Matrix.dot_mulVec_eq_sum_sum,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  exact compact_quadratic_relative_bound K hK A B hp (fun x=>hom (b x)) (fun x=>hom (db x))
    (H b bC) (H db dbC)

#print axioms compact_positive_coefficients_relative_bounds
#print axioms compact_quadratic_relative_bound
#print axioms compact_spatial_flux_matrix_relative_bound
end
end SAQG.Release.Section35
