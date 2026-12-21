import Release.CentreCfcCutoff
import Release.CentreStrongGroupLimit

/-! The regularized fixed-centre oscillators converge strongly as
the resolvent cutoff is removed. The limit is a norm-preserving group
in Hilbert space. No retarded spacetime conclusion follows from this. -/
namespace SAQG.Release.CentreUnitaryCutoff
open Filter Set
open scoped InnerProductSpace Topology
open SAQG.Release.L2StrongCutoffLimit SAQG.Release.CentreStrongGroupLimit
noncomputable section
set_option maxHeartbeats 950000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def cutoffMesh (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem cutoffMesh_pos (n : ℕ) : 0<cutoffMesh n := by unfold cutoffMesh; positivity

theorem cutoffMesh_tendsto : Tendsto cutoffMesh atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem cutoffEvolution_isometric (R : H→L[ℂ]H) (hR : IsSelfAdjoint R)
    (p ε t : ℝ) (hε : 0<ε) (x : H) : ‖cutoffEvolution R p ε t x‖=‖x‖ := by
  have hg := cutoffEvolution_group R p ε (-t) t hε
  rw [neg_add_cancel,cutoffEvolution_zero R hR] at hg
  have he : cutoffEvolution R p ε (-t) (cutoffEvolution R p ε t x)=x := by
    exact (congrArg (fun A : H→L[ℂ]H => A x) hg).symm
  have hc (s : ℝ) (y : H) : ‖cutoffEvolution R p ε s y‖≤‖y‖ :=
    ((cutoffEvolution R p ε s).le_opNorm _).trans
      (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (cutoffEvolution_norm_le R p ε s) (norm_nonneg y))
  exact le_antisymm (hc t x) (by simpa only [he] using hc (-t) (cutoffEvolution R p ε t x))

theorem cutoffEvolution_cauchy_on_range (R : H→L[ℂ]H) (hR : IsSelfAdjoint R)
    (hs : spectrum ℝ R ⊆ Icc 0 1) (p t : ℝ) (x : H) :
    CauchySeq (fun n => cutoffEvolution R p (cutoffMesh n) t (R x)) := by
  apply Metric.cauchySeq_iff.2
  intro ε hε
  let δ : ℝ := ε/(4*(‖x‖+1))
  have hδ : 0<δ := by dsimp [δ]; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.1 (cutoffMesh_tendsto.eventually (Iio_mem_nhds hδ))
  refine ⟨N,fun m hm n hn=>?_⟩
  have hbound := cutoffEvolution_weighted R hR hs p (cutoffMesh m) (cutoffMesh n)
    t (cutoffMesh_pos m) (cutoffMesh_pos n)
  let A := (cutoffEvolution R p (cutoffMesh m) t-cutoffEvolution R p (cutoffMesh n) t)*R
  have hA : ‖A‖≤2*max (cutoffMesh m) (cutoffMesh n) := hbound
  have hm' : cutoffMesh m < δ := hN m hm
  have hn' : cutoffMesh n < δ := hN n hn
  have hD : max (cutoffMesh m) (cutoffMesh n) ≤ δ := max_le hm'.le hn'.le
  have hEstimate := (A.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (hA.trans (mul_le_mul_of_nonneg_left hD (by norm_num)))
      (norm_nonneg _))
  rw [dist_eq_norm]
  change ‖A x‖<ε
  refine hEstimate.trans_lt ?_
  dsimp [δ]
  have hx : 0<4*(‖x‖+1) := by positivity
  rw [mul_comm 2,div_mul_eq_mul_div,div_mul_eq_mul_div,div_lt_iff₀ hx]
  nlinarith [norm_nonneg x, mul_pos hε (show (0:ℝ)<1 by norm_num)]

theorem cutoffEvolution_strong_group_exists (R : H→L[ℂ]H) (hR : IsSelfAdjoint R)
    (hs : spectrum ℝ R ⊆ Icc 0 1) (hD : DenseRange R) (p : ℝ) :
    ∃ V : ℝ→H→H,
      (∀ t x, Tendsto (fun n => cutoffEvolution R p (cutoffMesh n) t x) atTop (𝓝 (V t x))) ∧
      (∀ x, V 0 x=x) ∧ (∀ t s x, V (t+s) x=V t (V s x)) ∧
      (∀ t x, ‖V t x‖=‖x‖) ∧ (∀ t, Function.Bijective (V t)) := by
  let U (n : ℕ) (t : ℝ) := cutoffEvolution R p (cutoffMesh n) t
  have hC (t : ℝ) : ∀ x∈range R, CauchySeq (fun n => U n t x) := by
    rintro x ⟨y,rfl⟩
    exact cutoffEvolution_cauchy_on_range R hR hs p t y
  have hlim (t : ℝ) : ∀ x, ∃ y, Tendsto (fun n => U n t x) atTop (𝓝 y) :=
    strong_limit_of_dense_contractions _ (fun n => cutoffEvolution_norm_le R p _ _) hD (hC t)
  choose V hV using hlim
  refine ⟨V,hV,norm_preserving_group_limit U V
    (fun n t x => cutoffEvolution_isometric R hR p _ t (cutoffMesh_pos n) x) ?_ ?_ hV⟩
  · intro n x
    change cutoffEvolution R p (cutoffMesh n) 0 x=x
    rw [cutoffEvolution_zero R hR]
    rfl
  · intro n t s x
    change cutoffEvolution R p (cutoffMesh n) (t+s) x =
      cutoffEvolution R p (cutoffMesh n) t (cutoffEvolution R p (cutoffMesh n) s x)
    rw [cutoffEvolution_group R p _ t s (cutoffMesh_pos n)]
    rfl

#print axioms cutoffEvolution_strong_group_exists
end
end SAQG.Release.CentreUnitaryCutoff
