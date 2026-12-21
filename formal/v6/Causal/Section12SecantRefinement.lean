import Causal.Refinement
import Causal.Section12UniformMeasuredHessian
/-! Mesh → zero, with an arbitrary partition and the two native endpoint
coordinates of each secant (no geometrical-mean tag assumption). -/
namespace SAQG.Causal.Section12
open Set MeasureTheory Filter
open scoped Topology Interval
noncomputable section
set_option maxHeartbeats 580000

def finiteSum (raw : ℝ→ℝ→ℝ) : {x y : ℝ}→TimePartition x y→ℝ
  | _,_,.same _ => 0
  | x,_,@TimePartition.step _ q _ _ tail => raw x q+finiteSum raw tail

private theorem secant_bound {a b ε δ : ℝ} (G : ℝ×ℝ→ℝ)
    (raw : ℝ→ℝ→ℝ) (C : ContinuousOn G (Icc a b ×ˢ Icc a b))
    (F : ∀ x∈Icc a b,∀ y∈Icc a b,x≤y→ raw x y=(y-x)*G (x,y))
    (U : ∀ u∈Icc a b ×ˢ Icc a b,∀ v∈Icc a b ×ˢ Icc a b, dist u v<δ→ dist (G u) (G v)<ε)
    {x y : ℝ} (p : TimePartition x y) (A : a≤x) (B : y≤b) (N : p.fine δ) :
    |finiteSum raw p-(∫ t in x..y,G (t,t))|≤ε*(y-x) := by
  have I {r s : ℝ} (u : a≤r) (v : r≤s) (w : s≤b) : IntervalIntegrable (fun t=>G (t,t)) volume r s :=
    (C.comp ((continuous_id.prodMk continuous_id).continuousOn) (fun t (ht : t∈Icc r s)=>
      ⟨⟨u.trans ht.1,ht.2.trans w⟩,⟨u.trans ht.1,ht.2.trans w⟩⟩)).intervalIntegrable_of_Icc v
  induction p with
  | same => simp [finiteSum]
  | @step x q y w tail ih =>
    have δ' := N.1;have qy := tail.increases
    have qb := qy.trans B;have aq := A.trans w
    have first : |raw x q-(∫ t in x..q,G (t,t))|≤ε*(q-x) := by
      rw [F x ⟨A,w.trans qb⟩ q ⟨aq,qb⟩ w]
      have X : (q-x)*G (x,q)-(∫ t in x..q,G (t,t))=(∫ t in x..q,G (x,q)-G (t,t)) := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const (I A w qb),intervalIntegral.integral_const];rfl
      rw [X,←Real.norm_eq_abs]
      have E := intervalIntegral.norm_integral_le_of_norm_le_const (a:=x) (b:=q) (C:=ε) (f:=fun t=>G (x,q)-G (t,t)) (by
        intro t e
        rw [uIoc_of_le w] at e
        have D : dist ((x,q):ℝ×ℝ) (t,t)<δ := by
          rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff]
          constructor <;> rw [abs_lt] <;> constructor <;> linarith only [δ',e.1,e.2,w]
        have I : t∈Icc a b := ⟨A.trans e.1.le,e.2.trans qb⟩
        exact (U (x,q) ⟨⟨A,w.trans qb⟩,⟨aq,qb⟩⟩ (t,t) ⟨I,I⟩ D).le)
      simpa only [abs_of_nonneg (sub_nonneg.mpr w)] using E
    have next:=ih aq B N.2
    unfold finiteSum
    rw [←intervalIntegral.integral_add_adjacent_intervals (I A w qb) (I aq qy B)]
    rw [show raw x q+finiteSum raw tail-((∫ t in x..q,G (t,t))+(∫ t in q..y,G (t,t)))=
      (raw x q-(∫ t in x..q,G (t,t)))+(finiteSum raw tail-(∫ t in q..y,G (t,t))) by ring]
    exact (abs_add_le _ _).trans (by linarith only [first,next])

theorem arbitrary_mesh_secant_integral {x y : ℝ} (xy : x≤y) (G : ℝ×ℝ→ℝ)
    (raw : ℝ→ℝ→ℝ) (C : ContinuousOn G (Icc x y ×ˢ Icc x y))
    (F : ∀ u∈Icc x y,∀ v∈Icc x y,u≤v→ raw u v=(v-u)*G (u,v))
    (ε : ℝ) (positive : 0<ε) :
    ∃ δ : ℝ, 0<δ ∧ ∀ p : TimePartition x y,p.fine δ →
      |finiteSum raw p-(∫ t in x..y,G (t,t))|<ε := by
  let η:=ε/(y-x+1)
  have k : 0<y-x+1 := by linarith
  have k' : 0<η := div_pos positive k
  obtain ⟨δ,d,u⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous C) η k'
  refine ⟨δ,d,fun p n=>(secant_bound G raw C F u p le_rfl le_rfl n).trans_lt ?_⟩
  dsimp [η];rw [div_mul_eq_mul_div];apply (div_lt_iff₀ k).mpr; nlinarith only [positive]

#print axioms arbitrary_mesh_secant_integral
end
end SAQG.Causal.Section12
