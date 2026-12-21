import Causal.Section12Readout
import Mathlib.Topology.Order.IntermediateValue
/-! Existence and uniqueness of middle cut with equal measured times. One
middle height works before specifying any positive inverse charge prefactor. -/
namespace SAQG.Causal.Section12
open MeasureTheory Set
open scoped Interval
noncomputable section
private theorem factor_clock (C a E Z x y : ℝ) :
    refinedInterval C a E Z x y=C*refinedInterval 1 a E Z x y := by
  unfold refinedInterval;rw [←intervalIntegral.integral_const_mul];apply intervalIntegral.integral_congr;intro p _
  unfold heightRate;ring

theorem unique_equal_time_cut {a E Z x y : ℝ} (A : 0<a) (N : 0<E) (NZ : 0<2*E+Z) (X : 0<x) (Y : x<y) :
    ∃! m : ℝ,m∈Ioo x y ∧ ∀ C : ℝ,0<C→ refinedInterval C a E Z x m=refinedInterval C a E Z m y := by
  let T:=refinedInterval 1 a E Z x
  have T₀ : T x=0:=by simp [T,refinedInterval]
  have D (p : ℝ) (P : 0<p) : HasDerivAt T (heightRate 1 a E Z p) p:=refined_tangent A N X P
  have V : ContinuousOn T (Ioi 0):=fun p P=>(D p P).continuousAt.continuousWithinAt
  have M : StrictMonoOn T (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi _) V;intro p h
    have P : 0<p:=interior_subset h
    rw [(D p P).deriv];unfold heightRate;positivity
  have XY : 0<y:=X.trans Y
  have P : 0<T y:=T₀ ▸ M X XY Y
  have Q : T y/2∈Icc (T x) (T y):=by rw [T₀];constructor <;> linarith
  obtain ⟨m,B,H⟩:=intermediate_value_Icc Y.le (V.mono (fun z Z=>X.trans_le Z.1)) Q
  have Qx : x<m:=lt_of_le_of_ne B.1 (by intro e;rw [←e,T₀] at H;linarith)
  have Qy : m<y:=lt_of_le_of_ne B.2 (by intro e;rw [e] at H;linarith)
  have J (n : ℝ) (U : 0<n) : T n+refinedInterval 1 a E Z n y=T y:=refined_adds A N X U XY
  refine ⟨m,⟨⟨Qx,Qy⟩,?_⟩,?_⟩
  · intro C _;rw [factor_clock C a E Z x m,factor_clock C a E Z m y]
    congr 1;change T m=_;linarith [J m (X.trans Qx)]
  · rintro k ⟨F,L⟩;have h:=L 1 zero_lt_one;change T k=_ at h
    exact M.injOn (X.trans F.1) (X.trans Qx) (by linarith [J k (X.trans F.1)])
#print axioms unique_equal_time_cut
end
end SAQG.Causal.Section12
