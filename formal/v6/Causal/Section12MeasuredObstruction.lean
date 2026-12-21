import Causal.Section12NativeSummedAction
import Causal.Section12ShortIntegral
/-! Two-leg experiment: actual instantaneous metric length readout varies
along both moving legs, with fixed ordered endpoints; sign and quadratic
remainder come from the integral, not freezing all four rates throughout. -/
namespace SAQG.Causal.FacetTransport
open SAQG.Causal.Section12 Set
open scoped Topology Interval
noncomputable section
set_option maxHeartbeats 650000
def measuredRate (p z b : ℝ) :=
  let L := measuredStarL p p z 0
  wedgeRate L.E L.U L.V (z-b*p)/p^2

def legDensity (p b : ℝ) (q : ℝ×ℝ) :=
  let δ := q.1; let s := q.2
  (measuredRate (p+s) (b*s) b+measuredRate (p+δ+s) (b*(δ-s)) (-b))-
  (measuredRate (p+s) 0 0+measuredRate (p+δ+s) 0 0)

def rateOK (p z b : ℝ) : Prop :=
  let L := measuredStarL p p z 0; let h := z-b*p
  p≠0 ∧ 1-h≠0 ∧ 1+h≠0 ∧ L.E+h*L.U/(1-h)≠0 ∧ L.E-h*L.V/(1+h)≠0

theorem actual_zero_width_lengths (p z b : ℝ) :
    measuredStarL p p (z-b*p) b=measuredStarL p p z 0 := by
  simp [measuredStarL,equatorSum,lineLength,lateralPoint]

theorem actual_density_at_origin (p b : ℝ) :
    let L := measuredStarL p p 0 0
    legDensity p b (0,0)=
      (wedgeRate L.E L.U L.V (-(p*b))+wedgeRate L.E L.U L.V (p*b)-2*wedgeRate L.E L.U L.V 0)/p^2 := by
  simp only [legDensity,measuredRate,add_zero,zero_sub,sub_zero,zero_mul,mul_zero,neg_mul,neg_neg]
  rw [mul_comm b p];ring

private theorem squareSmooth {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    (P Z : α→ℝ) (x : α) (p : ContDiffAt ℝ 1 P x) (z : ContDiffAt ℝ 1 Z x) (i : Link) :
    ContDiffAt ℝ 1 (fun t=>lineLength (P t) (P t) (Z t) 0 i) x := by
  unfold lineLength lateralPoint middleMetricLinear
  dsimp only [LinearMap.coe_mk,AddHom.coe_mk,referenceMetric,referenceTiltForm,obliqueEuclidean]
  fun_prop

private theorem rateSmooth {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    (P Z : α→ℝ) (b : ℝ) (x : α) (p : ContDiffAt ℝ 1 P x) (z : ContDiffAt ℝ 1 Z x)
    (o : rateOK (P x) (Z x) b) : ContDiffAt ℝ 1 (fun t=>measuredRate (P t) (Z t) b) x := by
  let L := fun t=>measuredStarL (P t) (P t) (Z t) 0
  let h := fun t=>Z t-b*P t
  have e : ContDiffAt ℝ 1 (fun t=>(L t).E) x := by
    change ContDiffAt ℝ 1 (fun t=>(lineLength (P t) (P t) (Z t) 0 .E₁+
      lineLength (P t) (P t) (Z t) 0 .E₂+lineLength (P t) (P t) (Z t) 0 .E₃)/3) x
    exact (((squareSmooth P Z x p z .E₁).add (squareSmooth P Z x p z .E₂)).add (squareSmooth P Z x p z .E₃)).div_const 3
  have u : ContDiffAt ℝ 1 (fun t=>(L t).U) x := squareSmooth P Z x p z .U
  have v : ContDiffAt ℝ 1 (fun t=>(L t).V) x := squareSmooth P Z x p z .V
  have g : ContDiffAt ℝ 1 h x := z.sub ((contDiffAt_const (c:=b)).mul p)
  have dm : ContDiffAt ℝ 1 (fun t=>1-h t) x := contDiffAt_const.sub g
  have dp : ContDiffAt ℝ 1 (fun t=>1+h t) x := contDiffAt_const.add g
  have ⟨n₀,n₁,n₂,n₃,n₄⟩ := o
  have C := ((((dp.pow 2).mul u).div dm n₁).add (((dm.pow 2).mul v).div dp n₂)).div_const 2
  have N := ((contDiffAt_const (c:=(2:ℝ))).mul e).add C
  have U := e.add ((g.mul u).div dm n₁)
  have V := e.sub ((g.mul v).div dp n₂)
  exact (N.div (U.mul V) (mul_ne_zero n₃ n₄)).div (p.pow 2) (pow_ne_zero _ n₀)

theorem four_actual_leg_density_smooth (p b : ℝ) (a : rateOK p 0 b)
    (c : rateOK p 0 (-b)) (d : rateOK p 0 0) : ContDiffAt ℝ 1 (legDensity p b) (0,0) := by
  let u := fun q : ℝ×ℝ => p+q.2
  let v := fun q : ℝ×ℝ => p+q.1+q.2
  let j := fun q : ℝ×ℝ => b*q.2
  let k := fun q : ℝ×ℝ => b*(q.1-q.2)
  have S := rateSmooth u j b (0,0) (by dsimp [u];fun_prop) (by dsimp [j];fun_prop) (by simpa [u,j] using a)
  have T := rateSmooth v k (-b) (0,0) (by dsimp [v];fun_prop) (by dsimp [k];fun_prop) (by simpa [v,k] using c)
  have U := rateSmooth u (fun _=>0) 0 (0,0) (by dsimp [u];fun_prop) contDiffAt_const (by simpa [u] using d)
  have V := rateSmooth v (fun _=>0) 0 (0,0) (by dsimp [v];fun_prop) contDiffAt_const (by simpa [v] using d)
  exact (S.add T).sub (U.add V)

theorem measured_integrated_path_obstruction (p b : ℝ) (p₀ : 0<p) (b₀ : b≠0)
    (a : rateOK p 0 b) (c : rateOK p 0 (-b)) (d : rateOK p 0 0)
    (N : let L:=measuredStarL p p 0 0; 0<L.E ∧ 0<L.U ∧ 0<L.V ∧ |p*b|<1 ∧
       |(p*b)*(L.U-L.E)|<L.E ∧ |(p*b)*(L.V-L.E)|<L.E) :
    (∃ K : ℝ, 0≤K ∧ ∃ ε : ℝ, 0<ε ∧ ∀ δ : ℝ, 0≤δ→δ<ε→
      |(∫ s in (0:ℝ)..δ, legDensity p b (δ,s))-δ*legDensity p b (0,0)|≤K*δ^2) ∧
    (∃ ε : ℝ, 0<ε ∧ ∀ δ : ℝ, 0<δ→δ<ε→0<(∫ s in (0:ℝ)..δ, legDensity p b (δ,s))) := by
  obtain ⟨e,u,v,j,k,l⟩ := N
  have R := wedge_rate_strict _ _ _ (p*b) e u v (mul_ne_zero p₀.ne' b₀) j k l
  have S := four_actual_leg_density_smooth p b a c d
  refine ⟨short_integral_quadratic _ S,short_integral_positive _ S ?_⟩
  rw [actual_density_at_origin,add_comm]
  exact div_pos R (sq_pos_of_pos p₀)

/-- Smoothness of all four individual measured rates, for splitting the
actual path integral and translating the integration endpoints. -/
theorem actual_leg_components (p b : ℝ) (a : rateOK p 0 b) (c : rateOK p 0 (-b)) (d : rateOK p 0 0) :
    ContDiffAt ℝ 1 (fun q : ℝ×ℝ=>measuredRate (p+q.2) (b*q.2) b) (0,0) ∧
    ContDiffAt ℝ 1 (fun q : ℝ×ℝ=>measuredRate (p+q.1+q.2) (b*(q.1-q.2)) (-b)) (0,0) ∧
    ContDiffAt ℝ 1 (fun q : ℝ×ℝ=>measuredRate (p+q.2) 0 0) (0,0) ∧
    ContDiffAt ℝ 1 (fun q : ℝ×ℝ=>measuredRate (p+q.1+q.2) 0 0) (0,0) := by
  refine ⟨rateSmooth _ _ _ _ (by fun_prop) (by fun_prop) (by simpa using a),
    rateSmooth _ _ _ _ (by fun_prop) (by fun_prop) (by simpa using c),
    rateSmooth _ _ _ _ (by fun_prop) contDiffAt_const (by simpa using d),
    rateSmooth _ _ _ _ (by fun_prop) contDiffAt_const (by simpa using d)⟩

#print axioms actual_leg_components
#print axioms actual_zero_width_lengths
#print axioms actual_density_at_origin
#print axioms four_actual_leg_density_smooth
#print axioms measured_integrated_path_obstruction
end
end SAQG.Causal.FacetTransport
