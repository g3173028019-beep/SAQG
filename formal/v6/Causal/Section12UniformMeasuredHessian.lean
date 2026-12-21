import Causal.Section12ExteriorOpen
import Causal.Section12UniformFlat
import Causal.Section12MeasuredObstruction
/-! Simultaneous thin-width / two-tilt theorem: all the weights, flatness,
branch and positivity assumptions of the measured Schur theorem are proved
in a common open neighborhood of the collapsed cut (2,2,0,0). -/
namespace SAQG.Causal.FacetTransport
open SAQG.Causal.Section12 Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 550000
def tiltNormalizedSecant (q : TiltArgs) :=
  let L := measuredStarL q.1.1 q.1.2 q.2.1 q.2.2
  wedgeRate L.E L.U L.V q.2.1 / (q.1.1*q.1.2)

theorem tOrigin_measurements :
    0<(measuredStarL 2 2 0 0).E ∧ 0<(measuredStarL 2 2 0 0).U ∧ 0<(measuredStarL 2 2 0 0).V := by
  have H (i) := lineLength_axis_positive (by norm_num :(1:ℝ)≤2) (le_refl _) (by norm_num) i
  exact ⟨div_pos (add_pos (add_pos (H .E₁) (H .E₂)) (H .E₃)) (by norm_num),H .U,H .V⟩

theorem tOrigin_uniform_positivity : ∀ᶠ q : TiltArgs in 𝓝 tOrigin, tiltPos q.1.1 q.1.2 q.2.1 q.2.2 := by
  let L := fun q : TiltArgs=>measuredStarL q.1.1 q.1.2 q.2.1 q.2.2
  let H := fun q : TiltArgs=>q.2.1
  have ce : Continuous (fun q=>(L q).E) := (((lineLength_continuous .E₁).add (lineLength_continuous .E₂)).add (lineLength_continuous .E₃)).div_const 3
  have cu : Continuous (fun q=>(L q).U) := lineLength_continuous .U
  have cv : Continuous (fun q=>(L q).V) := lineLength_continuous .V
  have ch : Continuous H := continuous_fst.comp continuous_snd
  have D₁ : (1:ℝ)-H tOrigin≠0 := by norm_num [H,tOrigin]
  have D₂ : (1:ℝ)+H tOrigin≠0 := by norm_num [H,tOrigin]
  have g := tOrigin_measurements
  have e : 0<(L tOrigin).E := g.1
  have u : 0<(L tOrigin).U := g.2.1
  have v : 0<(L tOrigin).V := g.2.2
  have p : ContinuousAt (fun q=>(L q).E+H q*(L q).U/(1-H q)) tOrigin :=
    ce.continuousAt.add ((ch.continuousAt.mul cu.continuousAt).div (continuousAt_const.sub ch.continuousAt) D₁)
  have n : ContinuousAt (fun q=>(L q).E-H q*(L q).V/(1+H q)) tOrigin :=
    ce.continuousAt.sub ((ch.continuousAt.mul cv.continuousAt).div (continuousAt_const.add ch.continuousAt) D₂)
  have H₀ : H tOrigin=0 := rfl
  have P := p.eventually_ne (y:=0) (by simpa only [H₀,zero_mul,zero_div,add_zero] using e.ne')
  have N := n.eventually_ne (y:=0) (by simpa only [H₀,zero_mul,zero_div,sub_zero] using e.ne')
  filter_upwards [P,N,ce.continuousAt.eventually (eventually_gt_nhds e),cu.continuousAt.eventually
    (eventually_gt_nhds u),cv.continuousAt.eventually (eventually_gt_nhds v)] with q a b c d e
  exact ⟨c,d,e,a,b⟩

theorem native_schur_uniform_thin (c : ℝ) (hc : 0<c) (a : RegisteredOpenHinge→ℝ) :
    ∀ᶠ q : TiltArgs in 𝓝 tOrigin, q.1.1<q.1.2 →
      -1/(q.1.1*q.1.2*srcTiltedMixed (tReg q) c a)=
        (16*√referenceCellVolumeSquare/(9*c))*(q.1.2-q.1.1)*tiltNormalizedSecant q := by
  have T : Tendsto Prod.snd (𝓝 tOrigin) (𝓝 ((0,0):ℝ×ℝ)) := continuous_snd.continuousAt
  have X : ∀ᶠ q : TiltArgs in 𝓝 tOrigin, 0<q.1.1 := (continuous_fst.comp continuous_fst).continuousAt.eventually
    (eventually_gt_nhds (show (0:ℝ)<tOrigin.1.1 by norm_num [tOrigin]))
  have H : ∀ᶠ q : TiltArgs in 𝓝 tOrigin, |q.2.1|<1 :=
    (show Continuous (fun q : TiltArgs=>|q.2.1|) by fun_prop).continuousAt.eventually
      (eventually_lt_nhds (show |tOrigin.2.1|<(1:ℝ) by norm_num [tOrigin]))
  filter_upwards [X,H,T.eventually native_closed_branch_uniform_width,T.eventually native_flat_uniform_width,
    T.eventually lineA_near_origin_pos,native_exterior_uniform_near_collapse,tOrigin_uniform_positivity]
    with q x h C F p B z w
  rw [show tReg q=lateralLineRegistration q.1.1 q.1.2 q.2.1 q.2.2 from rfl,
    native_tilted_schur x w p h (C _ _ w) (B w) (F _ _ w) c a hc z]
  unfold tiltNormalizedSecant;ring

#print axioms tOrigin_measurements
#print axioms tOrigin_uniform_positivity
#print axioms native_schur_uniform_thin
end
end SAQG.Causal.FacetTransport
