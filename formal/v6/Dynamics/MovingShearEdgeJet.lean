import Dynamics.MovingShearGapChart
import Mathlib.Analysis.Asymptotics.Defs

/-! §30.1 (pw:edge): actual curvature of the lowest eigenvalue and
a removable analytic first-window contact ratio with exact second-order
remainder (before integration). -/
namespace SAQG.Full.Dynamics.MovingShearEdgeJet
open SAQG.Quantum SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Full.Dynamics.MovingShearCentred SAQG.Full.Dynamics.MovingShearGapChart
open SAQG.Full.Dynamics.LowestLoadedChart SAQG.Release.MeasuredFirstBranch
open Filter Set
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def crossReturn (S : SpectralPort ι) (x : ℝ) (hx : 0≤x) (h : ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.erase (firstIndex S x hx), (loadedPort S x hx).p i /
    (((loadedPort S x hx).mass i-lowest S x-h)*((loadedPort S x hx).mass i-lowest S x))

def edgeError (S : SpectralPort ι) (B : BaseFirstTwo S) (x : ℝ) (hx : 0≤x) (h : ℝ) : ℝ :=
  (-crossReturn S x hx h-higherReturnSlope S x hx h+
      h*(higherReturn S x hx 0/chartWeight S B x)*higherReturnSlope S x hx h)/
    (chartWeight S B x+h^2*higherReturnSlope S x hx h)

private theorem cross_exact (S : SpectralPort ι) (B : BaseFirstTwo S) (x : ℝ) (hx : 0≤x)
    (h : ℝ) (hg : h < gapAt S B x hx) (h0 : 0 < gapAt S B x hx) :
    higherReturn S x hx h-higherReturn S x hx 0 = h*crossReturn S x hx h := by
  unfold higherReturn crossReturn
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h1 := (return_denom_pos S B x hx hg i (Finset.mem_erase.mp hi).1).ne'
  have h2 := (return_denom_pos S B x hx h0 i (Finset.mem_erase.mp hi).1).ne'
  rw [sub_zero] at h2 ⊢
  field_simp [h1,h2]
  ring

theorem actual_contact_ratio_exact_second_remainder (S : SpectralPort ι) (B : BaseFirstTwo S)
    (x : ℝ) (hx : 0≤x) (hw : ∀ i, 0<S.w i) (hd : Function.Injective (baseGap S)) {h : ℝ}
    (hg : h < gapAt S B x hx) :
    centredRatio S B x hx h =
      1-(higherReturn S x hx 0/chartWeight S B x)*h+h^2*edgeError S B x hx h := by
  let A := chartWeight S B x
  let U := higherReturn S x hx 0
  let V := higherReturn S x hx h
  let W := higherReturnSlope S x hx h
  let E := crossReturn S x hx h
  have hA : 0<A := actual_first_projector_pos S B x hx hw hd
  have hW : 0≤W := (original_return_positive S B x hx hw hd hg).2
  have hN : 0<A+h^2*W := add_pos_of_pos_of_nonneg hA (mul_nonneg (sq_nonneg _) hW)
  have he : V-U=h*E := cross_exact S B x hx h hg (actual_gapAt_pos S B x hx hw hd)
  unfold centredRatio edgeError
  change (A-h*V)/(A+h^2*W) = 1-(U/A)*h+h^2*((-E-W+h*(U/A)*W)/(A+h^2*W))
  field_simp [hA.ne',hN.ne']
  linear_combination -A*h*he

theorem actual_contact_error_continuous (S : SpectralPort ι) (B : BaseFirstTwo S)
    (x : ℝ) (hx : 0≤x) (hw : ∀ i, 0<S.w i) (hd : Function.Injective (baseGap S)) :
    ContinuousAt (edgeError S B x hx) 0 := by
  have hg := actual_gapAt_pos S B x hx hw hd
  have hY := (slope_cont_at S B x hx hg).continuousAt
  have hC : ContDiffAt ℝ 1 (crossReturn S x hx) 0 := by
    unfold crossReturn
    apply ContDiffAt.sum
    intro i hi
    have h0 := (return_denom_pos S B x hx hg i (Finset.mem_erase.mp hi).1).ne'
    rw [sub_zero] at h0
    exact contDiffAt_const.div ((contDiffAt_const.sub contDiffAt_id).mul contDiffAt_const)
      (by simp [h0])
  have hA := (actual_first_projector_pos S B x hx hw hd).ne'
  unfold edgeError
  have hId : ContinuousAt (fun h : ℝ => h) 0 := continuousAt_id
  exact ((hC.continuousAt.neg.sub hY).add ((hId.mul continuousAt_const).mul hY)).div
    (continuousAt_const.add ((hId.pow 2).mul hY)) (by simp [hA])

private theorem centred_weight_jet (S : SpectralPort ι) (B : BaseFirstTwo S)
    (x : ℝ) (hx : 0≤x) (hw : ∀ i, 0<S.w i) (hd : Function.Injective (baseGap S)) :
    HasDerivAt (centredWeight S B x hx) (-2*higherReturn S x hx 0) 0 ∧
    centredWeight S B x hx 0 = chartWeight S B x := by
  let A := chartWeight S B x
  have hA : 0 < A := actual_first_projector_pos S B x hx hw hd
  have hg := actual_gapAt_pos S B x hx hw hd
  have hNum : HasDerivAt (fun h : ℝ => A-h*higherReturn S x hx h)
      (-higherReturn S x hx 0) 0 := by
    have H := ((hasDerivAt_id (0:ℝ)).mul (actual_return_derivative S B x hx hg)).const_sub A
    convert H using 1 <;> simp [Pi.mul_apply]
  have hY := ((((slope_cont_at S B x hx hg).differentiableAt (by norm_num)).hasDerivAt))
  have hDen : HasDerivAt (fun h : ℝ => A+h^2*higherReturnSlope S x hx h) 0 0 := by
    have H := (((hasDerivAt_id (0:ℝ)).pow 2).mul hY).const_add A
    convert H using 1 <;> norm_num [Pi.mul_apply,Pi.pow_apply]
  have hDen₀ : A+(0:ℝ)^2*higherReturnSlope S x hx 0 ≠ 0 := by simpa using hA.ne'
  constructor
  · have h := (hNum.pow 2).div hDen hDen₀
    convert h using 1
    · rfl
    · norm_num [Pi.pow_apply]
      field_simp [hA.ne']
  · unfold centredWeight
    change (A-(0:ℝ)*_)^2/(A+(0:ℝ)^2*_) = A
    simp [pow_two,hA.ne']

/-- Literal derivative of the measured projector as the intercept moves.
The strictly negative sum is exactly the usual second-eigenvalue
variation with denominators λ₁−λⱼ. At the physical end x=0 the
derivative is taken from the right. -/
theorem original_lowest_projector_curvature (S : SpectralPort ι) (B : BaseFirstTwo S)
    (x : ℝ) (hx : 0≤x) (hw : ∀ i, 0<S.w i) (hd : Function.Injective (baseGap S)) :
    HasDerivWithinAt (chartWeight S B)
      (-2*chartWeight S B x*higherReturn S x hx 0) (Ici x) x ∧
      -2*chartWeight S B x*higherReturn S x hx 0 < 0 := by
  obtain ⟨f,_,hf,hfD⟩ := actual_lowest_local_chart S B x hx hw hd
  have hfx : f x=lowest S x := hf.eq_of_nhdsWithin hx
  have hfL : f =ᶠ[𝓝[Ici x] x] lowest S :=
    hf.filter_mono (nhdsWithin_mono x fun y (hy : x≤y) => hx.trans hy)
  let g := fun c => f c-lowest S x
  have hg0 : g x=0 := by unfold g; rw [hfx,sub_self]
  have hgD : HasDerivAt g (chartWeight S B x) x := by
    rw [chartWeight_eq S B x hx hw hd]
    exact hfD.sub_const _
  have hgap := actual_gapAt_pos S B x hx hw hd
  have hgB : ∀ᶠ c in 𝓝[Ici x] x, g c < gapAt S B x hx :=
    nhdsWithin_le_nhds (hgD.continuousAt.eventually_lt continuousAt_const (hg0 ▸ hgap))
  obtain ⟨hQ,hQ₀⟩ := centred_weight_jet S B x hx hw hd
  have hAt : HasDerivAt (fun c => centredWeight S B x hx (g c))
      (-2*higherReturn S x hx 0*chartWeight S B x) x := by
    have h' : HasDerivAt (centredWeight S B x hx) (-2*higherReturn S x hx 0) (g x) := by
      rwa [hg0]
    exact h'.comp x hgD
  have hEq : chartWeight S B =ᶠ[𝓝[Ici x] x] fun c => centredWeight S B x hx (g c) := by
    filter_upwards [hfL,hgB,self_mem_nhdsWithin] with c hfc hb hc
    change x≤c at hc
    by_cases he : c=x
    · subst c; rw [hg0,hQ₀]
    have hτ : 0<c-x := sub_pos.mpr (hc.lt_of_ne (Ne.symm he))
    have he' : x+(c-x)=c := by ring
    have hb' : lowest S (x+(c-x))-lowest S x<gapAt S B x hx := by
      rw [he']
      simpa only [g,hfc] using hb
    have H := (original_rank_one_opening_data S B x (c-x) hx hτ hw hd hb').2.1
    simpa only [he',g,hfc] using H
  refine ⟨?_,?_⟩
  · convert hAt.hasDerivWithinAt.congr_of_eventuallyEq_of_mem hEq (by simp : x ∈ Ici x) using 1 <;> ring
  · exact mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (by norm_num) (actual_first_projector_pos S B x hx hw hd))
      (original_return_positive S B x hx hw hd hgap).1

#print axioms actual_contact_ratio_exact_second_remainder
#print axioms actual_contact_error_continuous
#print axioms original_lowest_projector_curvature
end
end SAQG.Full.Dynamics.MovingShearEdgeJet
