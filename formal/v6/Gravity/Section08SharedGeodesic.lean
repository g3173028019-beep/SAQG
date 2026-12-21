import Gravity.ReggeChartGeodesicCovariance
import Gravity.ReggeAdaptiveVariation

/-! §8.3/5: the same physical edge is not independently chosen by its
two cells. Rescale each actual normalized BVP ball into physical
coordinates, use the larger speed radius for uniqueness, and then
identify the actual length functions of the shared endpoints. -/
namespace SAQG.Sections.Gravity.GeodesicRescaled
open Filter Set ReggeInterpolation GeodesicBVP GeodesicEdge
open scoped Interval Topology
noncomputable section
set_option maxHeartbeats 1300000

variable {P P' E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem scale_radius_factor (α A R : ℝ) :
    α*A+α*R=α*(A+R) := by ring

/-- A valid physical-coordinate contraction, not inferred by dividing
the edge parameter by its scale. The construction also covers scale 0. -/
def UniformChart.physicalTube (U : UniformChart P E) (p : P) : EdgeTube E where
  start := U.origin p
  e := U.scale p • U.direction p
  Γ := fun x=>U.Γ (p,x)
  cΓ := U.Γ_cont p
  a := |U.scale p| *U.A
  r := |U.scale p| *U.R
  K := U.K
  L := U.L
  a_nonneg := mul_nonneg (abs_nonneg _) U.A_nonneg
  r_nonneg := mul_nonneg (abs_nonneg _) U.R_nonneg
  K_nonneg := U.K_nonneg
  L_nonneg := U.L_nonneg
  edge_bound := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (U.direction_bound p) (abs_nonneg _)
  gamma_bound := by
    intro x hx
    apply U.coefficient_bound p x
    rwa [scale_radius_factor] at hx
  gamma_lipschitz := by
    intro x y hx hy
    exact U.coefficient_lip p x y
      (by simpa only [scale_radius_factor] using hx) (by simpa only [scale_radius_factor] using hy)
  maps_ball := by
    let a := |U.scale p|
    let B := U.A+U.R
    have hB : 0≤B := add_nonneg U.A_nonneg U.R_nonneg
    have hA : 0≤a := abs_nonneg _
    have hb : a≤U.b := U.scale_bound p
    have hA' : 2*(a*U.K)*B^2≤U.R :=
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb U.K_nonneg) (by norm_num))
        (sq_nonneg B)).trans U.strictly_into_ball.le
    change 2*U.K*(a*U.A+a*U.R)^2≤a*U.R
    rw [scale_radius_factor]
    calc
      _ = a*(2*(a*U.K)*B^2) := by unfold B; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hA' hA
  contraction := by
    let a := |U.scale p|
    let B := U.A+U.R
    have hB : 0≤B := add_nonneg U.A_nonneg U.R_nonneg
    have hA : 0≤a := abs_nonneg _
    have hb : a≤U.b := U.scale_bound p
    have E : a^2≤U.b^2 := pow_le_pow_left₀ hA hb _
    have K₁ : (a^2*U.L)*B^2≤(U.b^2*U.L)*B^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right E U.L_nonneg) (sq_nonneg B)
    have K₂ : 2*(a*U.K)*B≤2*(U.b*U.K)*B :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb U.K_nonneg) (by norm_num)) hB
    change 2*(U.L*(a*U.A+a*U.R)^2+2*U.K*(a*U.A+a*U.R))<1
    rw [scale_radius_factor]
    calc
      _ = 2*((a^2*U.L)*B^2+2*(a*U.K)*B) := by unfold B; ring
      _ ≤ 2*((U.b^2*U.L)*B^2+2*(U.b*U.K)*B) :=
        mul_le_mul_of_nonneg_left (add_le_add K₁ K₂) (by norm_num)
      _ < 1 := U.contract

private theorem physicalCurve_cont (U : UniformChart P E) (p : P) :
    Continuous (U.physicalCurve p) :=
  continuous_const.add (((continuous_const.add (continuous_id.smul continuous_const)).add
    (U.tube p).solves.cont_pos).const_smul (U.scale p))

private theorem physicalVelocity_cont (U : UniformChart P E) (p : P) :
    Continuous (U.physicalVelocity p) :=
  (continuous_const.add (U.tube p).solves.cont_vel).const_smul (U.scale p)

theorem UniformChart.actual_physical_chord_speed (U : UniformChart P E) (p : P) (t : UnitParam) :
    ‖U.physicalVelocity p t-(U.physicalTube p).e‖≤(U.physicalTube p).r := by
  change ‖U.scale p • (U.direction p+(U.tube p).deviationVel t)-U.scale p • U.direction p‖≤_
  rw [← smul_sub,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
  change |U.scale p| * ‖(U.tube p).deviationVel t‖≤|U.scale p| * (U.tube p).r
  exact mul_le_mul_of_nonneg_left ((U.tube p).solves.speed t) (abs_nonneg _)

/-- Both normalized physical paths solve the same original boundary
problem whenever their measured endpoints and Christoffel fields agree.
The ordering of the speed radii can always be chosen afterwards. -/
theorem UniformChart.same_edge_physical_curve_velocity_big_radius
    (U : UniformChart P E) (V : UniformChart P' E) (p : P) (q : P')
    (h₀ : U.origin p=V.origin q)
    (h₁ : U.origin p+U.scale p • U.direction p=V.origin q+V.scale q • V.direction q)
    (hΓ : ∀ x,U.Γ (p,x)=V.Γ (q,x))
    (hr : (U.physicalTube p).r≤(V.physicalTube q).r)
    (t : UnitParam) :
    U.physicalCurve p t=V.physicalCurve q t ∧ U.physicalVelocity p t=V.physicalVelocity q t := by
  let D := V.physicalTube q
  let A : ℝ→E := straight D.start D.e
  have startU : U.physicalCurve p 0=D.start := (U.physicalCurve_ends p).1.trans h₀
  have endU : U.physicalCurve p 1=D.start+D.e := (U.physicalCurve_ends p).2.trans h₁
  have edge : (U.physicalTube p).e=D.e := by
    have E : U.origin p+(U.physicalTube p).e=V.origin q+D.e := h₁
    rw [h₀] at E
    exact add_left_cancel E
  have HA : Continuous A := continuous_const.add (continuous_id.smul continuous_const)
  have dA (s : ℝ) : HasDerivAt A D.e s := straight_deriv _ _ _
  have RA (s : ℝ) : A s+(U.physicalCurve p s-A s)=U.physicalCurve p s := by abel
  have RB (s : ℝ) : D.e+(U.physicalVelocity p s-D.e)=U.physicalVelocity p s := by abel
  have H1 : D.Solves (fun s=>U.physicalCurve p s-A s) (fun s=>U.physicalVelocity p s-D.e) := by
    refine ⟨(physicalCurve_cont U p).sub HA,(physicalVelocity_cont U p).sub continuous_const,
      ?_,fun s=>(U.physicalCurve_deriv p s).sub (dA s),?_,?_⟩
    · simp [A,straight,startU,endU]
    · intro s
      change HasDerivAt (fun z : ℝ=>U.physicalVelocity p z-D.e) (-(D.Γ (A s+(U.physicalCurve p s-A s)))
        (D.e+(U.physicalVelocity p s-D.e)) (D.e+(U.physicalVelocity p s-D.e))) s
      rw [RA,RB]
      change HasDerivAt (fun z : ℝ=>U.physicalVelocity p z-D.e)
        (-(V.Γ (q,U.physicalCurve p s)) (U.physicalVelocity p s) (U.physicalVelocity p s)) s
      rw [← hΓ]
      exact (U.physicalVelocity_deriv p s).sub_const _
    · intro s
      rw [← edge]
      exact (U.actual_physical_chord_speed p s).trans hr
  have H2 : D.Solves (fun s=>V.physicalCurve q s-A s) (fun s=>V.physicalVelocity q s-D.e) := by
    refine ⟨(physicalCurve_cont V q).sub HA,(physicalVelocity_cont V q).sub continuous_const,
      ?_,fun s=>(V.physicalCurve_deriv q s).sub (dA s),?_,V.actual_physical_chord_speed q⟩
    · have p0 : V.physicalCurve q 0=D.start := (V.physicalCurve_ends q).1
      have p1 : V.physicalCurve q 1=D.start+D.e := (V.physicalCurve_ends q).2
      simp [A,straight,p0,p1]
    · intro s
      have RA' : A s+(V.physicalCurve q s-A s)=V.physicalCurve q s := by abel
      have RB' : D.e+(V.physicalVelocity q s-D.e)=V.physicalVelocity q s := by abel
      change HasDerivAt (fun z : ℝ=>V.physicalVelocity q z-D.e) (-(D.Γ (A s+(V.physicalCurve q s-A s)))
        (D.e+(V.physicalVelocity q s-D.e)) (D.e+(V.physicalVelocity q s-D.e))) s
      rw [RA',RB']
      exact (V.physicalVelocity_deriv q s).sub_const _
  have X₁ := D.unique H1 t
  have X₂ := D.unique H2 t
  have C := congrArg (fun u : E=>u+A t) (X₁.1.trans X₂.1.symm)
  have V' := congrArg (fun u : E=>u+D.e) (X₁.2.trans X₂.2.symm)
  exact ⟨by simpa only [sub_add_cancel] using C,by simpa only [sub_add_cancel] using V'⟩

theorem UniformChart.same_edge_physical_energy
    (U : UniformChart P E) (V : UniformChart P' E) (p : P) (q : P')
    (h₀ : U.origin p=V.origin q)
    (h₁ : U.origin p+U.scale p • U.direction p=V.origin q+V.scale q • V.direction q)
    (hΓ : ∀ x,U.Γ (p,x)=V.Γ (q,x)) (hg : ∀ x,U.g (p,x)=V.g (q,x)) :
    U.physicalEnergy p=V.physicalEnergy q := by
  unfold UniformChart.physicalEnergy edgeEnergy
  apply intervalIntegral.integral_congr
  intro t ht
  simp only [uIcc_of_le zero_le_one] at ht
  let s : UnitParam := ⟨t,ht⟩
  have X : U.physicalCurve p s=V.physicalCurve q s ∧
      U.physicalVelocity p s=V.physicalVelocity q s := by
    rcases le_total (U.physicalTube p).r (V.physicalTube q).r with h|h
    · exact U.same_edge_physical_curve_velocity_big_radius V p q h₀ h₁ hΓ h s
    · have E := V.same_edge_physical_curve_velocity_big_radius U q p h₀.symm h₁.symm
        (fun x=>(hΓ x).symm) h s
      exact ⟨E.1.symm,E.2.symm⟩
  change U.g (p,U.physicalCurve p s) (U.physicalVelocity p s) (U.physicalVelocity p s)=_
  rw [hg,X.1,X.2]

#print axioms UniformChart.physicalTube
#print axioms UniformChart.actual_physical_chord_speed
#print axioms UniformChart.same_edge_physical_curve_velocity_big_radius
#print axioms UniformChart.same_edge_physical_energy
end
end SAQG.Sections.Gravity.GeodesicRescaled

namespace SAQG.Sections.Gravity.ReggeInterpolation
open AffineStar GeodesicRescaled
noncomputable section
variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

/-- Actual shared original cell lengths follow from independent numerical
normalization choices for the same physical metric and endpoint labels. -/
theorem PhysicalGeodesicHistory.actual_sharedGeodesicEnergies (G : PhysicalGeodesicHistory R) :
    G.sharedGeodesicEnergies := by
  intro n q q' i j i' j' u h₀ h₁
  change (G.edge n q i j).physicalEnergy u=(G.edge n q' i' j').physicalEnergy u
  apply (G.edge n q i j).same_edge_physical_energy (G.edge n q' i' j') u u
  · rw [G.start,G.start,h₀]
  · rw [G.start,G.start,G.direction,G.direction]
    rw [h₁]
    abel
  · intro x
    rw [G.connection,G.connection]
  · intro x
    rw [G.metric,G.metric]

#print axioms PhysicalGeodesicHistory.actual_sharedGeodesicEnergies
end
end SAQG.Sections.Gravity.ReggeInterpolation
