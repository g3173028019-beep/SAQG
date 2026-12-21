import Gravity.Section08SharedGeodesic
import Gravity.Section08PhysicalChartConnection
import Gravity.Section08ActualTaylorCancellations

/-! The same signed lengths of the actual independently recomputed
short-edge solutions, read by two physical histories on the exact
registered vertex image. The normalized inputs use the same reference
hinge scale, so a hidden scale rescaling cannot change the comparator. -/
namespace SAQG.Sections.Gravity.GeodesicRescaled
open Set Filter GeodesicBVP GeodesicEdge ReggeInterpolation
open scoped Interval Topology ContDiff
noncomputable section
set_option maxHeartbeats 1650000

variable {P P' X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem UniformChart.physicalTube_identifies_solved_paths (U : UniformChart P X)
    (p : P) (t : UnitParam) :
    (U.physicalTube p).solvedCurve t=U.physicalCurve p t ∧
    (U.physicalTube p).solvedVelocity t=U.physicalVelocity p t := by
  let D := U.physicalTube p
  let A : ℝ→X := straight D.start D.e
  have cX : Continuous (U.physicalCurve p) :=
    continuous_const.add (((continuous_const.add (continuous_id.smul continuous_const)).add
      (U.tube p).solves.cont_pos).const_smul (U.scale p))
  have cV : Continuous (U.physicalVelocity p) :=
    (continuous_const.add (U.tube p).solves.cont_vel).const_smul (U.scale p)
  have start : U.physicalCurve p 0=D.start := (U.physicalCurve_ends p).1
  have finish : U.physicalCurve p 1=D.start+D.e := (U.physicalCurve_ends p).2
  have cA : Continuous A := continuous_const.add (continuous_id.smul continuous_const)
  have Q : D.Solves (fun s=>U.physicalCurve p s-A s) (fun s=>U.physicalVelocity p s-D.e) := by
    refine ⟨cX.sub cA,cV.sub continuous_const,?_,?_,?_,U.actual_physical_chord_speed p⟩
    · simp [A,straight,start,finish]
    · intro s
      exact (U.physicalCurve_deriv p s).sub (straight_deriv _ _ _)
    · intro s
      have AE : A s+(U.physicalCurve p s-A s)=U.physicalCurve p s := by abel
      have VE : D.e+(U.physicalVelocity p s-D.e)=U.physicalVelocity p s := by abel
      change HasDerivAt (fun v : ℝ=>U.physicalVelocity p v-D.e)
        (-(D.Γ (A s+(U.physicalCurve p s-A s)))
          (D.e+(U.physicalVelocity p s-D.e)) (D.e+(U.physicalVelocity p s-D.e))) s
      rw [AE,VE]
      exact (U.physicalVelocity_deriv p s).sub_const _
  have H := D.unique Q t
  constructor
  · change A t+D.deviation t=U.physicalCurve p t
    rw [←H.1]
    abel
  · change D.e+D.deviationVel t=U.physicalVelocity p t
    rw [←H.2]
    abel

theorem UniformChart.physicalTube_identifies_energy (U : UniformChart P X) (p : P) :
    edgeEnergy (fun x=>U.g (p,x)) (U.physicalTube p).solvedCurve (U.physicalTube p).solvedVelocity=
      U.physicalEnergy p := by
  unfold UniformChart.physicalEnergy edgeEnergy
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  let s : UnitParam := ⟨t,ht⟩
  have H := U.physicalTube_identifies_solved_paths p s
  change U.g (p,(U.physicalTube p).solvedCurve s) ((U.physicalTube p).solvedVelocity s)
      ((U.physicalTube p).solvedVelocity s)=_
  rw [H.1,H.2]

theorem UniformChart.transported_actual_edge_length
    (U : UniformChart P X) (V : UniformChart P' Y) (p : P) (q : P')
    (Ψ : X→Y) (hΨ : ContDiff ℝ 2 Ψ)
    (h₀ : Ψ (U.origin p)=V.origin q)
    (h₁ : Ψ (U.origin p+U.scale p • U.direction p)=V.origin q+V.scale q • V.direction q)
    (geom : ∀ t : UnitParam,
      let x := U.physicalCurve p t
      let g := fun x=>U.g (p,x)
      let g' := fun y=>V.g (q,y)
      DifferentiableAt ℝ g x ∧ DifferentiableAt ℝ g' (Ψ x) ∧
      (∀ᶠ z in 𝓝 x,g z=chartPullbackEdgeMetric (fderiv ℝ Ψ z) (g' (Ψ z))) ∧
      (∀ a b,g' (Ψ x) a b=g' (Ψ x) b a) ∧ Function.Injective (g' (Ψ x)) ∧
      Function.Surjective (fderiv ℝ Ψ x) ∧ MetricKoszulAt g (fun y=>U.Γ (p,y)) x ∧
      MetricKoszulAt g' (fun y=>V.Γ (q,y)) (Ψ x))
    (L B : ℝ) (hL : 0≤L) (hB : 0≤B)
    (hOp : ∀ x∈Metric.closedBall (U.physicalTube p).start ((U.physicalTube p).a+(U.physicalTube p).r),
      ‖fderiv ℝ Ψ x‖≤L)
    (hLip : ∀ x∈Metric.closedBall (U.physicalTube p).start ((U.physicalTube p).a+(U.physicalTube p).r),
      ‖fderiv ℝ Ψ x-fderiv ℝ Ψ (U.physicalTube p).start‖≤B*‖x-(U.physicalTube p).start‖)
    (hr : L*(U.physicalTube p).r+B*((U.physicalTube p).a+(U.physicalTube p).r)*(U.physicalTube p).a+
      B*(U.physicalTube p).a^2≤(V.physicalTube q).r) :
    V.physicalEnergy q=U.physicalEnergy p := by
  let D := U.physicalTube p
  let D' := V.physicalTube q
  let g := fun x=>U.g (p,x)
  let g' := fun x=>V.g (q,x)
  rw [←U.physicalTube_identifies_energy p,←V.physicalTube_identifies_energy q]
  apply actual_edge_moved_chart_same_energy D D' g g' Ψ hΨ h₀ h₁ _ L B hL hB hOp hLip hr
  intro t
  rw [(U.physicalTube_identifies_solved_paths p t).1]
  exact geom t

#print axioms UniformChart.physicalTube_identifies_solved_paths
#print axioms UniformChart.transported_actual_edge_length
end
end SAQG.Sections.Gravity.GeodesicRescaled
