import Gravity.Section08ChartedPhysicalLengths

/-! An oriented registered short edge and its independently solved
opposite incidence give one symmetric signed squared length. The
reverse comparison preserves the exact physical geodesic, not the
choice of normalized chart radius or edge scale. -/
namespace SAQG.Sections.Gravity.GeodesicRescaled
open Set Filter GeodesicBVP GeodesicEdge ReggeInterpolation
open scoped Interval Topology ContDiff
noncomputable section
set_option maxHeartbeats 1400000

variable {P P' X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

theorem UniformChart.reverse_physical_paths_of_radius
    (U : UniformChart P X) (V : UniformChart P' X) (p : P) (q : P')
    (h₀ : U.origin p+U.scale p • U.direction p=V.origin q)
    (h₁ : U.origin p=V.origin q+V.scale q • V.direction q)
    (hΓ : ∀ x,U.Γ (p,x)=V.Γ (q,x))
    (hr : (U.physicalTube p).r≤(V.physicalTube q).r) (s : UnitParam) :
    V.physicalCurve q s=U.physicalCurve p (1-(s:ℝ)) ∧
      V.physicalVelocity q s= -U.physicalVelocity p (1-(s:ℝ)) := by
  let D := V.physicalTube q
  let A := straight D.start D.e
  let c := fun t : ℝ=>1-t
  let Xr := fun t=>U.physicalCurve p (c t)
  let Vr := fun t=> -U.physicalVelocity p (c t)
  have HU : Continuous (U.physicalCurve p) :=
    continuous_const.add (((continuous_const.add (continuous_id.smul continuous_const)).add
      (U.tube p).solves.cont_pos).const_smul (U.scale p))
  have HV : Continuous (U.physicalVelocity p) :=
    (continuous_const.add (U.tube p).solves.cont_vel).const_smul (U.scale p)
  have HC : Continuous c := continuous_const.sub continuous_id
  have HA : Continuous A := continuous_const.add (continuous_id.smul continuous_const)
  have e : D.e= -(U.physicalTube p).e := by
    have A₀ : U.origin p+(U.physicalTube p).e=D.start := h₀
    have A₁ : U.origin p=D.start+D.e := h₁
    rw [A₁] at A₀
    rw [add_assoc] at A₀
    have F : D.start+(D.e+(U.physicalTube p).e)=D.start+0 := by simpa only [add_zero] using A₀
    exact eq_neg_of_add_eq_zero_left (add_left_cancel F)
  have E0 : Xr 0=D.start := by
    change U.physicalCurve p (1-0)=D.start
    rw [sub_zero,(U.physicalCurve_ends p).2]
    exact h₀
  have E1 : Xr 1=D.start+D.e := by
    change U.physicalCurve p (1-1)=D.start+D.e
    rw [sub_self,(U.physicalCurve_ends p).1]
    exact h₁
  let flip : UnitParam→UnitParam := fun t=>⟨c t, by
    change 0≤1-(t:ℝ) ∧ 1-(t:ℝ)≤1
    exact ⟨sub_nonneg.mpr t.property.2,sub_le_self _ t.property.1⟩⟩
  have Hd (t : ℝ) : HasDerivAt c (-1) t := by
    simpa only [c,id_eq] using HasDerivAt.const_sub (1:ℝ) (hasDerivAt_id t)
  have Hx (t : UnitParam) : HasDerivAt Xr (Vr t) t := by
    have H : HasDerivAt (U.physicalCurve p) (U.physicalVelocity p (c t)) (c t) :=
      U.physicalCurve_deriv p (flip t)
    have W := H.scomp (t:ℝ) (Hd t)
    simpa only [Xr,Vr,Function.comp_def,neg_one_smul] using W
  have Hv (t : UnitParam) : HasDerivAt Vr
      (-(D.Γ (Xr t)) (Vr t) (Vr t)) t := by
    have H : HasDerivAt (U.physicalVelocity p)
        (-(U.Γ (p,U.physicalCurve p (c t))) (U.physicalVelocity p (c t))
          (U.physicalVelocity p (c t))) (c t) :=
      U.physicalVelocity_deriv p (flip t)
    have Q := (H.scomp (t:ℝ) (Hd t)).neg
    have VV : (-(U.physicalVelocity p ∘ c))=Vr := rfl
    rw [VV] at Q
    change HasDerivAt Vr (-(D.Γ (U.physicalCurve p (c t))) (-U.physicalVelocity p (c t))
      (-U.physicalVelocity p (c t))) t
    change (HasDerivAt Vr (-(V.Γ (q,U.physicalCurve p (c t))) (-U.physicalVelocity p (c t)) (-U.physicalVelocity p (c t))) t)
    rw [←hΓ]
    have N (F : X→L[ℝ] X) (v : X) : (-F) v= -(F v) := rfl
    simpa only [neg_one_smul,neg_neg,map_neg,N] using Q
  have Q : D.Solves (fun t=>Xr t-A t) (fun t=>Vr t-D.e) := by
    refine ⟨(HU.comp HC).sub HA,(HV.comp HC).neg.sub continuous_const,
      ?_,fun t=>(Hx t).sub (straight_deriv _ _ _),?_,?_⟩
    · simp [A,straight,E0,E1]
    · intro t
      have AE : A t+(Xr t-A t)=Xr t := by abel
      have VE : D.e+(Vr t-D.e)=Vr t := by abel
      change HasDerivAt (fun u : ℝ=>Vr u-D.e)
        (-(D.Γ (A t+(Xr t-A t))) (D.e+(Vr t-D.e)) (D.e+(Vr t-D.e))) t
      rw [AE,VE]
      exact (Hv t).sub_const _
    · intro t
      have N : Vr t-D.e= -(U.physicalVelocity p (flip t)-(U.physicalTube p).e) := by
        rw [e]
        change -U.physicalVelocity p (c t) - -(U.physicalTube p).e=_
        abel
      rw [N,norm_neg]
      exact (U.actual_physical_chord_speed p (flip t)).trans hr
  have Ident := V.physicalTube_identifies_solved_paths q s
  have W := D.unique Q s
  constructor
  · rw [←Ident.1]
    change A s+D.deviation s=Xr s
    rw [←W.1]
    abel
  · rw [←Ident.2]
    change D.e+D.deviationVel s=Vr s
    rw [←W.2]
    abel

theorem UniformChart.reverse_actual_physical_length_of_radius
    (U : UniformChart P X) (V : UniformChart P' X) (p : P) (q : P')
    (h₀ : U.origin p+U.scale p • U.direction p=V.origin q)
    (h₁ : U.origin p=V.origin q+V.scale q • V.direction q)
    (hΓ : ∀ x,U.Γ (p,x)=V.Γ (q,x))
    (hG : ∀ x,U.g (p,x)=V.g (q,x))
    (hr : (U.physicalTube p).r≤(V.physicalTube q).r) :
    V.physicalEnergy q=U.physicalEnergy p := by
  let f := fun t=>U.g (p,U.physicalCurve p t) (U.physicalVelocity p t) (U.physicalVelocity p t)
  unfold UniformChart.physicalEnergy edgeEnergy
  change _=∫ t in (0:ℝ)..1,f t
  have E : (∫ t in (0:ℝ)..1,f (1-t))=∫ t in (0:ℝ)..1,f t := by
    rw [intervalIntegral.integral_comp_sub_left,sub_self,sub_zero]
  rw [←E]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  let s : UnitParam := ⟨t,ht⟩
  have H := U.reverse_physical_paths_of_radius V p q h₀ h₁ hΓ hr s
  change V.g (q,V.physicalCurve q s) (V.physicalVelocity q s) (V.physicalVelocity q s)=f (1-(s:ℝ))
  rw [H.1,H.2,←hG]
  have N (F : X→L[ℝ] ℝ) (v : X) : (-F) v= -(F v) := rfl
  simp only [f,map_neg,N,neg_neg]

theorem UniformChart.reverse_actual_physical_length
    (U : UniformChart P X) (V : UniformChart P' X) (p : P) (q : P')
    (h₀ : U.origin p+U.scale p • U.direction p=V.origin q)
    (h₁ : U.origin p=V.origin q+V.scale q • V.direction q)
    (hΓ : ∀ x,U.Γ (p,x)=V.Γ (q,x))
    (hG : ∀ x,U.g (p,x)=V.g (q,x)) :
    V.physicalEnergy q=U.physicalEnergy p := by
  rcases le_total (U.physicalTube p).r (V.physicalTube q).r with h|h
  · exact U.reverse_actual_physical_length_of_radius V p q h₀ h₁ hΓ hG h
  · exact (V.reverse_actual_physical_length_of_radius U q p h₁.symm h₀.symm
      (fun x=>(hΓ x).symm) (fun x=>(hG x).symm) h).symm

end
end SAQG.Sections.Gravity.GeodesicRescaled

namespace SAQG.Sections.Gravity.ReggeInterpolation
open GeodesicRescaled AffineStar
noncomputable section

theorem PhysicalGeodesicHistory.actual_squaredEdges_symmetric
    {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}
    (G : PhysicalGeodesicHistory R) (n : ℕ) (q : Q n) (t : ℝ) (i j : Vtx) :
    G.squaredEdges n q t i j=G.squaredEdges n q t j i := by
  change (G.edge n q i j).physicalEnergy t=(G.edge n q j i).physicalEnergy t
  symm
  apply (G.edge n q i j).reverse_actual_physical_length (G.edge n q j i) t t
  · rw [G.start,G.start,G.direction]
    abel
  · rw [G.start,G.start,G.direction]
    abel
  · intro x; rw [G.connection,G.connection]
  · intro x; rw [G.metric,G.metric]

#print axioms GeodesicRescaled.UniformChart.reverse_actual_physical_length
#print axioms PhysicalGeodesicHistory.actual_squaredEdges_symmetric
end
end SAQG.Sections.Gravity.ReggeInterpolation
