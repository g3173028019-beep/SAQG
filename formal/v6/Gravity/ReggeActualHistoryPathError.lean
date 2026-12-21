import Gravity.ReggeActualHistoryPathIdentity

/-! Genuine fixed-endpoint energy estimates, normalized by the same
maximum incident hinge scale as the sampled geodesic action. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set AffineStar GeodesicRescaled
noncomputable section
set_option maxHeartbeats 850000

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

private theorem physical_path_normalized_scale (a M C r : ℝ) (ha : a≠0) :
    (a^2)⁻¹*((M+4)*a^4*(C*r)^2)=(M+4)*C^2*a^2*r^2 := by
  calc
    _=(a^2)⁻¹*a^2*((M+4)*a^2*(C*r)^2) := by ring
    _=_ := by rw [inv_mul_cancel₀ (pow_ne_zero _ ha),one_mul]; ring

theorem PhysicalGeodesicHistory.taylorPathError_bound_of_actual_tubes
    (G : PhysicalGeodesicHistory R) (n : ℕ) (h : H n) (t : ℝ) (c : Coord)
    (hg : Continuous (fun x => G.g (t,x))) (r C M : ℝ) (_hr : 0≤r) (_hC : 0≤C) (hM : 0≤M)
    (B : ∀ i j k,MetricTubeBounds (G.edge n (R.incidentCell n h i) j k) t)
    (hs : ∀ (i : Fin ((R.registry n).walk h).length) j k,
      |(G.edge n (R.incidentCell n h i) j k).scale t|≤(R.registry n).localHingeScale h)
    (hκ : ∀ i j k,(B i j k).κ≤C*r) (hMc : ∀ i j k,(B i j k).M≤M) :
    ‖G.taylorPathError n h t c‖ ≤ ((M+4)*C^2)*((R.registry n).localHingeScale h)^2*r^2 := by
  let a := (R.registry n).localHingeScale h
  have ha : 0<a := (R.registry n).localHingeScale_pos h
  have hB : 0≤((M+4)*C^2)*a^2*r^2 := by positivity
  apply (pi_norm_le_iff_of_nonneg hB).2
  intro i
  apply (pi_norm_le_iff_of_nonneg hB).2
  intro j
  apply (pi_norm_le_iff_of_nonneg hB).2
  intro k
  rw [Real.norm_eq_abs,G.taylorPathError_component_eq n h t c hg i j k,abs_mul,abs_of_nonneg (by positivity)]
  let W := G.edge n (R.incidentCell n h i) j k
  have hE := W.physicalEnergy_error t (B i j k)
  have hs4 : |W.scale t|^4≤a^4 := pow_le_pow_left₀ (abs_nonneg _) (hs i j k) _
  have hk2 : (B i j k).κ^2≤(C*r)^2 := pow_le_pow_left₀ (B i j k).κ_nonneg (hκ i j k) _
  have hup : |W.physicalEnergy t-W.straightPhysicalEnergy t|≤(M+4)*a^4*(C*r)^2 :=
    hE.trans (mul_le_mul
      (mul_le_mul (by linarith [hMc i j k]) hs4 (pow_nonneg (abs_nonneg _) _) (by positivity))
      hk2 (sq_nonneg _) (by positivity))
  have hInv : 0≤(a^2)⁻¹ := by positivity
  exact (mul_le_mul_of_nonneg_left hup hInv).trans_eq (physical_path_normalized_scale a M C r ha.ne')

#print axioms PhysicalGeodesicHistory.taylorPathError_bound_of_actual_tubes
end
end SAQG.Sections.Gravity.ReggeInterpolation
