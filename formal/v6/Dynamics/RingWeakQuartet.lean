import Dynamics.RingWeakMass

/-! The literal four-population seam density has a quantitative weak-load
limit at fixed circumference, base load, and proper mass. The bound uses
the already constructed genuine massive K₂ heat series and is uniform
in every finite winding truncation. Positive loads are the physical
increment directions; the exact four-trace derivative itself is two-sided. -/
noncomputable section
open MeasureTheory Set Filter SAQG.Quantum
open scoped Topology
namespace SAQG.Full.Dynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Unique ι]

def singleLoadedBaseMass (S : SpectralPort ι) (x : ℝ) : ℝ :=
  Real.sqrt (S.mass (default:ι)^2+x)

omit [DecidableEq ι] in
theorem singleLoadedBaseMass_pos (S : SpectralPort ι) (x : ℝ) (hx : 0 ≤ x) :
    0 < singleLoadedBaseMass S x :=
  Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos (S.positive _) _) hx)

omit [DecidableEq ι] in
theorem singleLoadedBaseMass_sq (S : SpectralPort ι) (x : ℝ) (hx : 0 ≤ x) :
    singleLoadedBaseMass S x ^2 = S.mass (default:ι)^2+x :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) hx)

theorem singleLoadedEigenSq (S : SpectralPort ι) (c : ℝ) (hc : 0 ≤ c) :
    (loadedPort S c hc).mass (default:ι) = S.mass (default:ι)^2+c := by
  have H := (loaded_posDef S c hc).isHermitian.trace_eq_sum_eigenvalues
  change (loadedSquaredMass S c).trace = ∑ i, (loadedPort S c hc).mass i at H
  rw [singleLoadedSquaredMass,Matrix.trace_diagonal,Finset.univ_unique,Finset.sum_singleton,
    Finset.sum_singleton] at H
  exact H.symm

theorem singleLoadedKineticMass_exact (S : SpectralPort ι) (c : ℝ) (hc : 0 ≤ c) :
    loadedKineticMass S c hc (default:ι) = singleLoadedBaseMass S c := by
  unfold loadedKineticMass singleLoadedBaseMass
  rw [singleLoadedEigenSq S c hc]

def singleAxialLoadedHeat (S : SpectralPort ι) (x a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) : PositiveRingHeat :=
  loadedAxialHeat S x a b (S.mass (default:ι)^2) ha hb
    (pow_pos (S.positive _) _) (fun i => by rw [Subsingleton.elim i default])

theorem singleLoadedHeatTrace4_mixed_derivative (S : SpectralPort ι) (t x : ℝ) :
    HasDerivAt (fun b => deriv (fun a => loadedHeatTrace4 S t x a b) 0)
      (t^2*Real.exp (-t*(S.mass (default:ι)^2+x))) 0 := by
  let f := fun q : ℝ => 1-Real.exp (-t*q)
  let E := Real.exp (-t*(S.mass (default:ι)^2+x))
  have hArg : HasDerivAt (fun q => -t*q) (-t) 0 := by
    simpa only [Function.id_def,mul_one] using (hasDerivAt_id (0:ℝ)).const_mul (-t)
  have hF : HasDerivAt f t 0 := by
    simpa only [f,mul_zero,Real.exp_zero,one_mul,neg_neg] using hArg.exp.const_sub 1
  have hw (b : ℝ) : deriv (fun a => loadedHeatTrace4 S t x a b) 0 = (E*t)*f b := by
    simp_rw [singleLoadedHeatTrace4_factor]
    exact ((hF.const_mul E).mul_const (f b)).deriv
  simp_rw [hw]
  convert hF.const_mul (E*t) using 1
  unfold E
  ring

private theorem weakWindingImage_bounds
    (S : SpectralPort ι) (x a b l : ℝ) (w : ℤ)
    (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hl : 0 < l) :
    let m := singleLoadedBaseMass S x
    let hm := singleLoadedBaseMass_pos S x hx
    let P := singleAxialLoadedHeat S x a b ha hb
    0 ≤ ringImage (kineticPairHeat m hm) w l-ringImage P w l/(a*b) ∧
    ringImage (kineticPairHeat m hm) w l-ringImage P w l/(a*b) ≤
      (a+b)*ringImage (kineticScalarHeat m hm) w l := by
  intro m hm P
  let Q := kineticPairHeat m hm
  let R := kineticScalarHeat m hm
  let f := fun t : ℝ => ringImageBody Q w l t-ringImageBody P w l t/(a*b)
  have hf : Integrable f ringTime :=
    (ringImageBody_integrable Q w l hl).sub ((ringImageBody_integrable P w l hl).div_const _)
  have H (t : ℝ) (ht : 0 < t) : 0 ≤ f t ∧ f t ≤ (a+b)*ringImageBody R w l t := by
    have h0 := singleAxialHeat_weak_error S x a b t hx ha hb ht.le
    have hms : m^2=S.mass (default:ι)^2+x := singleLoadedBaseMass_sq S x hx
    have he : f t = (Real.exp (-t*(S.mass (default:ι)^2+x))-axialHeat S x a b t/(a*b))*
        Real.exp (-ringRadius w l t) := by
      unfold f ringImageBody P Q kineticPairHeat pointRingHeat singleAxialLoadedHeat loadedAxialHeat
      dsimp only
      rw [hms]
      rw [show -(S.mass (default:ι)^2+x)*t = -t*(S.mass (default:ι)^2+x) by ring]
      ring
    rw [he]
    refine ⟨mul_nonneg h0.1 (Real.exp_pos _).le,?_⟩
    calc
      _ ≤ ((a+b)*t*Real.exp (-t*(S.mass (default:ι)^2+x)))*Real.exp (-ringRadius w l t) :=
        mul_le_mul_of_nonneg_right h0.2 (Real.exp_pos _).le
      _ = _ := by
        unfold ringImageBody R kineticScalarHeat
        dsimp only
        rw [hms]
        rw [show -(S.mass (default:ι)^2+x)*t = -t*(S.mass (default:ι)^2+x) by ring]
        ring
  have hInt : (∫ t, f t ∂ringTime) = ringImage Q w l-ringImage P w l/(a*b) := by
    unfold f ringImage
    rw [integral_sub (ringImageBody_integrable Q w l hl) ((ringImageBody_integrable P w l hl).div_const _),
      integral_div]
  have hA := integral_nonneg_of_ae (ringTime_ae.mono (fun t ht => (H t ht).1))
  have hB := integral_mono_ae hf ((ringImageBody_integrable R w l hl).const_mul _)
    (ringTime_ae.mono (fun t ht => (H t ht).2))
  rw [hInt] at hA hB
  rw [integral_const_mul] at hB
  exact ⟨hA,hB⟩

private theorem seamWeight_abs_le_one (w : ℤ) : |seamWindingWeight w| ≤ 1 := by
  have h := abs_le.1 (Real.abs_cos_le_one ((w:ℝ)*Real.pi))
  unfold seamWindingWeight
  exact abs_le.2 ⟨by linarith [h.1],by linarith [h.2]⟩

private theorem seamImageSummable (P : PositiveRingHeat) (l : ℝ) (hl : 0 < l) :
    Summable (fun w => seamWindingWeight w*ringImage P w l) := by
  have hs : Summable (fun w : ℤ => ringImage P w l) :=
    by simpa only [mul_zero,Real.cos_zero,one_mul] using windingEnergy_summable P 0 l hl
  refine hs.of_norm_bounded (fun w => ?_)
  rw [norm_mul,Real.norm_eq_abs (seamWindingWeight _),Real.norm_of_nonneg (ringImage_pos P w l hl).le]
  exact mul_le_of_le_one_left (ringImage_pos P w l hl).le (seamWeight_abs_le_one _)

private theorem singleWeakWeightedError (S : SpectralPort ι) (x a b l : ℝ) (w : ℤ)
    (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hl : 0 < l) :
    let m := singleLoadedBaseMass S x
    let hm := singleLoadedBaseMass_pos S x hx
    let P := singleAxialLoadedHeat S x a b ha hb
    ‖seamWindingWeight w*(ringImage (kineticPairHeat m hm) w l-ringImage P w l/(a*b))‖ ≤
      (a+b)*ringImage (kineticScalarHeat m hm) w l := by
  intro m hm P
  have H := weakWindingImage_bounds S x a b l w hx ha hb hl
  rw [norm_mul,Real.norm_eq_abs (seamWindingWeight _),Real.norm_of_nonneg H.1]
  exact (mul_le_of_le_one_left H.1 (seamWeight_abs_le_one _)).trans H.2

theorem singleWeak_finiteWinding_error (S : SpectralPort ι) (x a b l : ℝ) (W : Finset ℤ)
    (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hl : 0 < l) :
    let m := singleLoadedBaseMass S x
    let hm := singleLoadedBaseMass_pos S x hx
    let P := singleAxialLoadedHeat S x a b ha hb
    ‖∑ w ∈ W, seamWindingWeight w*(ringImage (kineticPairHeat m hm) w l-ringImage P w l/(a*b))‖ ≤
      (a+b)*∑ w ∈ W, ringImage (kineticScalarHeat m hm) w l := by
  intro m hm P
  rw [Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun w _ =>
    singleWeakWeightedError S x a b l w hx ha hb hl))

/-- Quantitative control survives the entire uncut signed quartet sum.
In particular, small increments are not exchanged against an unbounded
winding cutoff; the K₂ heat series gives the constant. -/
theorem singleWeakQuartet_error (S : SpectralPort ι) (x a b l : ℝ)
    (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hl : 0 < l) :
    let m := singleLoadedBaseMass S x
    let hm := singleLoadedBaseMass_pos S x hx
    let P := singleAxialLoadedHeat S x a b ha hb
    ‖seamMeanDensity (kineticPairHeat m hm) l-seamMeanDensity P l/(a*b)‖ ≤
      (a+b)*ringImageEnergy (kineticScalarHeat m hm) 0 l := by
  intro m hm P
  let Q := kineticPairHeat m hm
  let R := kineticScalarHeat m hm
  let f := fun w : ℤ => seamWindingWeight w*(ringImage Q w l-ringImage P w l/(a*b))
  have hsR : Summable (fun w : ℤ => ringImage R w l) :=
    by simpa only [mul_zero,Real.cos_zero,one_mul] using windingEnergy_summable R 0 l hl
  have hs := (hsR.mul_left (a+b))
  have H : ‖∑' w, f w‖ ≤ ∑' w : ℤ, (a+b)*ringImage R w l :=
    tsum_of_norm_bounded hs.hasSum (fun w => singleWeakWeightedError S x a b l w hx ha hb hl)
  have Hf : (∑' w, f w) = (∑' w : ℤ, seamWindingWeight w*ringImage Q w l)-
      (∑' w : ℤ, seamWindingWeight w*ringImage P w l)/(a*b) := by
    have hF (w : ℤ) : f w = seamWindingWeight w*ringImage Q w l-
        (seamWindingWeight w*ringImage P w l)/(a*b) := by unfold f; ring
    simp_rw [hF,(seamImageSummable Q l hl).tsum_sub ((seamImageSummable P l hl).div_const _),tsum_div_const]
  rw [Hf,tsum_mul_left] at H
  rw [seamMeanDensity_images Q l hl,seamMeanDensity_images P l hl]
  unfold ringImageEnergy
  simp only [mul_zero,Real.cos_zero,one_mul]
  rw [show (8*Real.pi)⁻¹*(∑' w : ℤ, seamWindingWeight w*ringImage Q w l)-
    (8*Real.pi)⁻¹*(∑' w : ℤ, seamWindingWeight w*ringImage P w l)/(a*b) =
      (8*Real.pi)⁻¹*((∑' w : ℤ, seamWindingWeight w*ringImage Q w l)-
      (∑' w : ℤ, seamWindingWeight w*ringImage P w l)/(a*b)) by ring]
  rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (8*Real.pi)⁻¹)]
  convert mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ (8*Real.pi)⁻¹) using 1
  ring

def singleQuartetWork (S : SpectralPort ι) (x l : ℝ) (q : ℝ×ℝ) : ℝ :=
  if ha : 0 < q.1 then
    if hb : 0 < q.2 then seamMeanDensity (singleAxialLoadedHeat S x q.1 q.2 ha hb) l
    else 0
  else 0

theorem singleWeakQuartet_limit (S : SpectralPort ι) (x l : ℝ) (hx : 0 ≤ x) (hl : 0 < l) :
    let m := singleLoadedBaseMass S x
    let hm := singleLoadedBaseMass_pos S x hx
    Tendsto (fun q : ℝ×ℝ => singleQuartetWork S x l q/(q.1*q.2))
      (𝓝[(Ioi (0:ℝ)) ×ˢ (Ioi (0:ℝ))] (0,0))
      (𝓝 (seamMeanDensity (kineticPairHeat m hm) l)) := by
  intro m hm
  let C := ringImageEnergy (kineticScalarHeat m hm) 0 l
  have hC : Continuous (fun q : ℝ×ℝ => (q.1+q.2)*C) := by fun_prop
  have hL : Tendsto (fun q : ℝ×ℝ => (q.1+q.2)*C) (𝓝[(Ioi (0:ℝ)) ×ˢ (Ioi (0:ℝ))] (0,0)) (𝓝 0) := by
    have hc0 : ContinuousAt (fun q : ℝ×ℝ => (q.1+q.2)*C) ((0,0):ℝ×ℝ) := hC.continuousAt
    simpa only [add_zero,zero_mul] using
      hc0.tendsto.mono_left (nhdsWithin_le_nhds (s:=(Ioi (0:ℝ)) ×ˢ (Ioi (0:ℝ))))
  apply tendsto_iff_norm_sub_tendsto_zero.2
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hL
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hq1 : 0 < q.1 := hq.1
  have hq2 : 0 < q.2 := hq.2
  unfold singleQuartetWork C
  rw [dite_eq_left hq1,dite_eq_left hq2,← norm_sub_rev]
  exact singleWeakQuartet_error S x q.1 q.2 l hx hq1 hq2 hl

omit [DecidableEq ι] in
theorem singleWeakQuartet_kinetic_readout (S : SpectralPort ι) (x l : ℝ) (hx : 0 ≤ x) :
    let m := singleLoadedBaseMass S x
    let hm := singleLoadedBaseMass_pos S x hx
    m^2*seamMeanDensity (kineticPairHeat m hm) l =
      (kineticPairRing m hm 0 l+3*kineticPairRing m hm Real.pi l)/4 := by
  intro m hm
  unfold kineticPairRing seamMeanDensity
  ring

#print axioms singleLoadedKineticMass_exact
#print axioms singleWeakQuartet_kinetic_readout
#print axioms singleLoadedHeatTrace4_mixed_derivative
#print axioms singleWeak_finiteWinding_error
#print axioms singleWeakQuartet_limit
end SAQG.Full.Dynamics
