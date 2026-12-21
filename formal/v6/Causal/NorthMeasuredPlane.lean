import Causal.NorthReferenceBranch
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The normal-plane marking from actual Lorentz coordinates: the first
two registered hinge spokes span the first two spatial axes in the strict
triangular cell chart. The remaining projected coordinates are exactly
(t,z). A spacelike pair determines its future unit normal and the real
rapidity, without supplying those quantities as independent data. -/
namespace SAQG.Causal.FacetTransport
open FixedFacet Matrix
open scoped Matrix
noncomputable section

def chartNormal : OrientedPlane where
  timeAxis := basis4 0
  spaceAxis := basis4 3
  timeFuture := by norm_num [basis4]
  timeUnit := by norm_num [lor,eta4,basis4,Matrix.mulVec_diagonal,single_dotProduct]
  spaceUnit := by norm_num [lor,eta4,basis4,Matrix.mulVec_diagonal,single_dotProduct]
  perp := by norm_num [lor,eta4,basis4,Matrix.mulVec_diagonal,single_dotProduct]

def sliceIntoHingePlane (v : V4) : V4 :=
  chartNormal.put (v 0,v 3)

theorem chartNormal_coordinates (t z : ℝ) : chartNormal.put (t,z)=fromTuple (t,0,0,z) := by
  funext i
  fin_cases i <;> simp [OrientedPlane.put,chartNormal,basis4,fromTuple,Pi.smul_apply,smul_eq_mul]

theorem chartNormal_bilinear (u v : ℝ×ℝ) :
    lor (chartNormal.put u) (chartNormal.put v) = -u.1*v.1+u.2*v.2 := by
  rcases u with ⟨t,z⟩
  rcases v with ⟨p,q⟩
  rw [chartNormal_coordinates,chartNormal_coordinates,lor_from_tuple]
  simp [FixedFacet.lorentzDot4]

/-- The projection is actual: its discarded component lies in the span
of the two marked hinge edges. Both positive diagonal entries in the
spatial Gram chart are used, so one is not postulating a special embedding
of an arbitrary hinge. -/
theorem canonical_hinge_projection_is_geometric (G : LorentzGram)
    (strict : G.Strict) (v : V4) :
    let A := canonicalFacet G strict
    (∃ a b : ℝ, v-sliceIntoHingePlane v = a • A.edge 0+b • A.edge 1) ∧
      lor (sliceIntoHingePlane v) (A.edge 0)=0 ∧
      lor (sliceIntoHingePlane v) (A.edge 1)=0 := by
  let A := canonicalFacet G strict
  obtain ⟨ha,hc,_⟩ := G.spatial.pivot_roots_positive strict.facet
  have a0 : A.edge 0=fromTuple (0,G.spatial.a,0,0) := by
    change canonicalPoint G (0:Fin 3).succ-canonicalPoint G 0=_
    simp only [canonicalPoint,Fin.cases_succ,Fin.cases_zero,sub_zero]
    rfl
  have a1 : A.edge 1=fromTuple (0,G.spatial.b,G.spatial.c,0) := by
    change canonicalPoint G (1:Fin 3).succ-canonicalPoint G 0=_
    simp only [canonicalPoint,Fin.cases_succ,Fin.cases_zero,sub_zero]
    rfl
  unfold sliceIntoHingePlane
  rw [chartNormal_coordinates]
  change (∃ a b : ℝ, v-fromTuple (v 0,0,0,v 3)=a • A.edge 0+b • A.edge 1) ∧
    lor (fromTuple (v 0,0,0,v 3)) (A.edge 0)=0 ∧
    lor (fromTuple (v 0,0,0,v 3)) (A.edge 1)=0
  rw [a0,a1,lor_from_tuple,lor_from_tuple]
  refine ⟨⟨(v 1-G.spatial.b*(v 2/G.spatial.c))/G.spatial.a,v 2/G.spatial.c,?_⟩,?_,?_⟩
  · funext i
    fin_cases i <;> simp [fromTuple,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    · field_simp [ha.ne',hc.ne']
      ring
    · field_simp [hc.ne']
  · simp [FixedFacet.lorentzDot4]
  · simp [FixedFacet.lorentzDot4]

def axialSign (z : ℝ) : ℝ := if z<0 then -1 else 1
def rayRadius (t z : ℝ) : ℝ := √(z^2-t^2)
def measuredBeta (t z : ℝ) : ℝ := Real.arsinh (axialSign z*t/rayRadius t z)

theorem axial_sign_sq (z : ℝ) : axialSign z ^ 2=1 := by
  unfold axialSign
  split <;> norm_num

theorem axial_sign_times_coordinate (z : ℝ) : axialSign z*z=|z| := by
  unfold axialSign
  split
  · rename_i h
    simp [abs_of_neg h]
  · rename_i h
    simp [abs_of_nonneg (le_of_not_gt h)]

theorem measuredSpacelikeRay_exact (t z : ℝ) (h : 0<z^2-t^2) :
    (t,z)=(axialSign z*rayRadius t z) • unitS (measuredBeta t z) := by
  let s := axialSign z
  let r := rayRadius t z
  let b := measuredBeta t z
  have hr : 0<r := Real.sqrt_pos.2 h
  have hr₂ : r^2=z^2-t^2 := Real.sq_sqrt h.le
  have hs₂ : s^2=1 := axial_sign_sq z
  have bS : Real.sinh b=s*t/r := Real.sinh_arsinh _
  have rS : r*Real.sinh b=s*t := by rw [bS, mul_div_cancel₀ _ hr.ne']
  have hC : Real.cosh b ^ 2 - Real.sinh b ^ 2=1 := Real.cosh_sq_sub_sinh_sq b
  have rC2 : (r*Real.cosh b)^2=z^2 := by
    have hn := congrArg (fun x : ℝ => r^2*x) hC
    have e : (r*Real.cosh b)^2=r^2+(r*Real.sinh b)^2 := by nlinarith [hn]
    rw [e,rS,hr₂,mul_pow,hs₂,one_mul]
    ring
  have rC : r*Real.cosh b=|z| := by
    rw [←Real.sqrt_sq (mul_nonneg hr.le (Real.cosh_pos b).le),rC2,Real.sqrt_sq_eq_abs]
  have az : s*z=|z| := axial_sign_times_coordinate z
  change (t,z)=(s*r) • (Real.sinh b,Real.cosh b)
  apply Prod.ext
  · change t=s*r*Real.sinh b
    rw [mul_assoc,rS,←mul_assoc,←pow_two,hs₂,one_mul]
  · change z=s*r*Real.cosh b
    rw [mul_assoc,rC,←az,←mul_assoc,←pow_two,hs₂,one_mul]

theorem actual_north_chart_incoming_ray_mark (k : Fin 3) (side : Bool)
    (d : NorthLengthVariation)
    (margin : 0<(referenceNorthChart d k false).w^2-((referenceNorthChart d k false).time side)^2) :
    let G := referenceNorthChart d k false
    let b := measuredBeta (G.time side) G.w
    let scale := axialSign G.w*rayRadius (G.time side) G.w
    sliceIntoHingePlane (fromTuple (G.spoke3 side))=scale • chartNormal.put (unitS b) ∧
      scale≠0 ∧ 0<(chartNormal.put (unitT b)) 0 ∧
      lor (chartNormal.put (unitT b)) (chartNormal.put (unitT b))=-1 ∧
      lor (chartNormal.put (unitT b)) (sliceIntoHingePlane (fromTuple (G.spoke3 side)))=0 := by
  let G := referenceNorthChart d k false
  let b := measuredBeta (G.time side) G.w
  let scale := axialSign G.w*rayRadius (G.time side) G.w
  let u := (G.time side,G.w)
  have hU : sliceIntoHingePlane (fromTuple (G.spoke3 side))=chartNormal.put u := by
    dsimp only [sliceIntoHingePlane, u]
    have e0 : (fromTuple (G.spoke3 side)) 0=G.time side := by simp [fromTuple,LorentzGram.spoke3]
    have e3 : (fromTuple (G.spoke3 side)) 3=G.w := by norm_num [fromTuple,LorentzGram.spoke3]
    rw [e0,e3]
  have hu : u=scale • unitS b := measuredSpacelikeRay_exact (G.time side) G.w margin
  have trans : chartNormal.put u=scale • chartNormal.put (unitS b) := by
    rw [hu]
    funext i
    simp only [OrientedPlane.put,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Pi.smul_apply,Pi.add_apply]
    ring
  have hs : scale≠0 := by
    have s0 : axialSign G.w≠0 := by unfold axialSign; split <;> norm_num
    exact mul_ne_zero s0 (Real.sqrt_pos.2 margin).ne'
  refine ⟨hU.trans trans,hs,?_,?_,?_⟩
  · change 0<(chartNormal.put (Real.cosh b,Real.sinh b)) 0
    rw [chartNormal_coordinates]
    simpa [fromTuple] using Real.cosh_pos b
  · rw [chartNormal_bilinear]
    have h := Real.cosh_sq_sub_sinh_sq b
    dsimp [unitT]
    nlinarith
  · rw [hU,hu,chartNormal_bilinear]
    simp only [unitT,unitS,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring


theorem axial_sign_units {z p q : ℝ}
    (hp : p^2=1) (hq : q^2=1) (hs : 0<z*p*q) :
    axialSign z=p*q := by
  have h : (p*q-1)*(p*q+1)=0 := by
    have m : (p*q)^2=1 := by rw [mul_pow,hp,hq,mul_one]
    nlinarith
  rcases mul_eq_zero.mp h with h | h
  · have e := sub_eq_zero.mp h
    have z' : 0<z := by
      rwa [mul_assoc,e,mul_one] at hs
    simp [axialSign,not_lt_of_gt z',e]
  · have e : p*q= -1 := by linarith
    have z' : z<0 := by
      rw [mul_assoc,e,mul_neg_one] at hs
      linarith
    simp [axialSign,z',e]

theorem reference_parity_square (k : Fin 3) : (referencePlaneParity k : ℝ)^2=1 := by
  fin_cases k <;> norm_num [referencePlaneParity]

/-- For each point of a single open eleven-length chart, the actual
third shell ray can be read in a normal plane with its rapidity and future
unit normal reconstructed from the local Lorentz realization. The same
finite parity determines the sign on the open neighborhood. -/
theorem reference_open_measured_normal_charts :
    ∃ U : Set NorthLengthVariation, IsOpen U ∧ (0 : NorthLengthVariation)∈U ∧
      ∀ d ∈ U, ∀ k side, let G := referenceNorthChart d k false
        let t := G.time side
        let b := measuredBeta t G.w
        let s := axialSign G.w*rayRadius t G.w
        sliceIntoHingePlane (fromTuple (G.spoke3 side))=s • chartNormal.put (unitS b) ∧
          s≠0 ∧ 0<(chartNormal.put (unitT b)) 0 ∧
          lor (chartNormal.put (unitT b)) (chartNormal.put (unitT b))=-1 ∧
          lor (chartNormal.put (unitT b)) (sliceIntoHingePlane (fromTuple (G.spoke3 side)))=0 ∧
          axialSign G.w=(referencePlaneParity k : ℝ)*(referencePlaneParity (k+2) : ℝ) := by
  obtain ⟨U,ho,h0,hU⟩ := reference_ring_measured_branch_common_open
  refine ⟨U,ho,h0,fun d hd k side => ?_⟩
  obtain ⟨_,mx⟩ := hU d hd k
  obtain ⟨_,margin,sg⟩ := mx side
  obtain ⟨h1,h2,h3,h4,h5⟩ := actual_north_chart_incoming_ray_mark k side d margin
  exact ⟨h1,h2,h3,h4,h5,axial_sign_units
    (reference_parity_square k) (reference_parity_square (k+2)) sg⟩

#print axioms reference_open_measured_normal_charts

#print axioms canonical_hinge_projection_is_geometric
#print axioms actual_north_chart_incoming_ray_mark
end
end SAQG.Causal.FacetTransport

