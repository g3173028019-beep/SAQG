import Dynamics.RingSeamLongImage
import Dynamics.RingTraceExposure
import Dynamics.RingSeamImages

/-! Long-circle first winding for the original four loaded matrix
traces, on the physical visible support chart when the unshifted
least eigenmass is simple. The existing strictly increasing lowest
eigenvalue theorem supplies the actual positive-load corner gaps. -/
noncomputable section
open Set Filter MeasureTheory SAQG.Quantum
open scoped Topology
namespace SAQG.Full.Dynamics

abbrev SeamMassCorner := Bool × Bool

def seamCornerLoad (x a b : ℝ) (c : SeamMassCorner) : ℝ :=
  x + (if c.1 then a else 0)+(if c.2 then b else 0)

def seamCornerSign (c : SeamMassCorner) : ℝ := if c.1=c.2 then 1 else -1

theorem seamCornerLoad_nonneg (x a b : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (c : SeamMassCorner) : 0 ≤ seamCornerLoad x a b c := by
  rcases c with ⟨i,j⟩
  cases i <;> cases j <;> simp [seamCornerLoad] <;> linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def seamCornerEigen (S : SpectralPort ι) (x a b : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (j : SeamMassCorner×ι) : ℝ :=
  (loadedPort S (seamCornerLoad x a b j.1) (seamCornerLoad_nonneg x a b hx ha hb _)).mass j.2

def seamCornerMass (S : SpectralPort ι) (x a b : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (j : SeamMassCorner×ι) : ℝ := Real.sqrt (seamCornerEigen S x a b hx ha hb j)

private theorem seamCornerEigen_pos (S : SpectralPort ι) (x a b : ℝ)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (j : SeamMassCorner×ι) :
    0 < seamCornerEigen S x a b hx ha hb j :=
  (loadedPort S (seamCornerLoad x a b j.1) (seamCornerLoad_nonneg x a b hx ha hb _)).positive _

theorem seamCornerMass_pos (S : SpectralPort ι) (x a b : ℝ)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (j : SeamMassCorner×ι) :
    0 < seamCornerMass S x a b hx ha hb j :=
  Real.sqrt_pos.2 (seamCornerEigen_pos _ _ _ _ _ _ _ _)

theorem original_four_trace_corner_expansion (S : SpectralPort ι) (x a b t : ℝ)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    loadedHeatTrace4 S t x a b =
      ∑ j : SeamMassCorner×ι, seamCornerSign j.1 *
        Real.exp (-t*(seamCornerMass S x a b hx ha hb j)^2) := by
  simp_rw [seamCornerMass,Real.sq_sqrt (seamCornerEigen_pos _ _ _ _ _ _ _ _).le]
  have hlook (j : SeamMassCorner) :
      (∑ i : ι, seamCornerSign j*Real.exp (-t*seamCornerEigen S x a b hx ha hb (j,i))) =
      seamCornerSign j*loadedHeatTrace S t (seamCornerLoad x a b j) := by
    rw [loadedHeatTrace_spectrum S t _ (seamCornerLoad_nonneg x a b hx ha hb j),Finset.mul_sum]
    rfl
  rw [Fintype.sum_prod_type]
  simp_rw [hlook]
  rw [Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_bool,Fintype.sum_bool]
  simp only [seamCornerLoad,seamCornerSign,Bool.false_eq_true,Bool.true_eq_false,ite_true,
    ite_false,add_zero,one_mul,neg_one_mul]
  unfold loadedHeatTrace4
  ring

private def longMassBody (m d t : ℝ) : ℝ :=
  t⁻¹^2 * Real.exp (-(m^2)*t-d^2/(4*t))

private theorem longMassBody_integrable (m d : ℝ) (hm : 0 < m) (hd : 0 < d) :
    Integrable (longMassBody m d) ringTime := by
  apply Integrable.of_integral_ne_zero
  unfold longMassBody
  rw [originalMassiveImage_KOne m d hm hd]
  exact (mul_pos (by positivity) (windingKOne_pos _ (by positivity))).ne'

def seamOriginalMassImage (m l : ℝ) (n : ℕ) : ℝ :=
  (4*m/((n+1:ℕ)*l))*windingKOrder 1 (((n+1:ℕ):ℝ)*(m*l))

theorem original_ring_whole_positive_winding_corner_image (S : SpectralPort ι)
    (x a b δ l : ℝ) (n : ℕ) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ)
    (hg : ∀ i, δ ≤ S.mass i^2) (hl : 0 < l) :
    let P := loadedAxialHeat S x a b δ ha hb hδ hg
    ringImage P (n+1:ℕ) l = ∑ j : SeamMassCorner×ι, seamCornerSign j.1 *
      seamOriginalMassImage (seamCornerMass S x a b hx ha.le hb.le j) l n := by
  intro P
  let μ := seamCornerMass S x a b hx ha.le hb.le
  let d := ((n+1:ℕ):ℝ)*l
  have hd : 0 < d := by unfold d; positivity
  have hμ (j : SeamMassCorner×ι) : 0 < μ j := seamCornerMass_pos _ _ _ _ _ _ _ _
  have hi (j : SeamMassCorner×ι) :
      Integrable (fun t => seamCornerSign j.1*longMassBody (μ j) d t) ringTime :=
    (longMassBody_integrable (μ j) d (hμ j) hd).const_mul _
  unfold ringImage
  have he : ringImageBody P (n+1:ℕ) l =ᵐ[ringTime]
      fun t => ∑ j : SeamMassCorner×ι, seamCornerSign j.1*longMassBody (μ j) d t := by
    filter_upwards [ringTime_ae] with t ht
    have hh := loadedHeatTrace4_eq_mixed_heat S x a b δ t hx ha.le hb.le ht.le hg
    have H' : axialHeat S x a b t = loadedHeatTrace4 S t x a b/t^2 := by
      apply (eq_div_iff (pow_ne_zero _ ht.ne')).2
      rw [hh]
      ring
    unfold ringImageBody P loadedAxialHeat
    dsimp only
    rw [H',original_four_trace_corner_expansion S x a b t hx ha.le hb.le]
    simp only [div_eq_mul_inv,Finset.sum_mul,ringRadius,Int.cast_natCast,μ,d,longMassBody]
    apply Finset.sum_congr rfl
    intro j _
    rw [show -(seamCornerMass S x a b hx ha.le hb.le j)^2*t =
      -t*(seamCornerMass S x a b hx ha.le hb.le j)^2 by ring,sub_eq_add_neg,Real.exp_add]
    field_simp [ht.ne']
  rw [integral_congr_ae he,integral_finsetSum _ (fun j _ => hi j)]
  simp only [integral_const_mul]
  apply Finset.sum_congr rfl
  intro j _
  unfold longMassBody
  rw [originalMassiveImage_KOne _ _ (hμ j) hd]
  rw [show μ j*d = ((n+1:ℕ):ℝ)*(μ j*l) by unfold d; ring]
  rfl

#print axioms original_four_trace_corner_expansion
#print axioms original_ring_whole_positive_winding_corner_image
end SAQG.Full.Dynamics
