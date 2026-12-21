import Foundation.WessZuminoRegularValue
import Foundation.WessZuminoSU2Stereo

/-! Common regular matrix value for actual smooth simplex maps into
the embedded SU(2). The pole may occur elsewhere on the simplex:
only the true partial chart is used for Sard and inverse calculus.
Each actual fibre over the selected value is compact and finite. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
open Set Filter
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino Topology
namespace SAQG.Foundation.WessZumino

def su2RegularChartDomain (U : SmoothSU3 Space3) : Set Space3 := U.field ⁻¹' su2StereoOpen

noncomputable def su2RegularChartMap (U : SmoothSU3 Space3) : Space3 → Space3 :=
  su2Stereo ∘ U.field

theorem su2RegularChartDomain_open (U : SmoothSU3 Space3) : IsOpen (su2RegularChartDomain U) :=
  su2StereoOpen_isOpen.preimage U.smooth.continuous

theorem su2RegularChartMap_smooth (U : SmoothSU3 Space3) :
    ContDiffOn ℝ 2 (su2RegularChartMap U) (su2RegularChartDomain U) :=
  (su2Stereo_contDiffOn 2).comp U.smooth.contDiffOn (fun _ hx => hx)

theorem su2RegularChartMap_northOn (U : SmoothSU3 Space3) (x : Space3)
    (hx : x ∈ su2RegularChartDomain U) (hN : su3LastColumn (U.field x) = su3North) :
    su2StereoInv (su2RegularChartMap U x) = U.field x :=
  su2StereoInv_stereo _ (U.unitary_det x) hN hx

theorem wzActualSU2Family_commonFiniteRegularFiber {ι : Type*} [Finite ι]
    (U : ι → SmoothSU3 Space3) (hN : ∀ a x, x ∈ wzClosedSimplex3 →
      su3LastColumn ((U a).field x) = su3North)
    (O : Set Space3) (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ y ∈ O, ∀ a,
      ({x ∈ wzClosedSimplex3 | (U a).field x = su2StereoInv y} : Set Space3).Finite ∧
      (∀ x ∈ wzClosedSimplex3, (U a).field x = su2StereoInv y →
        x ∈ wzOpenSimplex3 ∧ (fderiv ℝ (su2RegularChartMap (U a)) x).det ≠ 0) ∧
      (∀ x ∈ wzClosedSimplex3, (x ∈ su2RegularChartDomain (U a) ∧
        su2RegularChartMap (U a) x = y) ↔ (U a).field x = su2StereoInv y) := by
  obtain ⟨y,hy,hreg⟩ := wzCommonRegularValueOn
    (fun a => su2RegularChartMap (U a)) (fun a => su2RegularChartDomain (U a))
    (fun a => su2RegularChartDomain_open (U a))
    (fun a => (su2RegularChartMap_smooth (U a)).differentiableOn (by decide)) O hO hne
  refine ⟨y,hy,?_⟩
  intro a
  let f := su2RegularChartMap (U a)
  let K : Set Space3 := {x ∈ wzClosedSimplex3 | (U a).field x = su2StereoInv y}
  have hK : IsCompact K := wzClosedSimplex3_isCompact.inter_right
    (isClosed_eq (U a).smooth.continuous continuous_const)
  have hD (x : Space3) (hx : (U a).field x = su2StereoInv y) :
      x ∈ su2RegularChartDomain (U a) := by
    change (U a).field x ∈ su2StereoOpen
    rw [hx]
    exact su2Stereo_mem_open_of_inv y
  have hfy (x : Space3) (hx : (U a).field x = su2StereoInv y) : f x = y := by
    change su2Stereo ((U a).field x) = y
    rw [hx,su2Stereo_inv]
  have hR (x : Space3) (hx : x ∈ wzClosedSimplex3)
      (he : (U a).field x = su2StereoInv y) :
      x ∈ wzOpenSimplex3 ∧ (fderiv ℝ f x).det ≠ 0 :=
    hreg a x hx (hD x he) (hfy x he)
  have hKf : K.Finite := wzRegularFiber_finite_of_compact f K hK y (fun x hx => hfy x hx.2)
    (fun x hx => ⟨((su2RegularChartMap_smooth (U a)).contDiffAt
      ((su2RegularChartDomain_open (U a)).mem_nhds (hD x hx.2))).of_le (by decide),
        (hR x hx.1 hx.2).2⟩)
  refine ⟨hKf,hR,?_⟩
  intro x hx
  constructor
  · rintro ⟨hd,he⟩
    have hE := su2RegularChartMap_northOn (U a) x hd (hN a x hx)
    rwa [he,eq_comm] at hE
  · exact fun he => ⟨hD x he,hfy x he⟩

end SAQG.Foundation.WessZumino
