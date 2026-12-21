import Gravity.FlatStarTransport
import Gravity.GeodesicScaleJetCommute

/-! Transfer of the verified flat affine cancellation to all variation jets
of a faithful intrinsic angle function on the chosen registered shape
branch. This is a local scaling statement, not the global finite-sum bound. -/
namespace SAQG.Sections.Gravity.FlatDevelopedJet
open Set Filter GeodesicRescaled GeodesicScaleTaylor AffineStar
open scoped Topology ContDiff
noncomputable section

abbrev RegisteredLengths := StarEdge → ℝ

def actualRegisteredDefect (U : ℝ → UniformChart (ℝ × StarEdge) Coord)
    (D : ℝ → RegisteredLengths → ℝ) (z : ℝ × ℝ) : ℝ :=
  D z.2 (registeredActualLengths (U z.2) z.1)

/-- The zero constant and affine coefficients of every variation slice are
deduced from exact developed holonomy and matched geodesic data. Smoothness
of the intrinsic angle operation on the selected nonsingular branch remains
an ordinary geometric input, separate from any small-defect conclusion. -/
theorem registered_defect_variation_jets (U : ℝ → UniformChart (ℝ × StarEdge) Coord)
    (B : ℝ → LinearStrain) (D : ℝ → RegisteredLengths → ℝ)
    (D' : ℝ → RegisteredLengths →L[ℝ] ℝ)
    (hD : ∀ t, HasFDerivAt (D t) (D' t) (registeredMovedLengths (B t) 0))
    (hreg : ∀ t, RegistersDevelopedAngle (B t) (D t))
    (hfirst : ∀ t, registeredActualLengths (U t) 0 = registeredMovedLengths (B t) 0 ∧
      HasDerivAt (registeredActualLengths (U t)) (registeredAffineJet (B t)) 0 ∧
      HasDerivAt (registeredMovedLengths (B t)) (registeredAffineJet (B t)) 0)
    (hLength : ContDiff ℝ 5 (fun z : ℝ × ℝ => registeredActualLengths (U z.2) z.1))
    (hAngle : ContDiff ℝ 5 (Function.uncurry D))
    (A T : ℝ) (hA : 0≤A) (j : ℕ) (hj : j≤3) :
    ∃ C : ℝ, 0≤C ∧ ∀ a∈Icc (-A) A, ∀ t∈Icc (-T) T,
      |iteratedDeriv j (fun u => actualRegisteredDefect U D (a,u)) t| ≤ C*a^2/2 := by
  have hC : ContDiff ℝ 5 (actualRegisteredDefect U D) :=
    hAngle.comp (contDiff_snd.prodMk hLength)
  have h0 : (fun t => actualRegisteredDefect U D (0,t)) = fun _ => 0 := by
    funext t
    unfold actualRegisteredDefect
    rw [(hfirst t).1]
    exact mem_of_mem_nhds (developed_angle_zero (B t) (D t) (hreg t))
  have h1 : (fun t => deriv (fun a => actualRegisteredDefect U D (a,t)) 0) = fun _ => 0 := by
    funext t
    exact (affine_annihilation_of_registered_first_jet (U t) (B t) (D t) (D' t)
      (hD t) (hreg t) (hfirst t)).2.deriv
  obtain ⟨C,hC₀,hb⟩ := compact_affine_scale_Taylor (actualRegisteredDefect U D) hC A T hA j hj
  simp only [h0,h1] at hb
  have hzero (t : ℝ) : iteratedDeriv j (fun _ : ℝ => (0:ℝ)) t=0 := by
    cases j with
    | zero => simp [iteratedDeriv_zero]
    | succ n => simp [iteratedDeriv_succ,iteratedDeriv_const]
  exact ⟨C,hC₀, by simpa only [hzero,sub_zero,mul_zero] using hb⟩

end
end SAQG.Sections.Gravity.FlatDevelopedJet
