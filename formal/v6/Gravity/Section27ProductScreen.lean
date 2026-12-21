import Gravity.Section27PulseLink
import Gravity.Section27SmoothGeometry
import Gravity.Section27Specimen
import Gravity.Section27ConcreteProfile
import Gravity.Section27GaugeUniqueness

/-! Public §27 assembly, long manuscript 7471–7564.
This keeps the source's actual local warping, true finite-atlas
integration, four-copy material core and genuine connected rectangle
specimen in one import. Catalogue of still external global results
belongs in the source-scope ledger, not as new Lean axioms. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory
namespace SAQG.Full.Gravity.ProductScreen

theorem actual_smooth_quiet_screen_full_local_pulse (D : Fields) (F : ℝ)
    (ρ P : Point→ℝ) (p : Point)
    (quiet : ρ p=2*F*quietGaussian D p)
    (hdet : 0<detScreen D p)
    (hJoint : ∀ i j, ContDiff ℝ 2 (fun x=>D.h x i j))
    (hiJoint : ∀ i j, ContDiff ℝ 1 (fun x=>D.hi x i j)) :
    (∀ i j, fieldEquation D F ρ P p i j) ↔
      -4*F*D.A p.u*accel D p-F*screenLaplacian D p=P p := by
  have intrinsic (i j : SIndices) :
      screenRicci D p i j=quietGaussian D p*D.h p.xy i j := by
    have e := actual_screen_einstein_from_genuine_smooth_chart D p hdet hJoint hiJoint i j
    rw [einstein,actual_ricci_screen_block,actual_scalar_curvature] at e
    have hm : metric D p (liftIndex i) (liftIndex j)=
        (D.A p.u)^2*D.h p.xy i j := by
      fin_cases i <;> fin_cases j <;> simp [metric,liftIndex,screenIndex,Fin.ext_iff]
    rw [hm] at e
    have hA : (D.A p.u)^2*invSquare (D.A p.u)=1 :=
      mul_inv_cancel₀ (pow_ne_zero _ (D.A_pos p.u).ne')
    calc
      _ = (1/2:ℝ)*(D.A p.u)^2*D.h p.xy i j*
        (invSquare (D.A p.u)*quietScalar D p) := by
          have h := sub_eq_zero.mp e
          convert h using 1 <;> ring
      _ = _ := by
        unfold quietGaussian
        linear_combination (quietScalar D p*D.h p.xy i j/2)*hA
  exact actual_complete_local_tensor_reduction D F ρ P p quiet intrinsic

/-- The literal two compact-screen equations, not an assumed zero
Laplacian mean: the area integral is represented by genuine coordinate
densities, and the actual oriented faces cancel after sewing. -/
theorem original_finitely_sewn_smooth_product_screen_equivalence
    {X I : Type} [MeasurableSpace X] [Fintype I] (μ : Measure X) [IsFiniteMeasure μ]
    (hμ : 0<quietArea μ) (D : X→Fields) (p : X→Point)
    (A : ℝ→ℝ) (u F : ℝ) (ρ P : X→Point→ℝ)
    (commonA : ∀ x, (D x).A=A) (commonU : ∀ x, (p x).u=u)
    (quiet : ∀ x, ρ x (p x)=2*F*quietGaussian (D x) (p x))
    (hdet : ∀ x, 0<detScreen (D x) (p x))
    (hJoint : ∀ x i j, ContDiff ℝ 2 (fun z=>(D x).h z i j))
    (hiJoint : ∀ x i j, ContDiff ℝ 1 (fun z=>(D x).hi z i j))
    (hLap : Integrable (fun x=>screenLaplacian (D x) (p x)) μ)
    (B : I→FluxBox) (C : I→Fields) (pts : I→ℝ→ℝ→Point)
    (htile : ∀ i x y, 0<detScreen (C i) (pts i x y))
    (hTileHeight : ∀ i x y, ContDiff ℝ 2 ((C i).H (pts i x y).u))
    (hTileInv : ∀ i j k, ContDiff ℝ 1 (fun z=>(C i).hi z j k))
    (literal : ∀ i x y, (B i).Dx x y+(B i).Dy x y=
      s2 (fun j=>coordDeriv (fun q=>areaGradFlux (C i) q j) (pts i x y) (liftIndex j)))
    (representation : (∫ x,screenLaplacian (D x) (p x) ∂μ)=
      ∑ i, ∫ x in (B i).a..(B i).b, ∫ y in (B i).c..(B i).d,
        areaDensity (C i) (pts i x y)*screenLaplacian (C i) (pts i x y))
    (seam : (I×Fin 4) ≃ (I×Fin 4))
    (cancel : ∀ e : I×Fin 4,(B (seam e).1).face (seam e).2=-(B e.1).face e.2) :
    (∀ x i j, fieldEquation (D x) F (ρ x) (P x) (p x) i j) ↔
      (-4*F*A u*deriv (deriv A) u=quietMean μ (fun x=>P x (p x)) ∧
      ∀ x,-F*screenLaplacian (D x) (p x)=P x (p x)-quietMean μ (fun y=>P y (p y))) := by
  have hloc (i : I) (x y : ℝ) :=
    (actual_weighted_pulse_flux_from_genuine_smooth_chart (C i) (pts i x y)
      (htile i x y) (hTileHeight i x y) (hTileInv i)).trans (literal i x y).symm
  simp_rw [hloc] at representation
  constructor
  · intro law
    exact original_actual_finitely_sewn_closed_pulse μ hμ D p A u F ρ P commonA commonU quiet
      (fun x=>law x 0 0) hLap B representation seam cancel
  · rintro ⟨meanLaw, contrastLaw⟩ x
    apply (actual_smooth_quiet_screen_full_local_pulse (D x) F (ρ x) (P x) (p x)
      (quiet x) (hdet x) (hJoint x) (hiJoint x)).2
    simp only [commonA x,commonU x,accel]
    linarith only [meanLaw,contrastLaw x]

theorem explicit_actual_four_core_preparation :
    (∑ _i : Fin 4, ∫ ρ in (0:ℝ)..actualSmoothUnitCore.b,
      (∫ _φ in (0:ℝ)..(2*Real.pi),
        radialGaussian (coreRadius actualSmoothUnitCore.w (1/2)) ρ *
          coreRadius actualSmoothUnitCore.w (1/2) ρ))=4*Real.pi :=
  actual_four_resolved_unit_core_total (fun _ : Fin 4=>actualSmoothUnitCore)

#print axioms actual_smooth_quiet_screen_full_local_pulse
#print axioms original_finitely_sewn_smooth_product_screen_equivalence
#print axioms explicit_actual_four_core_preparation
end SAQG.Full.Gravity.ProductScreen
