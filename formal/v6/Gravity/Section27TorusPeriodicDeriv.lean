import Gravity.Section27TorusFourierCoeff
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Euclidean smooth lattice-periodic data and its literal quotient:
differentiate the actual lifted profile, then use the exact normalized
Fourier coefficient bridge in the chosen spatial coordinate. -/
namespace SAQG.Gravity.Section27Fourier
open MeasureTheory Set Filter Function Complex
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 1500000

def lattice (k : Wave) : Plane := fun i => (k i : ℝ)

def LatticePeriodic {E : Type*} (f : Plane → E) : Prop :=
  ∀ (k : Wave) (x : Plane), f (x+lattice k)=f x

def representative (z : Torus) : Plane := fun i => (AddCircle.equivIoc (1:ℝ) 0 (z i)).val

@[simp] theorem wrap_representative (z : Torus) : wrap (representative z)=z := by
  funext i
  exact AddCircle.coe_equivIoc

theorem wrap_surjective : Surjective wrap :=
  fun z => ⟨representative z, wrap_representative z⟩

theorem wrap_quotient : IsOpenQuotientMap wrap := by
  change IsOpenQuotientMap (Pi.map fun _ : Fin 2 => ((↑) : ℝ → UnitAddCircle))
  exact IsOpenQuotientMap.piMap (fun _ =>
    (QuotientAddGroup.isOpenQuotientMap_mk (N:=AddSubgroup.zmultiples (1:ℝ))))

theorem wrap_fiber_lattice {x y : Plane} (H : wrap x = wrap y) :
    ∃ k : Wave, x=y+lattice k := by
  have E (i : Fin 2) : ∃ k : ℤ, k • (1:ℝ)=x i-y i := by
    apply AddCircle.coe_eq_zero_iff (1:ℝ) |>.1
    rw [AddCircle.coe_sub]
    exact sub_eq_zero.2 (congrFun H i)
  choose k hk using E
  refine ⟨k,funext fun i=>?_⟩
  change x i=y i+(k i:ℝ)
  have L : (k i:ℝ)=x i-y i := by
    simpa only [zsmul_eq_mul,mul_one] using hk i
  linarith only [L]

theorem wrap_add_lattice (x : Plane) (k : Wave) : wrap (x+lattice k)=wrap x := by
  funext i
  change (((x i)+(k i:ℝ) : ℝ) : UnitAddCircle) = (x i : UnitAddCircle)
  rw [AddCircle.coe_add]
  have H : ((k i:ℝ) : UnitAddCircle)=0 :=
    (AddCircle.coe_eq_zero_iff (1:ℝ)).2 ⟨k i, by simp [zsmul_eq_mul]⟩
  rw [H,add_zero]

def descend {E : Type*} (F : Plane → E) (z : Torus) : E := F (representative z)

theorem descend_wrap {E : Type*} (F : Plane → E) (P : LatticePeriodic F) (x : Plane) :
    descend F (wrap x) = F x := by
  obtain ⟨k,K⟩ := wrap_fiber_lattice (wrap_representative (wrap x))
  unfold descend
  rw [K,P]

theorem continuous_descend {E : Type*} [TopologicalSpace E] (F : Plane → E)
    (P : LatticePeriodic F) (H : Continuous F) : Continuous (descend F) := by
  apply (wrap_quotient.continuous_comp_iff).1
  have E : descend F ∘ wrap = F := funext (descend_wrap F P)
  rwa [E]

/-- Both coordinate periods imply the full lattice equality used for
genuine quotient continuity; no extra Fourier regularity assumption. -/
theorem latticePeriodic_of_axes {E : Type*} (F : Plane → E)
    (P : ∀ i : Fin 2, Periodic F (Pi.single i 1)) : LatticePeriodic F := by
  intro k x
  have E : lattice k=(k 0) • (Pi.single (0:Fin 2) (1:ℝ)) +
      (k 1) • (Pi.single (1:Fin 2) (1:ℝ)) := by
    funext i
    fin_cases i <;> simp [lattice,zsmul_eq_mul]
  rw [E]
  exact ((P 0).zsmul (k 0) |>.add_period ((P 1).zsmul (k 1))) x

def axisPartial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Plane → E) (i : Fin 2) (x : Plane) : E := fderiv ℝ F x (Pi.single i 1)

theorem axisPartial_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Plane → E) (P : LatticePeriodic F) (i : Fin 2) :
    LatticePeriodic (axisPartial F i) := by
  intro k x
  have Eq : (fun y=>F (y+lattice k))=F := funext (P k)
  have R := fderiv_comp_add_right (f:=F) (𝕜:=ℝ) (x:=x) (lattice k)
  rw [Eq] at R
  exact congrArg (fun L : Plane →L[ℝ] E => L (Pi.single i 1)) R.symm

theorem axisPartial_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Plane → E) (H : ContDiff ℝ ∞ F) (i : Fin 2) :
    ContDiff ℝ ∞ (axisPartial F i) :=
  (H.fderiv_right (by simp : (∞ : ℕ∞ω)+1≤∞)).clm_apply contDiff_const

theorem axisPartial_slice_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Plane → E) (H : Differentiable ℝ F) (i : Fin 2) (x : Plane) (t : ℝ) :
    HasDerivAt (fun u => F (Function.update x i u)) (axisPartial F i (Function.update x i t)) t :=
  (H (Function.update x i t)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_update x i t)

private theorem wrap_update (x : Plane) (i : Fin 2) (t : ℝ) :
    wrap (Function.update x i t) = Function.update (wrap x) i (t : UnitAddCircle) := by
  funext j
  by_cases H : j=i <;> simp [wrap,H]

/-- The actual Eulerian partial of a smooth periodic lift has the
usual Fourier multiplier in precisely its normalized coordinate. -/
theorem torusCoeff_axisPartial (F : Plane → ℂ) (P : LatticePeriodic F)
    (H : ContDiff ℝ ∞ F) (i : Fin 2) (n : Wave) :
    UnitAddTorus.mFourierCoeff (descend (axisPartial F i)) n =
       waveRate (n i) * UnitAddTorus.mFourierCoeff (descend F) n := by
  let f := descend F
  let g := descend (axisPartial F i)
  have P' := axisPartial_periodic F P i
  have H' := axisPartial_smooth F H i
  have Cf : Continuous f := continuous_descend F P H.continuous
  have Cg : Continuous g := continuous_descend (axisPartial F i) P' H'.continuous
  have slice (z : Torus) (t : ℝ) :
      HasDerivAt (fun u : ℝ => f (Function.update z i (u : UnitAddCircle)))
        (g (Function.update z i (t : UnitAddCircle))) t := by
    let x := representative z
    have E (u : ℝ) : wrap (Function.update x i u)=Function.update z i (u : UnitAddCircle) := by
      rw [wrap_update,wrap_representative]
    have Vf : (fun u : ℝ=>f (Function.update z i (u : UnitAddCircle))) =
        fun u => F (Function.update x i u) := by
      funext u
      rw [←E u]
      exact descend_wrap F P _
    have Vg : g (Function.update z i (t : UnitAddCircle))=axisPartial F i (Function.update x i t) := by
      rw [←E t]
      exact descend_wrap _ P' _
    rw [Vf,Vg]
    exact axisPartial_slice_hasDerivAt F (H.differentiable (by simp)) i x t
  have U (z : Torus) :
      AddCircle.fourierCoeff (fun t => g (Function.update z i t)) (n i) =
        waveRate (n i) * AddCircle.fourierCoeff (fun t => f (Function.update z i t)) (n i) := by
    apply circle_coeff_derivative _ _ (Cf.comp _) (Cg.comp _) (slice z)
    all_goals
      apply continuous_pi
      intro j
      by_cases E : j=i
      · subst j
        simp only [Function.update_self]
        exact continuous_id
      · simpa only [Function.update_of_ne E] using
          (continuous_const : Continuous fun _ : UnitAddCircle=>z j)
  change UnitAddTorus.mFourierCoeff g n = waveRate (n i)*UnitAddTorus.mFourierCoeff f n
  fin_cases i
  · rw [torusCoeff_fubini_zero g Cg,torusCoeff_fubini_zero f Cf,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    have E (t : UnitAddCircle) : Function.update (![0,y]:Torus) 0 t = ![t,y] := by
      funext j
      fin_cases j <;> simp
    have J := U ![0,y]
    change AddCircle.fourierCoeff (fun t=>g (Function.update (![0,y]:Torus) 0 t)) (n 0) =
      waveRate (n 0)*AddCircle.fourierCoeff (fun t=>f (Function.update (![0,y]:Torus) 0 t)) (n 0) at J
    simp_rw [E] at J
    change AddCircle.fourier (-(n 1)) y * AddCircle.fourierCoeff (fun t=>g ![t,y]) (n 0) =
      waveRate (n 0)*(AddCircle.fourier (-(n 1)) y * AddCircle.fourierCoeff (fun t=>f ![t,y]) (n 0))
    rw [J]
    ring
  · rw [torusCoeff_fubini_one g Cg,torusCoeff_fubini_one f Cf,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    have E (t : UnitAddCircle) : Function.update (![x,0]:Torus) 1 t = ![x,t] := by
      funext j
      fin_cases j <;> simp
    have J := U ![x,0]
    change AddCircle.fourierCoeff (fun t=>g (Function.update (![x,0]:Torus) 1 t)) (n 1) =
      waveRate (n 1)*AddCircle.fourierCoeff (fun t=>f (Function.update (![x,0]:Torus) 1 t)) (n 1) at J
    simp_rw [E] at J
    change AddCircle.fourier (-(n 0)) x * AddCircle.fourierCoeff (fun t=>g ![x,t]) (n 1) =
      waveRate (n 1)*(AddCircle.fourier (-(n 0)) x * AddCircle.fourierCoeff (fun t=>f ![x,t]) (n 1))
    rw [J]
    ring

#print axioms wrap_quotient
#print axioms wrap_fiber_lattice
#print axioms continuous_descend
#print axioms latticePeriodic_of_axes
#print axioms axisPartial_periodic
#print axioms axisPartial_smooth
#print axioms axisPartial_slice_hasDerivAt
#print axioms torusCoeff_axisPartial

end
end SAQG.Gravity.Section27Fourier
