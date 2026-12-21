import Gravity.MaterialNashTorusClassical
import Mathlib.MeasureTheory.Integral.Pi

/-! Exact normalized multidimensional Fourier derivative on the whole
auxiliary torus. This reuses §27's true one-dimensional endpoint
integration by parts, not its special two-dimensional Fubini. -/
noncomputable section
open Finset Function MeasureTheory UnitAddTorus Complex
open scoped BigOperators Topology ContDiff
namespace SAQG.Sections.Gravity.MaterialNash
set_option autoImplicit false
set_option maxHeartbeats 1700000

local instance nashFourierCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance nashFourierCircleProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ}
local notation "I" => Fin (d+1)
local notation "T" => Torus I
local notation "E" => Plane I
local notation "W" => Wave I

def torusRepresentative (z : T) : E :=
  fun i => (AddCircle.equivIoc (1:ℝ) 0 (z i)).val

@[simp] theorem torusWrap_torusRepresentative (z : T) :
    torusWrap (torusRepresentative z)=z :=
  funext (fun _ => AddCircle.coe_equivIoc)

def TorusPeriodic (F : E→ℂ) : Prop :=
  ∀ (k : W) (x : E), F (x+fun i=>(k i:ℝ))=F x

theorem actual_lift_periodic (f : C(T,ℂ)) : TorusPeriodic (torusLift f) := by
  intro k x
  unfold torusLift
  congr 1
  funext i
  change ((x i+(k i:ℝ) : ℝ) : UnitAddCircle)=(x i:UnitAddCircle)
  rw [AddCircle.coe_add,
    show ((k i:ℝ):UnitAddCircle)=0 from
      (AddCircle.coe_eq_zero_iff (1:ℝ)).2 ⟨k i,by simp [zsmul_eq_mul]⟩,
    add_zero]

private theorem wrap_lattice_fiber {x y : E} (H : torusWrap x=torusWrap y) :
    ∃ k : W, x=y+(fun i=>(k i:ℝ)) := by
  have E' (i : I) : ∃ k : ℤ,k • (1:ℝ)=x i-y i := by
    apply (AddCircle.coe_eq_zero_iff (1:ℝ)).1
    rw [AddCircle.coe_sub]
    exact sub_eq_zero.2 (congrFun H i)
  choose k hk using E'
  refine ⟨k,funext fun i=>?_⟩
  change x i=y i+(k i:ℝ)
  have L : (k i:ℝ)=x i-y i := by simpa only [zsmul_eq_mul,mul_one] using hk i
  linarith only [L]

def torusDescend (F : E→ℂ) (P : TorusPeriodic F) (H : Continuous F) : C(T,ℂ) where
  toFun z := F (torusRepresentative z)
  continuous_toFun := by
    have Q : IsOpenQuotientMap (torusWrap (ι:=I)) := by
      change IsOpenQuotientMap (Pi.map fun _ : I => ((↑) : ℝ→UnitAddCircle))
      exact IsOpenQuotientMap.piMap fun _ =>
        QuotientAddGroup.isOpenQuotientMap_mk (N:=AddSubgroup.zmultiples (1:ℝ))
    apply Q.continuous_comp_iff.1
    have A : (fun z=>F (torusRepresentative z)) ∘ torusWrap = F := by
      funext x
      obtain ⟨k,K⟩ := wrap_lattice_fiber (torusWrap_torusRepresentative (torusWrap x))
      change F (torusRepresentative (torusWrap x)) = F x
      rw [K,P]
    rwa [A]

theorem actual_torus_descend_lift (F : E→ℂ) (P : TorusPeriodic F) (H : Continuous F) :
    torusLift (torusDescend F P H)=F := by
  funext x
  obtain ⟨k,K⟩ := wrap_lattice_fiber (torusWrap_torusRepresentative (torusWrap x))
  change F (torusRepresentative (torusWrap x))=F x
  rw [K,P]

def torusPartial (F : E→ℂ) (i : I) (x : E) : ℂ :=
  fderiv ℝ F x (Pi.single i 1)

theorem torusPartial_periodic (F : E→ℂ) (P : TorusPeriodic F) (i : I) :
    TorusPeriodic (torusPartial F i) := by
  intro k x
  have Q : (fun y : E=>F (y+fun j=>(k j:ℝ)))=F := funext (P k)
  have R := fderiv_comp_add_right (f:=F) (𝕜:=ℝ) (x:=x) (fun j=>(k j:ℝ))
  rw [Q] at R
  exact congrArg (fun L : E→L[ℝ]ℂ=>L (Pi.single i 1)) R.symm

theorem torusPartial_smooth (F : E→ℂ) (H : ContDiff ℝ ∞ F) (i : I) :
    ContDiff ℝ ∞ (torusPartial F i) :=
  (H.fderiv_right (by simp : (∞ : ℕ∞ω)+1≤∞)).clm_apply contDiff_const

private theorem torusWrap_update (x : E) (i : I) (t : ℝ) :
    torusWrap (Function.update x i t)=Function.update (torusWrap x) i (t:UnitAddCircle) := by
  funext j
  by_cases J : j=i <;> simp [torusWrap,J]

def axisFubiniWeight (i : I) (n : W) (y : Fin d→UnitAddCircle) : ℂ :=
  ∏ j : Fin d, AddCircle.fourier (-(n (i.succAbove j))) (y j)

private theorem continuous_insert (i : I) :
    Continuous (fun p : UnitAddCircle × (Fin d→UnitAddCircle) => i.insertNth (α:=fun _ : I=>UnitAddCircle) p.1 p.2) := by
  apply continuous_pi
  refine (Fin.forall_iff_succAbove (P:= fun j =>
    Continuous (fun p : UnitAddCircle × (Fin d→UnitAddCircle) =>
      i.insertNth (α:=fun _ : I=>UnitAddCircle) p.1 p.2 j)) i).2 ?_
  constructor
  · simpa only [Fin.insertNth_apply_same] using
      (continuous_fst (X:=UnitAddCircle) (Y:=Fin d→UnitAddCircle))
  · intro k
    simp only [Fin.insertNth_apply_succAbove]
    change Continuous ((fun x : Fin d→UnitAddCircle => x k) ∘
      (Prod.snd : UnitAddCircle × (Fin d→UnitAddCircle) → (Fin d→UnitAddCircle)))
    exact (continuous_apply k).comp continuous_snd

theorem actual_torus_coeff_axis_fubini (f : C(T,ℂ)) (n : W) (i : I) :
    coeffLin n f =
      ∫ (y : Fin d→UnitAddCircle), axisFubiniWeight i n y*
        AddCircle.fourierCoeff (fun z=>f (i.insertNth (α:=fun _ : I=>UnitAddCircle) z y)) (n i) := by
  let M := fun p : UnitAddCircle × (Fin d→UnitAddCircle) => i.insertNth (α:=fun _ : I=>UnitAddCircle) p.1 p.2
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : I=>UnitAddCircle) i
  have PE : MeasurePreserving e (volume : Measure T)
      ((volume : Measure UnitAddCircle).prod (volume : Measure (Fin d→UnitAddCircle))) :=
    volume_preserving_piFinSuccAbove (fun _ : I=>UnitAddCircle) i
  let G := fun p : UnitAddCircle × (Fin d→UnitAddCircle) =>
    mFourier (-n) (M p) • f (M p)
  have GI : Integrable G ((volume : Measure UnitAddCircle).prod (volume : Measure (Fin d→UnitAddCircle))) := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact (((mFourier (-n)).continuous.comp (continuous_insert i)).smul
      (f.continuous.comp (continuous_insert i)))
  change (∫ t, mFourier (-n) t • f t) = _
  have AE : e.symm = M := by
    funext p
    rfl
  rw [← PE.symm.integral_comp' (fun t => mFourier (-n) t • f t),AE]
  change (∫ p, G p ∂((volume : Measure UnitAddCircle).prod (volume : Measure (Fin d→UnitAddCircle)))) = _
  rw [integral_prod_symm _ GI]
  apply integral_congr_ae
  filter_upwards with y
  have P (z : UnitAddCircle) :
      mFourier (-n) (i.insertNth (α:=fun _ : I=>UnitAddCircle) z y) =
        AddCircle.fourier (-(n i)) z * axisFubiniWeight i n y := by
    unfold mFourier axisFubiniWeight
    simp only [ContinuousMap.coe_mk,Pi.neg_apply]
    rw [i.prod_univ_succAbove]
    simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  change (∫ z : UnitAddCircle, mFourier (-n) (i.insertNth (α:=fun _ : I=>UnitAddCircle) z y) • f (i.insertNth (α:=fun _ : I=>UnitAddCircle) z y)) =
    axisFubiniWeight i n y * ∫ z : UnitAddCircle, AddCircle.fourier (-(n i)) z • f (i.insertNth (α:=fun _ : I=>UnitAddCircle) z y)
      ∂AddCircle.haarAddCircle
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [P,smul_eq_mul,smul_eq_mul]
  ring

/-- Exact partial derivative multiplier on the full torus with arbitrary
(nonempty) dimension. -/
theorem actual_torus_fourier_derivative (F : E→ℂ) (P : TorusPeriodic F)
    (H : ContDiff ℝ ∞ F) (n : W) (i : I) :
    coeffLin n (torusDescend (torusPartial F i) (torusPartial_periodic F P i)
      (torusPartial_smooth F H i).continuous) =
      SAQG.Gravity.Section27Fourier.waveRate (n i) * coeffLin n (torusDescend F P H.continuous) := by
  let f := torusDescend F P H.continuous
  let g := torusDescend (torusPartial F i) (torusPartial_periodic F P i)
    (torusPartial_smooth F H i).continuous
  change coeffLin n g = _ * coeffLin n f
  rw [actual_torus_coeff_axis_fubini g n i,actual_torus_coeff_axis_fubini f n i,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  have C : Continuous (fun z : UnitAddCircle => i.insertNth (α:=fun _ : I=>UnitAddCircle) z y) :=
    (continuous_insert i).comp (continuous_id.prodMk continuous_const)
  have G (t : ℝ) :
      HasDerivAt (fun z : ℝ => f (i.insertNth (α:=fun _ : I=>UnitAddCircle) (z:UnitAddCircle) y))
        (g (i.insertNth (α:=fun _ : I=>UnitAddCircle) (t:UnitAddCircle) y)) t := by
    let x := torusRepresentative (i.insertNth (α:=fun _ : I=>UnitAddCircle) (0:UnitAddCircle) y)
    have L (z : ℝ) : torusWrap (Function.update x i z)=i.insertNth (α:=fun _ : I=>UnitAddCircle) (z:UnitAddCircle) y := by
      rw [torusWrap_update,torusWrap_torusRepresentative]
      funext j
      refine ((Fin.forall_iff_succAbove (P:=fun j =>
        Function.update (i.insertNth (α:=fun _ : I=>UnitAddCircle) (0:UnitAddCircle) y) i (z:UnitAddCircle) j =
          i.insertNth (α:=fun _ : I=>UnitAddCircle) (z:UnitAddCircle) y j) i).2 ?_) j
      constructor
      · simp
      · intro k
        simp
    have X (z : ℝ) : f (i.insertNth (α:=fun _ : I=>UnitAddCircle) (z:UnitAddCircle) y)=F (Function.update x i z) := by
      rw [←L]
      exact congrFun (actual_torus_descend_lift F P H.continuous) _
    have Y : g (i.insertNth (α:=fun _ : I=>UnitAddCircle) (t:UnitAddCircle) y)=torusPartial F i (Function.update x i t) := by
      rw [←L]
      exact congrFun (actual_torus_descend_lift _ _ _) _
    rw [funext X,Y]
    exact ((H.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t (hasDerivAt_update x i t)
  rw [SAQG.Gravity.Section27Fourier.circle_coeff_derivative
    (fun z=>f (i.insertNth z y)) (fun z=>g (i.insertNth z y))
    (f.continuous.comp C) (g.continuous.comp C) G]
  ring

end SAQG.Sections.Gravity.MaterialNash

#print axioms SAQG.Sections.Gravity.MaterialNash.actual_torus_descend_lift
#print axioms SAQG.Sections.Gravity.MaterialNash.actual_torus_coeff_axis_fubini
#print axioms SAQG.Sections.Gravity.MaterialNash.actual_torus_fourier_derivative
