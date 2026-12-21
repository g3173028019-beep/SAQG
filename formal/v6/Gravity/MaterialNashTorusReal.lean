import Gravity.MaterialNashTorusClassical

/-! The Fourier smoothing operation preserves the exact real-valued
subspace used for real metric and mark components. No real field is
replaced by unrelated real and imaginary modes. -/
noncomputable section
open Finset MeasureTheory UnitAddTorus
open scoped ComplexConjugate
namespace SAQG.Sections.Gravity.MaterialNash
set_option autoImplicit false
set_option linter.unusedSectionVars false

local instance nashRealCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance nashRealCircleProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem actual_torus_waveBall_symmetric (n : Wave ι) (N : ℕ) :
    (-n)∈waveBall N ↔ n∈waveBall N := by
  simp [mem_waveBall,waveOrder,Int.natAbs_neg]

theorem actual_torus_real_fourier_conjugacy (f : C(Torus ι,ℂ))
    (R : ∀ x, conj (f x)=f x) (n : Wave ι) :
    conj (coeffLin n f)=coeffLin (-n) f := by
  change conj (∫ z, mFourier (-n) z • f z) = ∫ z, mFourier (-(-n)) z • f z
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with z
  rw [smul_eq_mul,map_mul,← mFourier_neg,R,smul_eq_mul]

theorem actual_torus_cutoff_preserves_real (f : C(Torus ι,ℂ))
    (R : ∀ x, conj (f x)=f x) (N : ℕ) (x : Torus ι) :
    conj (torusSmoothCutoff N f x)=torusSmoothCutoff N f x := by
  let v : Wave ι→ℂ := fun n => coeffLin n f*mFourier n x
  have X : torusSmoothCutoff N f x = ∑ n∈(waveBall N : Finset (Wave ι)),v n := by
    unfold torusSmoothCutoff
    simp [v, smul_eq_mul]
  rw [X,map_sum]
  apply Finset.sum_equiv (Equiv.neg (Wave ι))
  · exact fun n => (actual_torus_waveBall_symmetric n N).symm
  · intro n _
    change conj (coeffLin n f * mFourier n x)=coeffLin (-n) f * mFourier (-n) x
    rw [map_mul,actual_torus_real_fourier_conjugacy f R,← mFourier_neg]

end SAQG.Sections.Gravity.MaterialNash

#print axioms SAQG.Sections.Gravity.MaterialNash.actual_torus_real_fourier_conjugacy
#print axioms SAQG.Sections.Gravity.MaterialNash.actual_torus_cutoff_preserves_real
