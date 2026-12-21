import Dynamics.DoubleArmGuide

/-! The measured fixed-normal-charge shared exchange, §22 lines
6167–6329. This is the physical single bilinear coupling with its
required local term, not the sum of two resolved external prompts. -/
noncomputable section
open Set Filter MeasureTheory SAQG.Full.Dynamics
namespace SAQG.Full.Dynamics.DoubleArm

/-- When the physical population is an integer, its repeated real
copies give exactly the extensive quiet term used in the manuscript. -/
theorem physical_copy_count_load (P : Support ℝ) (N copies : ℕ)
    (ν L X a b ħ Ω : ℝ) (hcopies : (copies:ℝ)=ν*spinJ N) :
    loadHamiltonian P N ν L X a b ħ Ω =
      Matrix.diagonal (fun i : Fin (N+1) => (copies:ℝ)*L*(splitWork P X a b (imbalance i)-guideWorkJ P X a b)
        +ħ*Ω*spinJ N) - (ħ*Ω) • spinOne N := by
  simp only [loadHamiltonian,quietPotential,hcopies]


def measuredNormalF (P : GuideSupport) (M X a b : ℝ) : ℝ :=
  M*guideWorkJ P X a b/(4*Real.pi)

def measuredMovingF (P : GuideSupport) (M X a b s : ℝ) : ℝ :=
  M*splitWork P X a b s/(4*Real.pi)

def sharedLocalReserve (P : GuideSupport) (M X a b s : ℝ) : ℝ :=
  measuredNormalF P M X a b-(1-s^2)*measuredMovingF P M X a b s

def measuredSharedArmKernel (P : GuideSupport) (M X a b s z : ℝ) : ℝ :=
  sharedLocalReserve P M X a b s*z+(1-s^2)/2*
    (pairKernelZ P M (X+X*s) a b z + pairKernelZ P M (X-X*s) a b z)

theorem shared_load_sides_nonnegative (X s : ℝ) (hX : 0≤X) (hs : |s|≤1) :
    0≤X+X*s ∧ 0≤X-X*s := by
  have hp := mul_le_mul_of_nonneg_left ((neg_le_abs s).trans hs) hX
  have hm := mul_le_mul_of_nonneg_left ((le_abs_self s).trans hs) hX
  constructor <;> linarith

theorem actual_shared_exchange_exact_normal_charge (P : GuideSupport) (M X a b d s : ℝ)
    (hM : 0<M) (hX : 0<X) (ha : 0<a) (hb : 0<b) (hd : 0<d) (hs : |s|≤1)
    (hg : ∀ i ∈ P.levels, d ≤ i.mass^2) :
    measuredNormalF P M X a b≤measuredMovingF P M X a b s ∧
    0≤sharedLocalReserve P M X a b s ∧
    (s≠0 → 0<sharedLocalReserve P M X a b s) ∧
    HasDerivWithinAt (measuredSharedArmKernel P M X a b s)
      (measuredNormalF P M X a b) (Ioi 0) 0 := by
  have hF : 0<M/(4*Real.pi) := by positivity
  have h := actual_split_guide_and_reserve P X a b d s hX ha hb hd hg hs
  have hJ : guideWorkJ P X a b≤splitWork P X a b s := by
    have h₀ := mul_nonneg h.1.le (sq_nonneg s)
    have H := le_trans h₀ h.2.1
    linarith
  have hL : sharedLocalReserve P M X a b s =
      M/(4*Real.pi)*(guideWorkJ P X a b-(1-s^2)*splitWork P X a b s) := by
    unfold sharedLocalReserve measuredNormalF measuredMovingF
    ring
  refine ⟨?_,?_,?_,?_⟩
  · unfold measuredNormalF measuredMovingF
    have H := mul_le_mul_of_nonneg_left hJ hF.le
    calc
      _ = M/(4*Real.pi)*guideWorkJ P X a b := by ring
      _ ≤ _ := H
      _ = _ := by ring
  · rw [hL]; exact mul_nonneg hF.le h.2.2.2.1
  · intro hs₀
    rw [hL]
    exact mul_pos hF (h.2.2.2.2 hs₀)
  · obtain ⟨hp,hm⟩ := shared_load_sides_nonnegative X s hX.le hs
    have H₁ := pair_calibration P M (X+X*s) a b d hp ha.le hb.le hd hg
    have H₂ := pair_calibration P M (X-X*s) a b d hm ha.le hb.le hd hg
    have hLoc := ((hasDerivAt_id (0:ℝ)).const_mul (sharedLocalReserve P M X a b s)).hasDerivWithinAt (s:=Ioi 0)
    have H := hLoc.add ((H₁.add H₂).const_mul ((1-s^2)/2))
    convert H using 1
    · funext z
      rfl
    · unfold sharedLocalReserve measuredMovingF splitWork
      ring

theorem actual_complete_separation_local (P : GuideSupport) (M X a b s z : ℝ)
    (hs : s^2=1) :
    measuredSharedArmKernel P M X a b s z=measuredNormalF P M X a b*z := by
  unfold measuredSharedArmKernel sharedLocalReserve
  simp [hs]

#print axioms actual_shared_exchange_exact_normal_charge
#print axioms actual_complete_separation_local
end SAQG.Full.Dynamics.DoubleArm
