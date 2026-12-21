import Gravity.MaterialNashNewtonCutoffs
import Gravity.MaterialNashTorusReal

/-! Actual finite-channel torus additions and readbacks. Shift the base
grade to whatever low physical regularity is needed; the sharp contrast
between the two smoothing radii and the previous band is unchanged. -/
noncomputable section
open Finset Filter MeasureTheory UnitAddTorus
open scoped Topology BigOperators ContDiff
namespace SAQG.Sections.Gravity.MaterialNash
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1350000

abbrev TorusChannels (ι J : Type*) := J→C(Torus ι,ℂ)

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
local notation "Profiles" => TorusChannels ι J

def channelsRapid (v : Profiles) : Prop := ∀ j,TorusRapid (v j)
def channelGrade (base k : ℕ) (v : Profiles) : ℝ := ∑ j,torusGrade (base+k) (v j)
def channelProject (R : ℝ) (v : Profiles) : Profiles := fun j=>newtonProject R (v j)
def channelBand (R : ℝ) (v : Profiles) : Prop := ∀ j,NewtonBand R (v j)

theorem actual_torus_rapid_add_and_grade (f g : C(Torus ι,ℂ))
    (F : TorusRapid f) (G : TorusRapid g) :
    TorusRapid (f+g) ∧ ∀ k,torusGrade k (f+g)≤torusGrade k f+torusGrade k g := by
  have H (k : ℕ) (n : Wave ι) :
      torusGradeTerm k (f+g) n≤torusGradeTerm k f n+torusGradeTerm k g n := by
    unfold torusGradeTerm
    rw [map_add,←mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg (waveWeight_pos n).le _)
  have S (k : ℕ) : Summable (torusGradeTerm k (f+g)) :=
    ((F k).add (G k)).of_nonneg_of_le (torusGradeTerm_nonneg _ _) (H k)
  refine ⟨S,fun k=>?_⟩
  unfold torusGrade
  rw [←(F k).tsum_add (G k)]
  exact (S k).tsum_le_tsum (H k) ((F k).add (G k))

theorem actual_torus_rapid_zero : TorusRapid (0 : C(Torus ι,ℂ)) := by
  intro k
  change Summable (fun n : Wave ι=>torusGradeTerm k 0 n)
  simpa only [torusGradeTerm,map_zero,norm_zero,mul_zero] using
    (summable_zero : Summable (fun _ : Wave ι=>(0:ℝ)))

theorem actual_torus_rapid_neg_and_grade (f : C(Torus ι,ℂ)) (F : TorusRapid f) :
    TorusRapid (-f) ∧ ∀ k,torusGrade k (-f)=torusGrade k f := by
  have E (k : ℕ) (n : Wave ι) : torusGradeTerm k (-f) n=torusGradeTerm k f n := by
    unfold torusGradeTerm
    rw [map_neg,norm_neg]
  refine ⟨fun k=>?_,fun k=>tsum_congr (E k)⟩
  change Summable (fun n : Wave ι=>torusGradeTerm k (-f) n)
  simp_rw [E]
  exact F k

theorem original_channel_grade_add (base k : ℕ) (x y : Profiles)
    (X : channelsRapid x) (Y : channelsRapid y) :
    channelsRapid (x+y) ∧ channelGrade base k (x+y)≤channelGrade base k x+channelGrade base k y := by
  refine ⟨fun j=>(actual_torus_rapid_add_and_grade (x j) (y j) (X j) (Y j)).1,?_⟩
  unfold channelGrade
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _=>(actual_torus_rapid_add_and_grade (x j) (y j) (X j) (Y j)).2 _

theorem original_channel_grade_neg (base k : ℕ) (x : Profiles) (X : channelsRapid x) :
    channelsRapid (-x) ∧ channelGrade base k (-x)=channelGrade base k x := by
  refine ⟨fun j=>(actual_torus_rapid_neg_and_grade (x j) (X j)).1,?_⟩
  exact Finset.sum_congr rfl fun j _=>(actual_torus_rapid_neg_and_grade (x j) (X j)).2 _

theorem original_channel_grade_nonneg (base k : ℕ) (x : Profiles) : 0≤channelGrade base k x :=
  Finset.sum_nonneg fun _ _=>tsum_nonneg (torusGradeTerm_nonneg _ _)

theorem original_channel_grade_zero (base k : ℕ) : channelGrade base k (0 : Profiles)=0 := by
  simp [channelGrade,torusGrade,torusGradeTerm]

theorem original_channel_project_preserves_rapid (R : ℝ) (x : Profiles) (X : channelsRapid x) :
    channelsRapid (channelProject R x) :=
  fun j=>torus_cutoff_preserves_rapid _ _ (X j)

theorem original_channel_project_gain (R : ℝ) (H : 1≤R) (x : Profiles) (X : channelsRapid x)
    (base k d : ℕ) : channelGrade base (k+d) (channelProject R x)≤R^d*channelGrade base k x := by
  unfold channelGrade
  rw [Finset.mul_sum,←Nat.add_assoc]
  exact Finset.sum_le_sum fun j _=>original_newton_project_gain R H (x j) (X j) (base+k) d

theorem original_channel_project_tail (R : ℝ) (H : 1≤R) (x : Profiles) (X : channelsRapid x)
    (base k d : ℕ) : channelGrade base k (x-channelProject R x)≤channelGrade base (k+d) x/R^d := by
  unfold channelGrade
  rw [Finset.sum_div,←Nat.add_assoc]
  exact Finset.sum_le_sum fun j _=>original_newton_project_tail R H (x j) (X j) (base+k) d

theorem original_channel_project_real (R : ℝ) (x : Profiles)
    (H : ∀ j z,star (x j z)=x j z) :
    ∀ j z,star (channelProject R x j z)=channelProject R x j z :=
  fun j z=>actual_torus_cutoff_preserves_real (x j) (H j) _ z

theorem original_channel_previous_band_high (R : ℝ) (H : 1≤R) (x : Profiles) (X : channelsRapid x)
    (B : channelBand R x) (base k : ℕ) :
    channelGrade base k x≤R^k*channelGrade base 0 x := by
  unfold channelGrade
  rw [Nat.add_zero,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _=>original_newton_band_high_from_low R H (x j) (X j) (B j) base k

theorem original_channel_project_sum_band (S : ℕ→ℝ) (H : ∀ j,1≤S j)
    (M : Monotone S) (v : ℕ→Profiles) (k : ℕ) :
    channelBand (S k) (∑ j∈range (k+1),channelProject (S j) (v j)) := by
  intro i
  simpa only [Finset.sum_apply,channelProject] using original_newton_partial_sum_in_previous_band S H M
    (fun j=>v j i) k

theorem original_channel_grade_controls_each (base k : ℕ) (v : Profiles) (i : J) :
    torusGrade (base+k) (v i)≤channelGrade base k v :=
  single_le_sum (fun _ _=>tsum_nonneg (torusGradeTerm_nonneg _ _)) (mem_univ i)

/-- All finite components of one actual sum attain a joint grade limit.
The base grade is arbitrary provided low absolute convergence is ensured. -/
theorem original_channel_newton_completion (base : ℕ) (v : ℕ→Profiles)
    (V : ∀ n,channelsRapid (v n)) (Q : ∀ k,Summable (fun n=>channelGrade base k (v n))) :
    let f : Profiles := fun i=>∑' n,v n i
    channelsRapid f ∧ (∀ i,ContDiff ℝ ∞ (torusLift (f i))) ∧
    ∀ k,Tendsto (fun n=>channelGrade base k (f-∑ j∈range n,v j)) atTop (𝓝 0) := by
  intro f
  have S (i : J) (k : ℕ) : Summable (fun n=>torusGrade k (v n i)) := by
    exact (Q k).of_nonneg_of_le (fun n=>tsum_nonneg (torusGradeTerm_nonneg _ _))
      (fun n=>(torus_grade_mono k (base+k) (by omega) (v n i) (V n i)).trans
        (original_channel_grade_controls_each base k (v n) i))
  have H (i : J) := actual_torus_newton_series_completes (fun n=>v n i) (fun n=>V n i) (S i)
  refine ⟨fun i=>(H i).1,fun i=>(H i).2.1,?_⟩
  intro k
  unfold channelGrade
  simp only [Pi.sub_apply,Finset.sum_apply]
  have J := tendsto_finsetSum (f:=fun i n=>torusGrade (base+k) (f i-∑ j∈range n,v j i))
    (a:=fun _=>0) Finset.univ (fun i _=>(H i).2.2.2 (base+k))
  simpa only [Finset.sum_const_zero] using J

#print axioms original_channel_project_gain
#print axioms original_channel_project_tail
#print axioms original_channel_project_real
#print axioms original_channel_previous_band_high
#print axioms original_channel_grade_add
#print axioms original_channel_newton_completion
end SAQG.Sections.Gravity.MaterialNash
