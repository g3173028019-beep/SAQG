import Dynamics.RingSeamLongMixture
import Dynamics.RingSeamLongJoin
import Dynamics.LowestLoadedChart
import Dynamics.RingTraceExposure
import Dynamics.RingSeamImages
import Dynamics.RingWeakQuartet

/-! Long-circle first winding for the original four loaded matrix
traces, on the physical visible support chart when the unshifted
least eigenmass is simple. The existing strictly increasing lowest
eigenvalue theorem supplies the actual positive-load corner gaps. -/
noncomputable section
open Set Filter MeasureTheory SAQG.Quantum
open SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedRayleigh
open scoped Topology
namespace SAQG.Full.Dynamics
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact source coefficient and relative remainder on the visible
support chart, with independently stated simple unshifted lowest
eigenvalue. Positivity of all measured weights and distinct basal
levels are the hypotheses of the established chart, not conclusions
about arbitrary additional dark modes. -/
theorem actual_visible_seam_long_first_image [Nonempty ι] (S : SpectralPort ι)
    (B : BaseFirstTwo S) (x a b δ : ℝ) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ)
    (hg : ∀ i, δ ≤ S.mass i^2) (hv : ∀ i, 0 < S.w i) (hd : Function.Injective (baseGap S))
    (hsimple : ∀ i, i ≠ firstIndex S x hx → (loadedPort S x hx).mass (firstIndex S x hx)
        < (loadedPort S x hx).mass i) :
    let P := loadedAxialHeat S x a b δ ha hb hδ hg
    let m := Real.sqrt ((loadedPort S x hx).mass (firstIndex S x hx))
    Tendsto (fun l => (seamMeanDensity P l-infiniteRingDensity P)/
      (-(m/(2*Real.pi*l))*windingKOrder 1 (m*l))) atTop (𝓝 1) := by
  intro P m
  let j₀ : SeamMassCorner×ι := ((false,false),firstIndex S x hx)
  let μ := seamCornerMass S x a b hx ha.le hb.le
  let c := fun j : SeamMassCorner×ι => seamCornerSign j.1
  have hp : 0 < μ j₀ := seamCornerMass_pos _ _ _ _ _ _ _ _
  have hs : c j₀ = 1 := by simp [c,j₀,seamCornerSign]
  have hm : μ j₀ = m := by simp [μ,j₀,m,seamCornerMass,seamCornerEigen,seamCornerLoad]
  have hd' : ∀ j, j ≠ j₀ → μ j₀ < μ j := by
    rintro ⟨p,i⟩ hn
    have hp' : seamCornerLoad x a b p = x ∨ x < seamCornerLoad x a b p := by
      rcases p with ⟨p,q⟩
      cases p <;> cases q
      · exact Or.inl (by simp [seamCornerLoad])
      · exact Or.inr (by simp [seamCornerLoad] <;> linarith)
      · exact Or.inr (by simp [seamCornerLoad] <;> linarith)
      · exact Or.inr (by simp [seamCornerLoad] <;> linarith)
    rcases hp' with he | hlt
    · have hp0 : p = (false,false) := by
        rcases p with ⟨p,q⟩
        cases p <;> cases q <;> simp [seamCornerLoad] at he ⊢ <;> linarith
      subst p
      have hi : i ≠ firstIndex S x hx := fun h => hn (by subst i; rfl)
      rw [hm]
      apply Real.sqrt_lt_sqrt ((loadedPort S x hx).positive (firstIndex S x hx)).le
      simpa [μ,m,seamCornerMass,seamCornerEigen,seamCornerLoad] using hsimple i hi
    · let x' := seamCornerLoad x a b p
      have hx' := seamCornerLoad_nonneg x a b hx ha.le hb.le p
      have hMono := LowestLoadedChart.lowest_strictMonoOn S B hv hd
      have he := hMono (show x ∈ Ici 0 from hx) (show x' ∈ Ici 0 from hx') hlt
      rw [lowest_eq S x hx,lowest_eq S x' hx'] at he
      have he' := he.trans_le (firstIndex_min S x' hx' i)
      rw [hm]
      exact Real.sqrt_lt_sqrt ((loadedPort S x hx).positive (firstIndex S x hx)).le he'
  have h := finiteSignedMassTrace_first_winding μ c j₀ hp hs hd'
  rw [hm] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with l hl
  rw [original_seam_long_excess_raw_corner_sum S x a b δ l hx ha hb hδ hg hl]
  rfl

theorem actual_single_visible_seam_long_first_image [Unique ι] (S : SpectralPort ι)
    (x a b : ℝ) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) :
    let P := singleAxialLoadedHeat S x a b ha hb
    let m := singleLoadedBaseMass S x
    Tendsto (fun l => (seamMeanDensity P l-infiniteRingDensity P)/
      (-(m/(2*Real.pi*l))*windingKOrder 1 (m*l))) atTop (𝓝 1) := by
  intro P m
  let j₀ : SeamMassCorner×ι := ((false,false),default)
  let μ := seamCornerMass S x a b hx ha.le hb.le
  let c := fun j : SeamMassCorner×ι => seamCornerSign j.1
  have hp : 0 < μ j₀ := seamCornerMass_pos _ _ _ _ _ _ _ _
  have hs : c j₀ = 1 := by simp [c,j₀,seamCornerSign]
  have hM (p : SeamMassCorner) : μ (p,default) =
      Real.sqrt (S.mass (default:ι)^2+seamCornerLoad x a b p) := by
    exact congrArg Real.sqrt (singleLoadedEigenSq S _ (seamCornerLoad_nonneg x a b hx ha.le hb.le p))
  have hm : μ j₀ = m := by simp [j₀,hM,m,seamCornerLoad,singleLoadedBaseMass]
  have hd' : ∀ j, j ≠ j₀ → μ j₀ < μ j := by
    rintro ⟨p,i⟩ hn
    have hi : i=default := Subsingleton.elim _ _
    subst i
    rw [hm,hM]
    apply Real.sqrt_lt_sqrt (add_nonneg (sq_nonneg _) hx)
    rcases p with ⟨p,q⟩
    cases p <;> cases q <;> (simp [j₀,seamCornerLoad] at hn ⊢ <;> linarith)
  have h := finiteSignedMassTrace_first_winding μ c j₀ hp hs hd'
  rw [hm] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with l hl
  have hn (i : ι) : S.mass (default:ι)^2 ≤ S.mass i^2 := by
    have hi : i=default := Subsingleton.elim _ _
    rw [hi]
  have hm2 : 0 < S.mass (default:ι)^2 := pow_pos (S.positive _) 2
  have hp' : P = loadedAxialHeat S x a b (S.mass (default:ι)^2) ha hb hm2 hn := rfl
  rw [hp',original_seam_long_excess_raw_corner_sum S x a b _ l hx ha hb hm2 hn hl]
  rfl

#print axioms actual_visible_seam_long_first_image
#print axioms actual_single_visible_seam_long_first_image
end SAQG.Full.Dynamics
