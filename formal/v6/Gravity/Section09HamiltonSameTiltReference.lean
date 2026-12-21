import Gravity.Section09HamiltonLiteralRingReference
import Mathlib.Topology.Instances.Real.Lemmas

/-! The original moving data before axial tilt retain their own five
strict margins on the actual compact ring. The sixth is read only at
nonzero tilt, not inverted or assumed at the zero-tilt reference. -/
open Set Filter
open scoped Topology ContDiff Matrix.Norms.Operator
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace SAQG.Sections.Gravity.MaterialGramConnection.Moving9.Site
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Quantum.MaterialExtrinsic (skewTraceless)
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The five non-axial denominators of the actual site. The axial
2-by-2 matrix may be singular here, in particular at zero tilt. -/
structure BeforeAxialTilt (L : Site H) (q : H) : Prop where
  gram : (L.gram q).det ≠ 0
  nine : (L.nine q).det ≠ 0
  cofactor : (L.C q).det ≠ 0
  decoder : (L.decoder q).det ≠ 0
  curl : L.curl q ≠ 0

theorem BeforeAxialTilt.persist {L : Site H} {q : H}
    (r : L.BeforeAxialTilt q) (h : L.Domain q) :
    ∀ᶠ x in 𝓝 q, L.BeforeAxialTilt x := by
  filter_upwards [h.smGram.det.continuousAt.eventually_ne r.gram,
    (h.smNine r.gram).det.continuousAt.eventually_ne r.nine,
    (h.smC r.gram r.nine).det.continuousAt.eventually_ne r.cofactor,
    h.smD.det.continuousAt.eventually_ne r.decoder,
    (h.smCurl r.gram r.nine r.cofactor).continuousAt.eventually_ne r.curl]
    with x a b c d e
  exact ⟨a,b,c,d,e⟩

/-- Freeze the fourth control and move only the actual spatial tilt.
With the physical directions held fixed in the same parameterized
site, keep its five existing margins on the whole compact circle
and use the independently read axial determinant, not its inverse. -/
theorem original_same_actual_site_regular_after_nonzero_tilt
    (L : Site H) (cut : ℝ × ℝ → H) {K : Set ℝ} (kC : IsCompact K)
    (hc : ∀ y ∈ K, ContinuousAt cut (0,y))
    (dom : ∀ y ∈ K, L.Domain (cut (0,y)))
    (base : ∀ y ∈ K, L.BeforeAxialTilt (cut (0,y)))
    (ε n : ℝ) (e0 : ε ≠ 0) (n0 : n ≠ 0)
    (axial : ∀ᶠ δ in 𝓝[≠] (0 : ℝ), ∀ y ∈ K,
      L.axial (cut (δ,y)) = -(ε * δ / n)) :
    ∀ᶠ δ in 𝓝[≠] (0 : ℝ), ∀ y ∈ K, L.Regular (cut (δ,y)) := by
  have near : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ y ∈ K, L.BeforeAxialTilt (cut (δ,y)) :=
    kC.eventually_forall_of_forall_eventually
      (fun y hy => (hc y hy).tendsto.eventually ((base y hy).persist (dom y hy)))
  have nz : ∀ᶠ δ in 𝓝[≠] (0 : ℝ), δ ≠ 0 := self_mem_nhdsWithin
  filter_upwards [near.filter_mono nhdsWithin_le_nhds, axial, nz] with δ p a d y hy
  let R := p y hy
  refine ⟨R.gram,R.nine,R.cofactor,R.decoder,R.curl,?_⟩
  rw [a y hy]
  exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero e0 d) n0)

theorem original_same_actual_site_arbitrarily_small_regular_tilt
    (L : Site H) (cut : ℝ × ℝ → H) {K : Set ℝ} (kC : IsCompact K)
    (hc : ∀ y ∈ K, ContinuousAt cut (0,y))
    (dom : ∀ y ∈ K, L.Domain (cut (0,y)))
    (base : ∀ y ∈ K, L.BeforeAxialTilt (cut (0,y)))
    (ε n : ℝ) (e0 : ε ≠ 0) (n0 : n ≠ 0)
    (axial : ∀ᶠ δ in 𝓝[≠] (0 : ℝ), ∀ y ∈ K,
      L.axial (cut (δ,y)) = -(ε * δ / n)) {r : ℝ} (r0 : 0 < r) :
    ∃ δ : ℝ, 0 < |δ| ∧ |δ| < r ∧ ∀ y ∈ K, L.Regular (cut (δ,y)) := by
  have near : ∀ᶠ δ : ℝ in 𝓝[≠] 0, |δ| < r :=
    (continuous_abs.continuousWithinAt.tendsto).eventually
      (gt_mem_nhds (by simpa using r0))
  have nz : ∀ᶠ δ in 𝓝[≠] (0 : ℝ), δ ≠ 0 := self_mem_nhdsWithin
  obtain ⟨δ,sm,ne,rr⟩ := (near.and (nz.and
    (original_same_actual_site_regular_after_nonzero_tilt L cut kC hc dom base ε n e0 n0 axial))).exists
  exact ⟨δ,abs_pos.mpr ne,sm,rr⟩

/-- The tilted ring enters the actual native Hamilton guard on one
compact collar of that same site. Both the field and carried probes
are the ones used for the margins, also in the collar readout. -/
theorem original_same_actual_tilted_ring_supplies_hamilton_collar
    [LocallyCompactSpace H]
    (L : Site H) (cut : ℝ × ℝ → H) {K : Set ℝ} (kC : IsCompact K)
    (hc : Continuous cut) {U : Set H} (uO : IsOpen U) (cut0 : ∀ y ∈ K, cut (0,y) ∈ U)
    (X : ContDiffOn ℝ ∞ L.X U) (R : ContDiffOn ℝ ∞ L.R U)
    (phys : ∀ q ∈ U, ∀ i, skewTraceless (L.R q i).2)
    (target : MapsTo L.X U (exactAnalyticReferenceTarget L.p))
    (mark : MapsTo (actualMovingMarkJet L.X (L.d 3)) U (exactAnalyticReferenceMark L.p))
    (base : ∀ y ∈ K, L.BeforeAxialTilt (cut (0,y)))
    (ε n : ℝ) (e0 : ε ≠ 0) (n0 : n ≠ 0)
    (axial : ∀ᶠ δ in 𝓝[≠] (0 : ℝ), ∀ y ∈ K,
      L.axial (cut (δ,y)) = -(ε * δ / n)) {r : ℝ} (r0 : 0 < r) :
    ∃ δ : ℝ, 0 < |δ| ∧ |δ| < r ∧
      ∃ O C : Set H, IsOpen O ∧ IsCompact C ∧
        (fun y => cut (δ,y)) '' K ⊆ interior C ∧ C ⊆ O ∧ O ⊆ U ∧ L.Valid O ∧
        MapsTo L.physicalFourthJet C
          (ringWholeProfileGuard L.p (exactAnalyticReferenceTarget L.p)
            (exactAnalyticReferenceTarget L.p) (exactAnalyticReferenceMark L.p)) := by
  have d (y : ℝ) (hy : y ∈ K) : L.Domain (cut (0,y)) := by
    let q := cut (0,y)
    have hq : q ∈ U := cut0 y hy
    have m : AnalyticAt ℝ (movingActualMark L.p) (actualMovingMarkJet L.X (L.d 3) q) :=
      mark hq
    exact ⟨(X q hq).contDiffAt (uO.mem_nhds hq),
      fun i => ((contDiffOn_pi.mp R i) q hq).contDiffAt (uO.mem_nhds hq),
      phys q hq, target hq, m.contDiffAt.of_le le_top⟩
  have u : ∀ᶠ δ : ℝ in 𝓝 0, ∀ y ∈ K, cut (δ,y) ∈ U :=
    kC.eventually_forall_of_forall_eventually (fun y hy =>
      (hc.continuousAt (x:=(0,y))).tendsto.eventually (uO.mem_nhds (cut0 y hy)))
  have near : ∀ᶠ δ : ℝ in 𝓝[≠] 0, |δ| < r :=
    (continuous_abs.continuousWithinAt.tendsto).eventually
      (gt_mem_nhds (by simpa using r0))
  have nz : ∀ᶠ δ in 𝓝[≠] (0 : ℝ), δ ≠ 0 := self_mem_nhdsWithin
  obtain ⟨δ,sm,ne,inside,rr⟩ := (near.and (nz.and ((u.filter_mono nhdsWithin_le_nhds).and
    (original_same_actual_site_regular_after_nonzero_tilt L cut kC
      (fun _ _=>hc.continuousAt) d base ε n e0 n0 axial)))).exists
  have ci : IsCompact ((fun y => cut (δ,y)) '' K) :=
    kC.image (hc.comp (continuous_const.prodMk continuous_id))
  have iU : (fun y => cut (δ,y)) '' K ⊆ U :=
    fun _ ⟨y,hy,ey⟩ => ey ▸ inside y hy
  refine ⟨δ,abs_pos.mpr ne,sm,?_⟩
  exact original_literal_ring_atoms_supply_same_reference_compact_collar L uO ci iU
    X R phys target mark (fun _ ⟨y,hy,ey⟩ => ey ▸ rr y hy)

#print axioms BeforeAxialTilt.persist
#print axioms original_same_actual_site_regular_after_nonzero_tilt
#print axioms original_same_actual_site_arbitrarily_small_regular_tilt
#print axioms original_same_actual_tilted_ring_supplies_hamilton_collar
end SAQG.Sections.Gravity.MaterialGramConnection.Moving9.Site

