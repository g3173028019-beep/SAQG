import Foundation.WessZuminoCompactLinePrimitive

/-! The actual compactly supported Euclidean 3-density Poincaré
construction by successive slices. The scalar input has total
three-coordinate integral zero and support in the box; the three
line primitives form its genuine compact divergence primitive. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Set MeasureTheory Filter
open scoped Interval Topology ContDiff
namespace SAQG.Foundation.WessZumino

abbrev WZCube3 := (ℝ × ℝ) × ℝ

noncomputable def wzCycleX : WZCube3 ≃L[ℝ] WZCube3 :=
  (show WZCube3 ≃ₗ[ℝ] WZCube3 from {
    toFun := fun p => ((p.1.2,p.2),p.1.1)
    invFun := fun p => ((p.2,p.1.1),p.1.2)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }).toContinuousLinearEquiv

noncomputable def wzCycleY : WZCube3 ≃L[ℝ] WZCube3 :=
  (show WZCube3 ≃ₗ[ℝ] WZCube3 from {
    toFun := fun p => ((p.1.1,p.2),p.1.2)
    invFun := fun p => ((p.1.1,p.2),p.1.2)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }).toContinuousLinearEquiv

theorem wzCompactCubeDensity_divergence (f : WZCube3 → ℝ) (φ : ℝ → ℝ)
    {n : ℕ∞} (hf : ContDiff ℝ n f) (hφ : ContDiff ℝ n φ)
    (a b : ℝ) (hab : a ≤ b)
    (hzero : ∀ q ∉ (Ioo a b ×ˢ Ioo a b) ×ˢ Ioo a b, f q = 0)
    (hφzero : ∀ t ∉ Ioo a b, φ t = 0) (hφint : (∫ t in a..b,φ t) = 1)
    (hMass : (∫ x in a..b, ∫ y in a..b, ∫ z in a..b,f ((x,y),z)) = 0) :
    ∃ VX VY VZ : WZCube3 → ℝ,
      (ContDiff ℝ n VX ∧ HasCompactSupport VX) ∧
      (ContDiff ℝ n VY ∧ HasCompactSupport VY) ∧
      (ContDiff ℝ n VZ ∧ HasCompactSupport VZ) ∧
      ∀ x y z, deriv (fun t => VX ((t,y),z)) x +
        deriv (fun t => VY ((x,t),z)) y +
        deriv (fun t => VZ ((x,y),t)) z = f ((x,y),z) := by
  let I := Ioo a b
  let K := Icc a b ×ˢ Icc a b
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hIK : I ×ˢ I ⊆ K := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hZF (q : WZCube3) (hq : q ∉ K ×ˢ I) : f q = 0 :=
    hzero q (fun h => hq ⟨hIK h.1,h.2⟩)
  let F := wzLineMass f a b
  let G := wzLineMass F a b
  have hF : ContDiff ℝ n F := wzLineMass_contDiff f hf a b hab
  have hG : ContDiff ℝ n G := wzLineMass_contDiff F hF a b hab
  have hFout (p : ℝ × ℝ) (hp : p ∉ I ×ˢ I) : F p = 0 :=
    wzLineMass_zero_outside f _ a b hzero p hp
  have hGout (p : ℝ) (hp : p ∉ I) : G p = 0 :=
    wzLineMass_zero_outside F I a b hFout p hp
  obtain ⟨VZ,hVZd,hVZc,hVZ⟩ := wzLineCorrected_compact_primitive f φ hf hφ
    K hK a b hab hZF hφzero hφint
  let fy (q : WZCube3) := F (q.1.1,q.2) * φ q.1.2
  have hfy : ContDiff ℝ n fy := (hF.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).mul
    (hφ.comp (contDiff_snd.comp contDiff_fst))
  have hfyOut (q : WZCube3) (hq : q ∉ K ×ˢ I) : fy q = 0 := by
    change F (q.1.1,q.2) * φ q.1.2 = 0
    by_cases hp : q.1.2 ∈ I
    · have hx : (q.1.1,q.2) ∉ I ×ˢ I := by
        intro h
        exact hq ⟨hIK ⟨h.1,hp⟩,h.2⟩
      rw [hFout _ hx,zero_mul]
    · rw [hφzero _ hp,mul_zero]
  obtain ⟨VY,hVYd,hVYc,hVY⟩ := wzLineCorrected_compact_primitive fy φ hfy hφ
    K hK a b hab hfyOut hφzero hφint
  have hMy (p : ℝ × ℝ) : wzLineMass fy a b p = G p.1 * φ p.2 := by
    change (∫ t in a..b, F (p.1,t) * φ p.2) = (∫ t in a..b,F (p.1,t)) * φ p.2
    exact intervalIntegral.integral_mul_const _ _
  let fx (q : WZCube3) := G q.2 * φ q.1.1 * φ q.1.2
  have hfx : ContDiff ℝ n fx := ((hG.comp contDiff_snd).mul
    (hφ.comp (contDiff_fst.comp contDiff_fst))).mul (hφ.comp (contDiff_snd.comp contDiff_fst))
  have hfxOut (q : WZCube3) (hq : q ∉ K ×ˢ I) : fx q = 0 := by
    change G q.2 * φ q.1.1 * φ q.1.2 = 0
    by_cases hx : q.2 ∈ I
    · by_cases hy : q.1.1 ∈ I
      · have hz : q.1.2 ∉ I := fun h => hq ⟨hIK ⟨hy,h⟩,hx⟩
        rw [hφzero _ hz,mul_zero]
      · rw [hφzero _ hy,mul_zero,zero_mul]
    · rw [hGout _ hx,zero_mul,zero_mul]
  have hM : (∫ x in a..b,G x) = 0 := hMass
  have hMx (p : ℝ × ℝ) : wzLineMass fx a b p = 0 := by
    change (∫ x in a..b,G x * φ p.1 * φ p.2) = 0
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const,hM,zero_mul,zero_mul]
  let VX := wzLinePrimitive fx a
  have hVXd : ContDiff ℝ n VX := wzLinePrimitive_contDiff fx hfx a
  have hVXc : HasCompactSupport VX := wzLinePrimitive_compact fx hfx.continuous K hK a b hab hfxOut hMx
  refine ⟨VX ∘ wzCycleX,VY ∘ wzCycleY,VZ,
    ⟨hVXd.comp wzCycleX.contDiff,hVXc.comp_homeomorph wzCycleX.toHomeomorph⟩,
    ⟨hVYd.comp wzCycleY.contDiff,hVYc.comp_homeomorph wzCycleY.toHomeomorph⟩,
    ⟨hVZd,hVZc⟩,?_⟩
  intro x y z
  change deriv (fun t => VX ((y,z),t)) x +
    deriv (fun t => VY ((x,z),t)) y +
    deriv (fun t => VZ ((x,y),t)) z = f ((x,y),z)
  rw [(wzLinePrimitive_partial fx hfx.continuous a (y,z) x).deriv,
    (hVY (x,z) y).deriv,(hVZ (x,y) z).deriv,hMy]
  change G x*φ y*φ z+(F (x,y)*φ z-G x*φ z*φ y)+(f ((x,y),z)-F (x,y)*φ z) = _
  ring

end SAQG.Foundation.WessZumino
