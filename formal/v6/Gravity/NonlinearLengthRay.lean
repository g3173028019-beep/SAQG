import Gravity.Remainder

/-! Local normalized-length Taylor calculus for any strict smooth branch.
Compact containment controls the actual ambient defect derivatives. A
genuine affine length ray then costs its increment norm squared without
requiring a globally smooth extension through other Lorentzian branches. -/
namespace SAQG.Sections.Gravity
open Set Filter Metric
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 800000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def normalizedLengthRay (F : V→ℝ) (x d : V) (t : ℝ) : ℝ := F (x+t • d)

theorem compact_open_defect_derivatives [ProperSpace V] (F : V→ℝ) (K U : Set V)
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hF : ContDiffOn ℝ ∞ F U) :
    ∃ δ : ℝ, 0<δ ∧ cthickening δ K ⊆ U ∧
      ∀ j : ℕ, ∃ B : ℝ, 0≤B ∧ ∀ x∈cthickening δ K, ‖iteratedFDeriv ℝ j F x‖≤B := by
  obtain ⟨δ,hδ,hS⟩ := hK.exists_cthickening_subset_open hU hKU
  refine ⟨δ,hδ,hS,?_⟩
  intro j
  have hh : ContinuousOn (iteratedFDeriv ℝ j F) (cthickening δ K) := by
    intro x hx
    have hi : ContDiffAt ℝ ∞ F x := hF.contDiffAt (hU.mem_nhds (hS hx))
    exact (hi.continuousAt_iteratedFDeriv (k:=j) (by simp)).continuousWithinAt
  obtain ⟨B,hB⟩ := hK.cthickening.bddAbove_image hh.norm
  exact ⟨max B 0,le_max_right _ _,fun x hx => (hB (mem_image_of_mem _ hx)).trans (le_max_left _ _)⟩

theorem lengthRay_iteratedDerivative (F : V→ℝ) (U : Set V)
    (hU : IsOpen U) (x d : V) (t : ℝ) (ht : x+t • d∈U) (j : ℕ)
    (hF : ContDiffOn ℝ j F U) :
    iteratedDeriv j (normalizedLengthRay F x d) t=
      iteratedFDeriv ℝ j F (x+t • d) (fun _ : Fin j => d) := by
  let L : ℝ→L[ℝ] V := (ContinuousLinearMap.id ℝ ℝ).smulRight d
  let W := (fun z : V => x+z) ⁻¹' U
  let T := fun z : V => F (x+z)
  have hW : IsOpen W := hU.preimage (continuous_const.add continuous_id)
  have hT : ContDiffOn ℝ j T W :=
    hF.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ hz => hz)
  have htW : L t∈W := ht
  have hw := L.iteratedFDerivWithin_comp_right hT hW.uniqueDiffOn
    (hW.preimage L.continuous).uniqueDiffOn htW le_rfl
  rw [iteratedFDerivWithin_of_isOpen j (hW.preimage L.continuous) htW,
    iteratedFDerivWithin_of_isOpen j hW htW] at hw
  rw [iteratedDeriv_eq_iteratedFDeriv]
  have he : normalizedLengthRay F x d=T ∘ L := rfl
  rw [he,hw]
  change iteratedFDeriv ℝ j (fun z => F (x+z)) (t • d) (fun _ : Fin j => L 1)=_
  rw [iteratedFDeriv_comp_add_left]
  simp [L,ContinuousLinearMap.smulRight_apply]

theorem lengthRay_iteratedDerivative_bound (F : V→ℝ) (U : Set V)
    (hU : IsOpen U) (x d : V) (t : ℝ) (ht : x+t • d∈U) (j : ℕ)
    (hF : ContDiffOn ℝ j F U) (B : ℝ) (hB : ‖iteratedFDeriv ℝ j F (x+t • d)‖≤B) :
    |iteratedDeriv j (normalizedLengthRay F x d) t|≤B*‖d‖^j := by
  rw [lengthRay_iteratedDerivative F U hU x d t ht j hF,←Real.norm_eq_abs]
  have h := (iteratedFDeriv ℝ j F (x+t • d)).le_opNorm (fun _ : Fin j => d)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  exact h.trans (mul_le_mul_of_nonneg_right hB (by positivity))

theorem normalized_lengthRay_second_remainder (F : V→ℝ) (U : Set V) (hU : IsOpen U)
    (x d : V) (hF : ContDiffOn ℝ 2 F U)
    (segment : ∀ t∈Icc (0:ℝ) 1, x+t • d∈U)
    (B : ℝ) (hB : ∀ t∈Icc (0:ℝ) 1, ‖iteratedFDeriv ℝ 2 F (x+t • d)‖≤B) :
    |F (x+d)-F x-(fderiv ℝ F x) d|≤B*‖d‖^2/2 := by
  let f := normalizedLengthRay F x d
  have hSmooth : ContDiffOn ℝ 2 f (uIcc 0 1) := by
    have hs : MapsTo (fun t : ℝ => x+t • d) (uIcc 0 1) U := by
      intro t ht
      exact segment t (by simpa [uIcc_of_le (show (0:ℝ)≤1 by norm_num)] using ht)
    exact hF.comp (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn hs
  obtain ⟨t,ht',h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=1)
    (f:=f) (x:=1) (x₀:=0) (by norm_num) hSmooth
  have hu : UniqueDiffOn ℝ (uIcc (0:ℝ) 1) := uniqueDiffOn_uIcc (by norm_num)
  have hbase : x∈U := by simpa using segment 0 (by norm_num)
  have hz : ContDiff ℝ 1 (fun t : ℝ => x+t • d) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hx : ContDiffAt ℝ 1 F (x+(0:ℝ) • d) := by
    simpa only [zero_smul,add_zero] using ((hF.contDiffAt (hU.mem_nhds hbase)).of_le
      (show (1 : ℕ∞ω)≤2 by norm_num))
  have hfa : ContDiffAt ℝ 1 f 0 := hx.comp 0 hz.contDiffAt
  have hd := iteratedDerivWithin_eq_iteratedDeriv (n:=1) hu hfa
    (left_mem_uIcc : (0:ℝ)∈uIcc 0 1)
  have hpoly : taylorWithinEval f 1 (uIcc 0 1) 0 1=f 0+iteratedDeriv 1 f 0 := by
    change taylorWithinEval f (0+1) (uIcc 0 1) 0 1=_
    rw [taylorWithinEval_succ,taylor_within_zero_eval,hd]
    norm_num
  rw [hpoly] at h
  norm_num at h
  have ht : t∈Icc (0:ℝ) 1 := by
    simpa [uIcc_of_le (show (0:ℝ)≤1 by norm_num)] using uIoo_subset_uIcc_self ht'
  have h1 : deriv f 0=(fderiv ℝ F x) d := by
    have hF₁ : ContDiffOn ℝ 1 F U := hF.of_le (by norm_num)
    have hJet := lengthRay_iteratedDerivative F U hU x d 0
      (segment 0 (by norm_num)) 1 hF₁
    simpa [f,iteratedFDeriv_one_apply] using hJet
  have h2 := lengthRay_iteratedDerivative_bound F U hU x d t (segment t ht) 2 hF B (hB t ht)
  rw [h1] at h
  have h0 : f 0=F x := by simp [f,normalizedLengthRay]
  have hEnd : f 1=F (x+d) := by simp [f,normalizedLengthRay]
  rw [h0,hEnd] at h
  rw [show F (x+d)-F x-(fderiv ℝ F x) d=F (x+d)-(F x+(fderiv ℝ F x) d) by ring,
    h,abs_div]
  norm_num
  linarith

theorem lengthDifferential_lipschitz_on_convex
    (F : V→ℝ) (U C : Set V) (hU : IsOpen U) (hC : Convex ℝ C) (hCU : C⊆U)
    (hF : ContDiffOn ℝ 2 F U) (B : ℝ)
    (hB : ∀ x∈C, ‖iteratedFDeriv ℝ 2 F x‖≤B) {x y : V} (hx : x∈C) (hy : y∈C) :
    ‖fderiv ℝ F y-fderiv ℝ F x‖≤B*‖y-x‖ := by
  have hd : ∀ z∈C, DifferentiableAt ℝ (fderiv ℝ F) z := by
    intro z hz
    have h := hF.contDiffAt (hU.mem_nhds (hCU hz))
    exact (h.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have hb : ∀ z∈C, ‖fderiv ℝ (fderiv ℝ F) z‖≤B := by
    intro z hz
    rw [←norm_iteratedFDeriv_one (𝕜:=ℝ) (fderiv ℝ F),norm_iteratedFDeriv_fderiv]
    exact hB z hz
  exact hC.norm_image_sub_le_of_norm_fderiv_le hd hb hx hy

/-- The local strict signed-length branch controls its true finite
defect by the ambient Hessian, geodesic data discrepancy, and
difference between the two constant-metric comparison points. The
affine cancellation is a separately established physical identity. -/
theorem strict_branch_nonlinear_defect_error
    (F : V→ℝ) (U C : Set V) (hU : IsOpen U) (hC : Convex ℝ C) (hCU : C⊆U)
    (hF : ContDiffOn ℝ 2 F U) (base flat affinePart rem geo : V)
    (hbase : base∈C) (hflat : flat∈C) (hConst : F base=0)
    (a r Hess Step Ref Rem Geo : ℝ)
    (ha : 0≤a) (hr : 0≤r) (hH : 0≤Hess) (hStep : 0≤Step)
    (hRef : 0≤Ref) (hRem : 0≤Rem) (hGeo : 0≤Geo)
    (hHess : ∀ x∈C, ‖iteratedFDeriv ℝ 2 F x‖≤Hess)
    (lengthSegment : ∀ t∈Icc (0:ℝ) 1,base+t • (affinePart+rem+geo)∈C)
    (hInc : ‖affinePart+rem+geo‖≤Step*a*r)
    (hNear : ‖base-flat‖≤Ref*r^2) (hRemainder : ‖rem‖≤Rem*a^2)
    (hPathErr : ‖geo‖≤Geo*a^2*r^2)
    (affineKills : (fderiv ℝ F base) affinePart=0 ∧ (fderiv ℝ F flat) affinePart=0) :
    |F (base+(affinePart+rem+geo))-(fderiv ℝ F flat) (affinePart+rem)|≤
      (Hess*Step^2/2+‖fderiv ℝ F base‖*Geo+Hess*Ref*Rem)*a^2*r^2 := by
  let d := affinePart+rem+geo
  let L := fderiv ℝ F base
  let Lflat := fderiv ℝ F flat
  have hT := normalized_lengthRay_second_remainder F U hU base d hF
    (fun t ht => hCU (lengthSegment t ht)) Hess (fun t ht => hHess _ (lengthSegment t ht))
  have hQ : |F (base+d)-L d|≤Hess*(Step*a*r)^2/2 := by
    rw [hConst,sub_zero] at hT
    exact hT.trans (by gcongr)
  have hLip : ‖L-Lflat‖≤Hess*Ref*r^2 :=
    (lengthDifferential_lipschitz_on_convex F U C hU hC hCU hF Hess hHess hflat hbase).trans
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hNear hH)
  have hGeoTerm : |L geo|≤‖L‖*(Geo*a^2*r^2) := by
    rw [←Real.norm_eq_abs]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hPathErr (norm_nonneg _))
  have hp : |L rem-Lflat rem|≤(Hess*Ref*r^2)*(Rem*a^2) := by
    change |(L-Lflat) rem|≤_
    rw [←Real.norm_eq_abs]
    exact ((L-Lflat).le_opNorm _).trans
      (mul_le_mul hLip hRemainder (norm_nonneg _) (by positivity))
  change |F (base+d)-Lflat (affinePart+rem)|≤_
  rw [map_add,affineKills.2,zero_add]
  have hSplit : F (base+d)-Lflat rem=(F (base+d)-L d)+L geo+(L rem-Lflat rem) := by
    unfold d
    have hkill : L affinePart=0 := affineKills.1
    simp only [map_add,hkill,zero_add]
    ring
  rw [hSplit]
  calc
    _ ≤ |F (base+d)-L d|+|L geo|+|L rem-Lflat rem| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ Hess*(Step*a*r)^2/2+‖L‖*(Geo*a^2*r^2)+(Hess*Ref*r^2)*(Rem*a^2) :=
      add_le_add (add_le_add hQ hGeoTerm) hp
    _ = _ := by ring

end
end SAQG.Sections.Gravity
