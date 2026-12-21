import Causal.BarycentricSchlafli

/-! The differential Schläfli law for one cell with measured hinge
normal Gram data.  The supplied matching data are three entries of the
inverse two-ray Gram and the four-volume determinant, not the sought
zero angular-work identity. -/
namespace SAQG.Causal.FacetTransport
open Filter Matrix
open scoped Topology BigOperators Matrix
noncomputable section

private theorem normal_pairing_derivative {U V G : ℝ→ℝ} {t du dv dg : ℝ}
    (hu : 0<U t) (hv : 0<V t)
    (HU : HasDerivAt U du t) (HV : HasDerivAt V dv t) (HG : HasDerivAt G dg t) :
    HasDerivAt (fun s => normalizeGram (U s) (V s) (G s))
      (bracket (U t) (V t) (G t) du dv dg/(√(U t)*√(V t))) t := by
  have rr : 0<√(U t) := Real.sqrt_pos.2 hu
  have ss : 0<√(V t) := Real.sqrt_pos.2 hv
  have D := HG.fun_div ((HU.sqrt hu.ne').mul (HV.sqrt hv.ne')) (mul_ne_zero rr.ne' ss.ne')
  unfold normalizeGram bracket
  convert D using 1
  simp only [Pi.mul_apply]
  field_simp [rr.ne',ss.ne',hu.ne',hv.ne']
  ring_nf
  rw [Real.sq_sqrt hu.le,Real.sq_sqrt hv.le]
  ring

def cellConormalLength (G : ℝ→Matrix (Fin 4) (Fin 4) ℝ) (i : Fin 5) (t : ℝ) : ℝ :=
  √(-barycentricConormalGram (G t) i i)

def cellPairRate (G : ℝ→Matrix (Fin 4) (Fin 4) ℝ) (dM : Fin 5→Fin 5→ℝ)
    (t : ℝ) (i j : Fin 5) : ℝ :=
  conormalPairSlope (fun i j => barycentricConormalGram (G t) i j) dM
    (fun i => cellConormalLength G i t) (fun i => -dM i i/(2*cellConormalLength G i t)) i j

theorem cell_conormal_pair_rate_derivative (G : ℝ→Matrix (Fin 4) (Fin 4) ℝ) (dM : Fin 5→Fin 5→ℝ)
    (t : ℝ) (neg : ∀ i, barycentricConormalGram (G t) i i<0)
    (D : ∀ i j, HasDerivAt (fun s => barycentricConormalGram (G s) i j) (dM i j) t)
    (i j : Fin 5) :
    HasDerivAt (conormalPair (fun i j s => barycentricConormalGram (G s) i j) (cellConormalLength G) i j)
      (cellPairRate G dM t i j) t := by
  have qpos (a : Fin 5) : 0<cellConormalLength G a t := Real.sqrt_pos.2 (neg_pos.mpr (neg a))
  have E (a : Fin 5) : HasDerivAt (cellConormalLength G a) (-dM a a/(2*cellConormalLength G a t)) t :=
    (D a a).neg.sqrt (neg_ne_zero.mpr (neg a).ne)
  exact conormal_pair_derivative _ _ dM _ t i j (qpos i).ne' (qpos j).ne' (D i j) (E i) (E j)

theorem cell_conormal_pair_diagonal_rate_zero (G : ℝ→Matrix (Fin 4) (Fin 4) ℝ)
    (dM : Fin 5→Fin 5→ℝ) (t : ℝ) (neg : ∀ i, barycentricConormalGram (G t) i i<0)
    (D : ∀ i j, HasDerivAt (fun s => barycentricConormalGram (G s) i j) (dM i j) t) (i : Fin 5) :
    cellPairRate G dM t i i=0 := by
  have ev := (D i i).continuousAt.eventually (eventually_lt_nhds (neg i))
  have E : ∀ᶠ s in 𝓝 t,
      conormalPair (fun i j s => barycentricConormalGram (G s) i j) (cellConormalLength G) i i s=(-1:ℝ) := by
    filter_upwards [ev] with s hs
    unfold conormalPair cellConormalLength
    rw [←pow_two,Real.sq_sqrt (neg_nonneg.mpr hs.le)]
    field_simp [hs.ne]
  exact (cell_conormal_pair_rate_derivative G dM t neg D i i).unique
    ((hasDerivAt_const t (-1:ℝ)).congr_of_eventuallyEq E)

/-- Independently measurable alignment of one hinge pair: the two
diagonal and the crossed entries of the full cell’s barycentric inverse
metric agree with the inverse reduced ray Gram along the length path. -/
def ActualConormalPairMatch (G : ℝ→Matrix (Fin 4) (Fin 4) ℝ)
    (U V C : ℝ→ℝ) (i j : Fin 5) (t : ℝ) : Prop :=
  ∀ᶠ s in 𝓝 t,
    let Δs := C s^2-U s*V s
    barycentricConormalGram (G s) i i = -(V s/Δs) ∧
    barycentricConormalGram (G s) j j = -(U s/Δs) ∧
    barycentricConormalGram (G s) i j = C s/Δs

theorem actual_cell_signed_angle_work_is_conormal
    (G : ℝ→Matrix (Fin 4) (Fin 4) ℝ) (dM : Fin 5→Fin 5→ℝ)
    (t : ℝ) (neg : ∀ i, barycentricConormalGram (G t) i i<0)
    (D : ∀ i j, HasDerivAt (fun s => barycentricConormalGram (G s) i j) (dM i j) t)
    (i j : Fin 5) (U V C : ℝ→ℝ) {du dv dc : ℝ}
    (hu : 0<U t) (hv : 0<V t) (hΔ : 0<(C t)^2-U t*V t)
    (DU : HasDerivAt U du t) (DV : HasDerivAt V dv t) (DC : HasDerivAt C dc t)
    (δ : ℝ) (hδ : 0<δ) (vol : -(G t).det=δ*((C t)^2-U t*V t))
    (M : ActualConormalPairMatch G U V C i j t) :
    (√δ/2)*deriv (fun s => canonicalGramTurn (U s) (V s) (C s)) t =
      -(√(-(G t).det)/2)*(cellConormalLength G i t*cellConormalLength G j t)*cellPairRate G dM t i j := by
  let Δ := (C t)^2-U t*V t
  have u := DU.continuousAt.eventually (eventually_gt_nhds hu)
  have v := DV.continuousAt.eventually (eventually_gt_nhds hv)
  have p := ((DC.continuousAt.pow 2).sub (DU.continuousAt.mul DV.continuousAt)).eventually
    (eventually_gt_nhds hΔ)
  have E : ∀ᶠ s in 𝓝 t, normalizeGram (U s) (V s) (C s)=
      conormalPair (fun i j s => barycentricConormalGram (G s) i j) (cellConormalLength G) i j s := by
    filter_upwards [u,v,p,M] with s hu' hv' hg' hs
    obtain ⟨a,b,c⟩ := hs
    simp only [conormalPair,cellConormalLength,a,b,c,neg_neg]
    exact (inverse_normal_pairing _ _ _ hu' hv' hg').symm
  have H := cell_conormal_pair_rate_derivative G dM t neg D i j
  have N := normal_pairing_derivative hu hv DU DV DC
  have e := (H.congr_of_eventuallyEq E).unique N
  have T := canonical_gram_angle_bracket hu hv hΔ DU DV DC
  rw [T.deriv,e,vol]
  have S := inverse_normal_pair_area_factor δ (U t) (V t) (C t) hδ hu hv hΔ
  obtain ⟨a,b,_⟩ := M.self_of_nhds
  have A : cellConormalLength G i t=√(V t/Δ) := by unfold cellConormalLength Δ; rw [a,neg_neg]
  have B : cellConormalLength G j t=√(U t/Δ) := by unfold cellConormalLength Δ; rw [b,neg_neg]
  rw [A,B]
  simp only [Δ,neg_mul]
  rw [← S]
  field_simp [(Real.sqrt_pos.2 hu).ne',(Real.sqrt_pos.2 hv).ne',(Real.sqrt_pos.2 hΔ).ne']

/-- Verified single-cell Schläfli identity given actual pair matches.
The comparison data are pointwise normal metrics and their geometric
volume rule; no sum of angles or action variation is postulated. -/
structure MeasuredCellAnglePath (G : ℝ→Matrix (Fin 4) (Fin 4) ℝ) (t : ℝ) where
  u : Fin 5→Fin 5→ℝ→ℝ
  v : Fin 5→Fin 5→ℝ→ℝ
  g : Fin 5→Fin 5→ℝ→ℝ
  du : Fin 5→Fin 5→ℝ
  dv : Fin 5→Fin 5→ℝ
  dg : Fin 5→Fin 5→ℝ
  tangentDet : Fin 5→Fin 5→ℝ
  meters : ∀ i j, i≠j → ActualConormalPairMatch G (u i j) (v i j) (g i j) i j t
  volumes : ∀ i j, i≠j → -(G t).det=tangentDet i j*((g i j t)^2-u i j t*v i j t)
  strict : ∀ i j, i≠j → 0<u i j t ∧ 0<v i j t ∧
    0<(g i j t)^2-u i j t*v i j t ∧ 0<tangentDet i j
  derivs : ∀ i j, i≠j →
    HasDerivAt (u i j) (du i j) t ∧ HasDerivAt (v i j) (dv i j) t ∧ HasDerivAt (g i j) (dg i j) t

def MeasuredCellAnglePath.work {G : ℝ→Matrix (Fin 4) (Fin 4) ℝ} {t : ℝ}
    (A : MeasuredCellAnglePath G t) (i j : Fin 5) : ℝ :=
  if i=j then 0 else
    (√(A.tangentDet i j)/2)*deriv (fun s => canonicalGramTurn (A.u i j s) (A.v i j s) (A.g i j s)) t

theorem measured_cell_schlafli (G : ℝ→Matrix (Fin 4) (Fin 4) ℝ) (dM : Fin 5→Fin 5→ℝ)
    (t : ℝ) (neg : ∀ i, barycentricConormalGram (G t) i i<0)
    (D : ∀ i j, HasDerivAt (fun s => barycentricConormalGram (G s) i j) (dM i j) t)
    (A : MeasuredCellAnglePath G t) :
    (∑ i : Fin 5, ∑ j : Fin 5, A.work i j)=0 := by
  have K (i j : Fin 5) : A.work i j=-(√(-(G t).det)/2)*
      ((cellConormalLength G i t*cellConormalLength G j t)*cellPairRate G dM t i j) := by
    by_cases he : i=j
    · subst j
      simp [MeasuredCellAnglePath.work,cell_conormal_pair_diagonal_rate_zero G dM t neg D i]
    · rw [MeasuredCellAnglePath.work,ite_eq_right he]
      obtain ⟨hu,hv,hΔ,hδ⟩ := A.strict i j he
      obtain ⟨DU,DV,DG⟩ := A.derivs i j he
      rw [actual_cell_signed_angle_work_is_conormal G dM t neg D i j _ _ _ hu hv hΔ
        DU DV DG _ hδ (A.volumes i j he) (A.meters i j he),mul_assoc]
  simp_rw [K,← Finset.mul_sum]
  have C := barycentric_normalized_pair_weighted_work_zero G (cellConormalLength G) t dM
    (fun i => -dM i i/(2*cellConormalLength G i t))
    (fun i => (Real.sqrt_pos.2 (neg_pos.mpr (neg i))).ne') D
  simp only [cellPairRate,C,mul_zero]

#print axioms actual_cell_signed_angle_work_is_conormal
#print axioms measured_cell_schlafli
end
end SAQG.Causal.FacetTransport
