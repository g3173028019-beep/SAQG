import Foundation.ReverseStressConservation

/-! Source §3 reverse construction without a coordinate-null premise.
The two null characteristic lines are represented by actual slope
fields. Densitized conservation and torsion imply two separated
covariant transport laws on their positive weighted vectors. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1900000
namespace SAQG.Foundation.WessZumino
noncomputable section

structure BarotropicFrame where
  low : NullEmbedChart→ℝ
  high : NullEmbedChart→ℝ
  low_smooth : ContDiff ℝ 1 low
  high_smooth : ContDiff ℝ 1 high
  ordered : ∀ p,low p<high p

def BarotropicFrame.A (F : BarotropicFrame) (p : NullEmbedChart) : NullEmbedChart := (1,F.low p)
def BarotropicFrame.B (F : BarotropicFrame) (p : NullEmbedChart) : NullEmbedChart := (1,F.high p)
def BarotropicFrame.D (F : BarotropicFrame) (p : NullEmbedChart) : ℝ := F.high p-F.low p

def BarotropicFrame.density (F : BarotropicFrame) (p : NullEmbedChart) : Sym2 ℝ :=
  ⟨-2/F.D p,-(F.low p+F.high p)/F.D p,-2*F.low p*F.high p/F.D p⟩

theorem actual_barotropic_frame_from_density (m : C1FaceCoefficients NullEmbedChart)
    (hm : ∀ p,(m.form p).tt<0) (hDet : ∀ p,(m.form p).det= -1) :
    ∃ F : BarotropicFrame, ∀ p,F.density p=m.form p := by
  let a := fun p=>((m.form p).ts+1)/(m.form p).tt
  let b := fun p=>((m.form p).ts-1)/(m.form p).tt
  have n (p : NullEmbedChart) : (m.form p).tt≠0 := (hm p).ne
  have A : ContDiff ℝ 1 a := (m.ts_smooth.add contDiff_const).div m.tt_smooth n
  have B : ContDiff ℝ 1 b := (m.ts_smooth.sub contDiff_const).div m.tt_smooth n
  have d (p : NullEmbedChart) : b p-a p= -2/(m.form p).tt := by dsimp [a,b]; ring
  have h (p : NullEmbedChart) : a p<b p :=
    sub_pos.mp ((d p).trans_gt (div_pos_of_neg_of_neg (by norm_num) (hm p)))
  let F : BarotropicFrame := ⟨a,b,A,B,h⟩
  refine ⟨F,fun p=>?_⟩
  have h₁ := hDet p
  have h₂ : (m.form p).tt*(m.form p).ss-(m.form p).ts^2= -1 := by
    simpa [Sym2.det,pow_two] using h₁
  change (⟨-2/(b p-a p),-(a p+b p)/(b p-a p),
      -2*a p*b p/(b p-a p)⟩ : Sym2 ℝ)=m.form p
  rw [d]
  have P : -2/(-2/(m.form p).tt)=(m.form p).tt := by field_simp [n p]
  have Q : -(a p+b p)/(-2/(m.form p).tt)=(m.form p).ts := by
    unfold a b
    field_simp [n p]
    ring
  have R : -2*a p*b p/(-2/(m.form p).tt)=(m.form p).ss := by
    unfold a b
    field_simp [n p]
    linear_combination -h₂
  rw [P,Q,R]

theorem reverse_directional_basis (f : NullEmbedChart→ℝ) (p : NullEmbedChart) (v : ℝ) :
    dR f p (1,v)=dR f p nullU+v*dR f p nullV := by
  have H : ((1,v):NullEmbedChart)=nullU+v • nullV := by simp [nullU,nullV]
  unfold dR
  rw [H,map_add,map_smul]
  rfl

def BarotropicFrame.rotation (F : BarotropicFrame) (p : NullEmbedChart) : ℝ :=
  (dR F.high p (F.A p)-dR F.low p (F.B p))/F.D p

def covariantAccelerationChart (Q : NullTargetMetric NullEmbedChart)
    (U V : NullEmbedChart→NullEmbedChart) (p : NullEmbedChart) : NullEmbedChart :=
  fderiv ℝ V p (U p)+Q.conn p (U p) (V p)

theorem reverse_frame_slope_jet (f : NullEmbedChart→ℝ) (p v : NullEmbedChart)
    (h : DifferentiableAt ℝ f p) :
    fderiv ℝ (fun x=>((1:ℝ),f x)) p v=(0,dR f p v) := by
  have H := (hasFDerivAt_const (1:ℝ) p).prodMk h.hasFDerivAt
  rw [H.fderiv]
  rfl

theorem reverse_connection_on_slope_pair (Q : NullTargetMetric NullEmbedChart)
    (p : NullEmbedChart) (a b : ℝ) :
    Q.conn p (1,a) (1,b)=Q.conn p nullU nullU+(a+b) • Q.conn p nullU nullV+
        (a*b) • Q.conn p nullV nullV := by
  have Ax (r : ℝ) : ((1,r):NullEmbedChart)=nullU+r • nullV := by simp [nullU,nullV]
  rw [Ax a,Ax b,map_add,map_smul]
  have E (r : ℝ) (L : NullEmbedChart→L[ℝ]NullEmbedChart) (v : NullEmbedChart) :
      (r • L) v=r • L v := rfl
  simp only [nullCLM_add_apply,map_add,map_smul,smul_add,smul_smul,E]
  rw [Q.torsionFree p nullV nullU,add_smul]
  module

theorem reverse_dR_div (f g : NullEmbedChart→ℝ) (p k : NullEmbedChart)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (h : g p≠0) :
    dR (fun x=>f x/g x) p k=(dR f p k*g p-f p*dR g p k)/(g p)^2 := by
  let L := fun t : ℝ=>p+t • k
  have lin : HasDerivAt L k 0 := by
    simpa [L] using ((hasDerivAt_id (0:ℝ)).smul_const k).const_add p
  have zero : p=L 0 := by simp [L]
  have hfL : HasDerivAt (f ∘ L) (dR f p k) 0 :=
    hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 lin zero
  have hgL : HasDerivAt (g ∘ L) (dR g p k) 0 :=
    hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 lin zero
  have q := hfL.div hgL (show (g ∘ L) 0≠0 from by rw [Function.comp_apply,←zero]; exact h)
  have D : DifferentiableAt ℝ (fun x=>f x/g x) p := by
    simp only [div_eq_mul_inv]
    exact hf.mul (hg.inv h)
  have R := D.hasFDerivAt.comp_hasDerivAt_of_eq 0 lin zero
  simp only [Function.comp_apply,←zero] at q
  exact R.unique q

theorem reverse_density_partial_jet (F : BarotropicFrame) (p k : NullEmbedChart) :
    let a := F.low p
    let b := F.high p
    let d := F.D p
    let α := dR F.low p k
    let β := dR F.high p k
    dR (fun x=>(F.density x).tt) p k = (2*(β-α))/d^2 ∧
      dR (fun x=>(F.density x).ts) p k =
        (-(α+β)*d+(a+b)*(β-α))/d^2 ∧
      dR (fun x=>(F.density x).ss) p k=
        (-2*(α*b+a*β)*d+2*a*b*(β-α))/d^2 := by
  let a := F.low
  let b := F.high
  let d := F.D
  have ha : DifferentiableAt ℝ a p := F.low_smooth.differentiable (by decide) p
  have hb : DifferentiableAt ℝ b p := F.high_smooth.differentiable (by decide) p
  have hd : DifferentiableAt ℝ d p := hb.sub ha
  have hD : d p≠0 := (sub_pos.mpr (F.ordered p)).ne'
  have jD : dR d p k=dR b p k-dR a p k := reverse_dR_sub hb ha
  have j₁ := reverse_dR_div (fun _=>-2) d p k (differentiableAt_const _) hd hD
  have j₂ := reverse_dR_div (fun x=>-(a x+b x)) d p k (ha.add hb).neg hd hD
  have j₃ := reverse_dR_div (fun x=>-2*a x*b x) d p k
    ((ha.const_mul (-2:ℝ)).mul hb) hd hD
  change dR (fun x=>(F.density x).tt) p k=_ at j₁
  change dR (fun x=>(F.density x).ts) p k=_ at j₂
  change dR (fun x=>(F.density x).ss) p k=_ at j₃
  dsimp only
  rw [j₁,j₂,j₃,jD]
  have J₂ : dR (fun x=>-(a x+b x)) p k = -(dR a p k+dR b p k) := by
    unfold dR
    change fderiv ℝ (-(a+b)) p k=_
    rw [(ha.hasFDerivAt.add hb.hasFDerivAt).neg.fderiv]
    rfl
  have J₃ : dR (fun x=>-2*a x*b x) p k = -2*(dR a p k*b p+a p*dR b p k) := by
    have h : DifferentiableAt ℝ (fun x=>-2*a x) p := ha.const_mul _
    rw [reverse_dR_mul h hb,dR_const_mul (-2) ha]
    ring
  rw [J₂,J₃]
  have CZ : dR (fun _ : NullEmbedChart=>(-2:ℝ)) p k=0 := by simp [dR]
  rw [CZ]
  dsimp only [a,b,d]
  constructor
  · ring
  · constructor <;> ring

theorem BarotropicFrame.jet_A (F : BarotropicFrame) (p v : NullEmbedChart) :
    fderiv ℝ F.A p v=(0,dR F.low p v) :=
  reverse_frame_slope_jet F.low p v (F.low_smooth.differentiable (by decide) p)

theorem BarotropicFrame.jet_B (F : BarotropicFrame) (p v : NullEmbedChart) :
    fderiv ℝ F.B p v=(0,dR F.high p v) :=
  reverse_frame_slope_jet F.high p v (F.high_smooth.differentiable (by decide) p)

/-- The true divergence of the conjugate density is the summed
covariant accelerations plus its coordinate-frame correction. -/
theorem actualBarotropicFrame_divergence (F : BarotropicFrame)
    (Q : NullTargetMetric NullEmbedChart) (p : NullEmbedChart) :
    F.D p • reverseDensitizedDivergence Q F.density p =
      -(covariantAccelerationChart Q F.A F.B p+covariantAccelerationChart Q F.B F.A p)+
        F.rotation p • (F.A p+F.B p) := by
  obtain ⟨h₁,h₂,_h₃⟩ := reverse_density_partial_jet F p nullU
  obtain ⟨_r₁,r₂,r₃⟩ := reverse_density_partial_jet F p nullV
  have N : F.D p≠0 := (sub_pos.mpr (F.ordered p)).ne'
  unfold reverseDensitizedDivergence covariantAccelerationChart BarotropicFrame.rotation
  rw [h₁,r₂,h₂,r₃,F.jet_B,F.jet_A]
  simp only [BarotropicFrame.A,BarotropicFrame.B,reverse_directional_basis,
    reverse_connection_on_slope_pair,BarotropicFrame.density]
  ext <;> simp only [nullU,nullV,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
    field_simp [N] <;> unfold BarotropicFrame.D <;> ring

theorem actualBarotropicFrame_transport (F : BarotropicFrame)
    (Q : NullTargetMetric NullEmbedChart) (p : NullEmbedChart)
    (h : reverseDensitizedDivergence Q F.density p=0) :
    covariantAccelerationChart Q F.A F.B p=F.rotation p • F.B p ∧
    covariantAccelerationChart Q F.B F.A p=F.rotation p • F.A p := by
  have x := actualBarotropicFrame_divergence F Q p
  rw [h,smul_zero] at x
  have sum : covariantAccelerationChart Q F.A F.B p+covariantAccelerationChart Q F.B F.A p=
      F.rotation p • (F.A p+F.B p) := by
    apply Eq.symm
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg,add_comm] using x.symm)
  have diff : covariantAccelerationChart Q F.A F.B p-covariantAccelerationChart Q F.B F.A p=
      F.rotation p • (F.B p-F.A p) := by
    unfold covariantAccelerationChart
    rw [Q.torsionFree p (F.A p) (F.B p),F.jet_B,F.jet_A]
    unfold BarotropicFrame.rotation
    ext
    · simp [BarotropicFrame.A,BarotropicFrame.B]
    · simp only [BarotropicFrame.A,BarotropicFrame.B,Prod.snd_sub,Prod.snd_add,
        Prod.smul_snd,smul_eq_mul,add_sub_add_right_eq_sub]
      rw [show F.high p-F.low p=F.D p from rfl]
      exact (div_mul_cancel₀ _ (show F.D p≠0 from (sub_pos.mpr (F.ordered p)).ne')).symm
  constructor
  · ext <;> have h₁ := congrArg Prod.fst sum <;> have h₂ := congrArg Prod.fst diff <;>
      have h₃ := congrArg Prod.snd sum <;> have h₄ := congrArg Prod.snd diff <;>
      simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at * <;> linarith
  · ext <;> have h₁ := congrArg Prod.fst sum <;> have h₂ := congrArg Prod.fst diff <;>
      have h₃ := congrArg Prod.snd sum <;> have h₄ := congrArg Prod.snd diff <;>
      simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at * <;> linarith

#print axioms actual_barotropic_frame_from_density
#print axioms actualBarotropicFrame_divergence
#print axioms actualBarotropicFrame_transport
end
end SAQG.Foundation.WessZumino
