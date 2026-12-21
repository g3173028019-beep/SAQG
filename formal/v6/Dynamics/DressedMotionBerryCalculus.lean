import Dynamics.DressedOctetPortSmooth
import Dynamics.DressedOctetReadout
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! The actual differential Berry connection identity on the frame
V(r). The mixed partials commute because V is genuinely analytic in
the signed loads; projection is derived from differentiating VᵀV=I.
The identity is local bundle geometry, not an adiabatic gap assumption. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
open Matrix SAQG.Quantum
open scoped Matrix Matrix.Norms.L2Operator Topology ContDiff
namespace SAQG.Full.Dynamics

def mountedRectangularBilinear {m n o : Type} [Fintype m] [Fintype n] [Fintype o]
    [DecidableEq m] [DecidableEq n] [DecidableEq o] :
    Matrix m n ℝ →L[ℝ] Matrix n o ℝ →L[ℝ] Matrix m o ℝ :=
  (show Matrix m n ℝ →ₗ[ℝ] Matrix n o ℝ →L[ℝ] Matrix m o ℝ from
    { toFun := fun A => (mulLinearMap ℝ A).toContinuousLinearMap
      map_add' := by
        intro A B
        apply ContinuousLinearMap.ext
        intro Q
        exact Matrix.add_mul _ _ _
      map_smul' := by
        intro s A
        apply ContinuousLinearMap.ext
        intro Q
        exact Matrix.smul_mul _ _ _ }).toContinuousLinearMap

def mountedTransposeCLM (m n : Type) [Fintype m] [Fintype n] :
    Matrix m n ℝ →L[ℝ] Matrix n m ℝ :=
  (Matrix.transposeLinearEquiv m n ℝ ℝ).toLinearMap.toContinuousLinearMap

theorem mounted_rect_analytic_mul {E m n o : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype m] [Fintype n] [Fintype o] [DecidableEq m] [DecidableEq n] [DecidableEq o]
    {F : E → Matrix m n ℝ} {G : E → Matrix n o ℝ} {p : E}
    (hF : AnalyticAt ℝ F p) (hG : AnalyticAt ℝ G p) :
    AnalyticAt ℝ (fun q => F q*G q) p := by
  let L := mountedRectangularBilinear (m := m) (n := n) (o := o)
  change AnalyticAt ℝ (fun q => L (F q) (G q)) p
  exact (L.analyticAt_bilinear (F p,G p)).comp₂ hF hG

theorem mounted_rect_fderiv_apply {E m n o : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype m] [Fintype n] [Fintype o] [DecidableEq m] [DecidableEq n] [DecidableEq o]
    {F : E → Matrix m n ℝ} {G : E → Matrix n o ℝ} {p X : E}
    {DF : E →L[ℝ] Matrix m n ℝ} {DG : E →L[ℝ] Matrix n o ℝ}
    (hF : HasFDerivAt F DF p) (hG : HasFDerivAt G DG p) :
    fderiv ℝ (fun q => F q*G q) p X=DF X*G p+F p*DG X := by
  let L := mountedRectangularBilinear (m := m) (n := n) (o := o)
  have hD := congrArg (fun D : E →L[ℝ] Matrix m o ℝ => D X)
    (L.hasFDerivAt_of_bilinear hF hG).fderiv
  change fderiv ℝ (fun q => F q*G q) p X=F p*DG X+DF X*G p at hD
  exact hD.trans (add_comm _ _)

section Berry
variable {E n k : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
local notation "M" => Matrix n k ℝ
local notation "K" => Matrix k k ℝ

def mountedBerryOneForm (V : E → M) (p X : E) : K :=
  (V p)ᵀ*(fderiv ℝ V p X)

def mountedBerryCurvature (V : E → M) (p X Y : E) : K :=
  fderiv ℝ (fun q => mountedBerryOneForm V q Y) p X -
    fderiv ℝ (fun q => mountedBerryOneForm V q X) p Y +
    (mountedBerryOneForm V p X*mountedBerryOneForm V p Y-
      mountedBerryOneForm V p Y*mountedBerryOneForm V p X)

theorem mounted_differentiated_normalization (V : E → M) (p X : E)
    (hv : DifferentiableAt ℝ V p) (hn : ∀ q, (V q)ᵀ*V q=1) :
    (fderiv ℝ V p X)ᵀ*V p+(V p)ᵀ*fderiv ℝ V p X=0 := by
  let T := mountedTransposeCLM n k
  have ht : HasFDerivAt (fun q => (V q)ᵀ) (T.comp (fderiv ℝ V p)) p :=
    T.hasFDerivAt.comp p hv.hasFDerivAt
  have he : (fun q => (V q)ᵀ*V q) = (fun _ : E => (1:K)) := funext hn
  have hD := mounted_rect_fderiv_apply (X := X) ht hv.hasFDerivAt
  rw [he,fderiv_const_apply] at hD
  change (0:K)=((fderiv ℝ V p) X)ᵀ*V p+(V p)ᵀ*(fderiv ℝ V p) X at hD
  exact hD.symm

theorem mountedBerryCurvature_eq_projection (V : E → M) (p X Y : E)
    (hv : ContDiffAt ℝ 2 V p) (hn : ∀ q, (V q)ᵀ*V q=1) :
    let W_X := fderiv ℝ V p X
    let W_Y := fderiv ℝ V p Y
    let Q := (1:Matrix n n ℝ)-V p*(V p)ᵀ
    mountedBerryCurvature V p X Y=W_Xᵀ*Q*W_Y-W_Yᵀ*Q*W_X := by
  intro W_X W_Y Q
  let dV := fderiv ℝ V p
  let D := fderiv ℝ (fderiv ℝ V) p
  let T := mountedTransposeCLM n k
  have hf := (hv.differentiableAt (by decide)).hasFDerivAt
  have ht : HasFDerivAt (fun q => (V q)ᵀ) (T.comp dV) p := T.hasFDerivAt.comp p hf
  have hH := ((hv.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).hasFDerivAt
  have hS : D X Y=D Y X := hv.isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField]) X Y
  have hY (Y : E) : HasFDerivAt (fun q => (fderiv ℝ V q) Y) (D.flip Y) p := by
    simpa only [ContinuousLinearMap.comp_zero,zero_add] using
      hH.clm_apply (hasFDerivAt_const Y p)
  have hA (X Y : E) : fderiv ℝ (fun q => mountedBerryOneForm V q Y) p X =
      (dV X)ᵀ*dV Y+(V p)ᵀ*D X Y := by
    exact mounted_rect_fderiv_apply ht (hY Y)
  have hN (X : E) : (dV X)ᵀ*V p= -((V p)ᵀ*dV X) := by
    apply eq_neg_of_add_eq_zero_left
    exact mounted_differentiated_normalization V p X (hv.differentiableAt (by decide)) hn
  have hComm (X Y : E) :
      ((V p)ᵀ*dV X)*((V p)ᵀ*dV Y) = -((dV X)ᵀ*(V p*(V p)ᵀ)*dV Y) := by
    have he : (V p)ᵀ*dV X=-((dV X)ᵀ*V p) := by rw [hN X,neg_neg]
    calc
      _ = -((dV X)ᵀ*V p)*((V p)ᵀ*dV Y) := by
        exact congrArg (fun A : K => A*((V p)ᵀ*dV Y)) he
      _ = _ := by simp only [Matrix.neg_mul,Matrix.mul_assoc]
  unfold mountedBerryCurvature
  rw [hA X Y,hA Y X,hS]
  change ((dV X)ᵀ*dV Y+(V p)ᵀ*D Y X)-((dV Y)ᵀ*dV X+(V p)ᵀ*D Y X)+
    (((V p)ᵀ*dV X)*((V p)ᵀ*dV Y)-((V p)ᵀ*dV Y)*((V p)ᵀ*dV X))=_
  rw [hComm X Y,hComm Y X]
  change _=(dV X)ᵀ*((1:Matrix n n ℝ)-V p*(V p)ᵀ)*dV Y-
    (dV Y)ᵀ*((1:Matrix n n ℝ)-V p*(V p)ᵀ)*dV X
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,Matrix.mul_assoc]
  abel

end Berry

abbrev MountedSignedCoordinate := EuclideanSpace ℝ (Fin 3)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def actualSignedMountedPort (S : SpectralPort ι) (r : MountedSignedCoordinate) :
    Matrix (ι×Copy) Copy ℝ :=
  actualDressedOctetPort S (r 0) (r 1) (r 2)

theorem actual_signed_mounted_port_analytic (S : SpectralPort ι) (r : MountedSignedCoordinate) :
    AnalyticAt ℝ (actualSignedMountedPort S) r :=
  actual_octet_dressed_port_analytic_in_signed_settings S
    (fun q : MountedSignedCoordinate => q 0) (fun q => q 1) (fun q => q 2) r
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).analyticAt r)
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).analyticAt r)
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).analyticAt r)

theorem actual_signed_mounted_berry_projection (S : SpectralPort ι)
    (r X Y : MountedSignedCoordinate) :
    let V := actualSignedMountedPort S
    let W_X := fderiv ℝ V r X
    let W_Y := fderiv ℝ V r Y
    let Q := (1:Matrix (ι×Copy) (ι×Copy) ℝ)-V r*(V r)ᵀ
    mountedBerryCurvature V r X Y=W_Xᵀ*Q*W_Y-W_Yᵀ*Q*W_X :=
  mountedBerryCurvature_eq_projection _ r X Y (actual_signed_mounted_port_analytic S r).contDiffAt
    (fun q => actual_octet_dressed_port_normalized S (q 0) (q 1) (q 2))

#print axioms mounted_differentiated_normalization
#print axioms mountedBerryCurvature_eq_projection
#print axioms actual_signed_mounted_port_analytic
#print axioms actual_signed_mounted_berry_projection
end SAQG.Full.Dynamics
