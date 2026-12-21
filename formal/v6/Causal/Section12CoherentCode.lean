import Causal.Section12CoherentReturn
/-! Two independent flag bits coherently repeated at all 15 genuine link/cut
ports. Encoding, five-factor local gate at each cut, and decoding act on the
entire arbitrary logical superposition, not just on one classical choice. -/
namespace SAQG.Causal.Section12
open Complex
noncomputable section
set_option maxHeartbeats 460000
abbrev Flags:=Bool×Bool
abbrev PortBits:=(Fin 3×Link)→Flags
def repeated (b : Flags) : PortBits := fun _=>b
def centerRead (r : PortBits) : Flags := r (0,.U)
def encodeFlags {X : Type*} [Zero X] (f : Flags→X) (r : PortBits) : X := by
  classical
  exact if repeated (centerRead r)=r then f (centerRead r) else 0
def decodeFlags {X : Type*} (f : PortBits→X) (b : Flags) := f (repeated b)

theorem decode_encode_flags {X : Type*} [Zero X] (f : Flags→X) : decodeFlags (encodeFlags f)=f := by
  funext b;simp [decodeFlags,encodeFlags,centerRead,repeated]
def impulseAt (A B : ℝ) (b : Flags) : ℝ := (if b.1 then A else 0)+(if b.2 then B else 0)
def jointLocal (h A B p : ℝ) (m : LinkData ℝ) (k : Fin 3) (r : PortBits) :=
  localStar h A p m (fun i=>(r (k,i)).1)*localStar h B p m (fun i=>(r (k,i)).2)

theorem local_joint_code (h A B p : ℝ) (m : LinkData ℝ) (k : Fin 3) (b : Flags) :
    jointLocal h A B p m k (repeated b)=chi h (impulseAt A B b*physicalQ p m) := by
  rcases b with ⟨i,j⟩
  unfold jointLocal repeated
  rw [local_star_on_repeated_bit,local_star_on_repeated_bit]
  cases i <;> cases j <;> simp [impulseAt,add_mul,chi_add]

theorem local_gate_on_code (h A B p : ℝ) (m : LinkData ℝ) (k : Fin 3) (f : Flags→Wave12) :
    (fun r=>jointLocal h A B p m k r • encodeFlags f r)=encodeFlags (fun b=>chi h (impulseAt A B b*physicalQ p m)•f b) := by
  classical
  funext r;by_cases z : repeated (centerRead r)=r
  · have v:=(local_joint_code h A B p m k (centerRead r));rw [z] at v;simp [encodeFlags,z,v]
  · simp [encodeFlags,z]

def gatedEcho (h A B t : ℝ) (r : PortBits) (f : Wave12) :=
  hilbertImpulse h (impulsive (impulseAt A B (r (2,.U))) (2*t))
    (hilbertImpulse h (impulsive (-2*impulseAt A B (r (1,.U))) t)
      (hilbertImpulse h (impulsive (impulseAt A B (r (0,.U))) 0) f))

private theorem zero_impulse (h : ℝ) (w : WeylOp ℝ) : hilbertImpulse h w 0=0 := by
  apply norm_eq_zero.mp;rw [hilbertImpulse_norm,norm_zero]

theorem coherent_three_cut_code (h A B t : ℝ) (f : Flags→Wave12) :
    (fun r=>gatedEcho h A B t r (encodeFlags f r))=encodeFlags (fun b=>chi h (-(impulseAt A B b)^2*t)•f b) := by
  classical
  funext r;by_cases z : repeated (centerRead r)=r
  · have E (k : Fin 3) : r (k,.U)=centerRead r := (congrFun z (k,.U)).symm
    unfold gatedEcho;simp only [E,encodeFlags,if_pos z]
    exact three_impulse_hilbert_echo h _ t _
  · simp [gatedEcho,encodeFlags,z,zero_impulse]

theorem decoded_coherent_echo (h A B t : ℝ) (f : Flags→Wave12) :
    decodeFlags (fun r=>gatedEcho h A B t r (encodeFlags f r))=fun b=>chi h (-(impulseAt A B b)^2*t)•f b := by
  rw [coherent_three_cut_code,decode_encode_flags]
#print axioms decode_encode_flags
#print axioms local_gate_on_code
#print axioms coherent_three_cut_code
#print axioms decoded_coherent_echo
end
end SAQG.Causal.Section12
