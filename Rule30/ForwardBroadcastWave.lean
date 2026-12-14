import Rule30.ForwardBroadcastSource

/-!
The high output E picks the phase of a growing front. A change of
E alone shifts it by eight ticks. Arbitrary settings of the four
other records give the same phase at the same date.
-/
namespace Rule30.ForwardBroadcast
set_option exponentiation.threshold 500
open RingScan ForwardReach ForwardBalance ForwardSwitch
open ForwardWall (Through Edge flipSite)

def phase (q : Bool) := 8*q.toNat
def tune (q : Bool) := 5376+phase q
def endAt (q : Bool) := 468+2*tune q
def settled (v : Frame) := flow (packet v) 5376=wave (phase v.e)

def context (v : Frame) : ForwardBalance.Context :=
  ⟨steps (send v) (tune v.e),endAt v.e⟩

def change (v : Frame) : Frame := {v with e := !v.e}
def keep (v : Frame) : Frame := {v with raw := {v.raw with d := !v.raw.d}}

theorem packet_bits (v : Frame) :
    packet v<2^469 ∧ (packet v).testBit 0=true ∧
    packet (change v)=(packet v ^^^ 2^400) ∧ packet (keep v)=(packet v ^^^ 2^401) := by
  have h : ∀ j : Fin 16, ∀ e : Bool,
      let w : Frame := ⟨bits j.val,e⟩
      packet w<2^469 ∧ (packet w).testBit 0=true ∧
      packet (change w)=(packet w ^^^ 2^400) ∧ packet (keep w)=(packet w ^^^ 2^401) := by
    decide +kernel
  obtain ⟨u,e⟩ := v
  simpa only [decode] using h u.index e

theorem send_edge (v : Frame) : Edge (send v) 468 := by
  refine ⟨(packet_bits v).2.1,?_⟩
  intro i t
  rw [send,put,if_neg (by omega)]

theorem send_leads (v : Frame) : Leading (send v) 468 (packet v) :=
  put_leads _ _ (packet_bits v).1

theorem send_change (v : Frame) : flipSite (send v) 68=send (change v) := by
  funext i
  rw [send,send,(packet_bits v).2.2.1,flipSite,put,put,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases t : i=68
  · subst i
    simp
  simp [t,show 400≠468-i by omega]

theorem send_keep (v : Frame) : flipSite (send v) 67=send (keep v) := by
  funext i
  rw [send,send,(packet_bits v).2.2.2,flipSite,put,put,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases t : i=67
  · subst i
    simp
  simp [t,show 401≠468-i by omega]

set_option maxRecDepth 30000
set_option maxHeartbeats 90000000

theorem reaches (v : Frame) : settled v := by
  obtain ⟨⟨a,b,c,d⟩,e⟩ := v
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;>
    unfold settled <;> decide +kernel

theorem after (v : Frame) (n : Nat) (e : 5376≤n) :
    flow (packet v) n=wave (phase v.e+n) := by
  rw [show n=5376+(n-5376) by omega,flow_add,reaches v,wave_add]
  unfold wave
  exact congrArg (flow ForwardReach.origin) (by omega)

theorem initial (v : Frame) : ForwardBalance.Ready (context v) := by
  have h := (send_leads v).travel (send_edge v) (tune v.e)
  rw [after _ _ (by unfold tune;omega),
    show wave (phase v.e+tune v.e)=signal true by cases v.e <;> rfl] at h
  exact ⟨(send_edge v).march _,by change 29≤endAt v.e;unfold endAt;omega,
    _,h,signal_warm true⟩

theorem source (v : Frame) :
    steps (seed v) (26+tune (message v))=(context (output v)).x := by
  rw [steps_add,launch]
  rfl

end Rule30.ForwardBroadcast
