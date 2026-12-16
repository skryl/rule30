import Rule30.DoubleRelayBobbinTrackHeddleForkProgram

/-! Packed light-cone checks. The latest positive case reaches turn
229. All negative cases have entered the same closed low field by turn
252. Forcing just the left pin while advancing reaches it in 13 turns. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Fork
open Center.Reverse (word short)
open Ripple (Guard Launch visit fired First)
open Packet
set_option Elab.async false
set_option maxHeartbeats 950000
set_option maxRecDepth 5000

set_option maxRecDepth 80000

def Window (q : Nat) (d : Bool) :=
  q%2^15=0x997a/4 ∧ Ripple.aBit q=true ∧ Ripple.bBit q=d

def Closed (q : Nat) := 2+4*(q%2^34) ∈ Hold.field false 0

def Ports (v : Data) (j : Fin 3) :=
  let d := v j
  let q := operand v j
  (before q).testBit 32=allow d ∧ (after q).testBit 22= !(equal d) ∧
  Window (Link.next q) (equal d) ∧
  (go d=true →
    ((branch q false true)%2^15=0x997a/4 ∧
      Closed (Settle.rounds (branch q false true) 13)) ∧
    ∀a, Window (branch q a false) true)

instance (q : Nat) (d : Bool) : Decidable (Window q d) := by
  unfold Window;infer_instance
instance (q : Nat) : Decidable (Closed q) := by
  unfold Closed;infer_instance
instance (v : Data) (j : Fin 3) : Decidable (Ports v j) := by
  unfold Ports;infer_instance

set_option maxHeartbeats 9000000 in
private theorem check : ∀a b c d e f : Bool,∀j : Fin 3,Live (data a b c d e f) j →
    Ports (data a b c d e f) j := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem checkLow : ∀a b c d e f : Bool,answer (data a b c d e f)=none →
    Closed (Settle.rounds (payload (data a b c d e f)) 252) := by decide +kernel

theorem ports {v : Data} {j : Fin 3} (g : Live v j) : Ports v j := by
  rw [←values v] at g ⊢
  exact check _ _ _ _ _ _ _ g

theorem closed {v : Data} (g : answer v=none) :
    Closed (Settle.rounds (payload v) 252) := by
  rw [←values v] at g ⊢
  exact checkLow _ _ _ _ _ _ g

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Fork
