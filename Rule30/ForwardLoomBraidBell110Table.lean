import Rule30.ForwardLoomBraidBell110Guard

/-! The sender produces the same empty eight-cell word on two
phases, with a different single arm cell. The receiver consumes
that cell exactly as the enabled or ordinary Pulse110 command. -/
namespace Rule30.ForwardLoom.Braid.Bell110
open Packet (agree)
open Plan.Packed (join)
open Trio (laneRun flat free reflect after append broadcast choices)
open Pulse110 (Phase stored step)

def stage : Phase → Phase
  | .high => .low
  | .low => .rise
  | .middle => .high
  | .rise => .low

def lap : Phase → Phase
  | .high => .rise
  | .rise => .middle
  | .middle => .low
  | .low => .high

def pin (s : Phase) (d : Bool) := stored s.data+256*d.toNat
def allowed (s : Phase) (d : Bool) : Prop :=
  (s=.high → d=true) ∧ (s=.rise → d=false)

set_option maxHeartbeats 10000000
set_option maxRecDepth 15000

theorem sent (s : Phase) : ∀e : Fin 256,
    Relay.test send 8 8 (stored s.data) (stored (stage s).data) e.val=true := by
  cases s <;> decide +kernel

theorem high : ∀e : Fin 512,
    Relay.test send 8 9 (stored Phase.high.data) (pin .low true) e.val=true := by
  decide +kernel

theorem rise : ∀e : Fin 512,
    Relay.test send 8 9 (stored Phase.rise.data) (pin .low false) e.val=true := by
  decide +kernel

def checkReceive (x y b : Nat) := agree (256*8)
  (laneRun 256 (join 256 31 (flat 256 receive.bits 31)
    (join 256 9 (flat 256 x 9) (tailBlock 4 b))) 22) (flat 256 y 8)

theorem outputs (s : Phase) : ∀d : Bool,∀b : Fin 16,
    checkReceive (pin s d) (stored (Pulse110.step d s.data)) b.val=true := by
  cases s <;> decide +kernel

theorem received (s : Phase) (d : Bool) (e : Fin 4096) :
    Relay.test receive 9 8 (pin s d) (stored (Pulse110.step d s.data)) e.val=true := by
  have h : e.val%256<256 := by omega
  exact reflect h (after (append h (broadcast h (n:=31) (x:=receive.bits))
    (append h (broadcast h (n:=9) (x:=pin s d)) (block 4 e.val))) 22)
    (outputs s d ⟨e.val/256,by omega⟩)

theorem route {s : Phase} {d : Bool} (h : allowed s d) :
    Pulse110.step d (stage s).data=(lap s).data := by
  rw [Phase.correct]
  cases s <;> cases d <;> first | rfl | simp [allowed] at h

end Rule30.ForwardLoom.Braid.Bell110
