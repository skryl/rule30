import Rule30.ForwardLoomBraidBell110EastIdle

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)

open Cert (detector)
variable {x : Row}

theorem selectIdle : ∀e : Fin 2,Relay.test op 8 8 87 24 e.val=true := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem consumeIdle : ∀e : Fin 256,Relay.test Bell110.send 8 8 24 16 e.val=true := by
  decide +kernel

theorem Idle.gate (h : Idle x) :
    LeftEq (run x 10062) (Bell110.send.load deck) ∧ Has (run x 10062) 0 8 24 := by
  obtain ⟨cmd,k⟩ := readied safe (y:=Bell110.send.load deck) h.front.1
  have z := Relay.act (k:=1) cmd h.front.2 (by decide) selectIdle
  have e : op.turn (face x)=run x 10062 := by
    funext i
    change run (face x) 7 (i+7-13)=run x 10062 i
    rw [face,view_run,←run_add,view]
    congr 1 <;> omega
  rw [e] at z k
  exact ⟨k,z⟩

theorem Idle.next (h : Idle x) : Idle (run x period) := by
  obtain ⟨cmd,k⟩ := readied Bell110.safeSend (y:=deck) h.gate.1
  have z := Relay.act (k:=8) cmd h.gate.2 (by decide) consumeIdle
  have e : Bell110.send.turn (run x 10062)=view (run x period) (-9) := by
    funext i
    change run (run x 10062) 17 (i+17-26)=run x period (-9+i)
    rw [←run_add,show i+17-26= -9+i by omega]
    rfl
  rw [e] at z k
  exact ⟨k,z⟩

theorem Idle.forever (h : Idle x) (k : Nat) : Idle (run x (period*k)) := by
  induction k with
  | zero => simpa [run] using h
  | succ k ih => rw [Nat.mul_succ,run_add];exact ih.next

theorem Idle.closed (h : Idle x) (k : Nat) : run x (period*k+10055) 6=true := by
  rw [run_add]
  exact ((h.forever k).front.2 0 (by decide)).symm

end Rule30.ForwardLoom.Braid.Bell110Dock.East
