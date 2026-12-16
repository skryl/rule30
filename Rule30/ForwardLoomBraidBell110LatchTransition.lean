import Rule30.ForwardLoomBraidBell110LatchRamp

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East.Link.Latch
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)
open Holly.Home (low pulse label rail)
open Rotor.Front.Pair.Compass (stock)
set_option maxRecDepth 15000
variable {x y : Row} {b : Bool} {m : Mode}

theorem select (cmd : op.Present x) (h : b=false → header x)
    (k : b=true → Has x 0 8 87) : Has (op.turn x) 0 8 (output b x) := by
  cases b
  · exact Relay.act (k:=2) (m:=8) cmd (fresh (h rfl)) (by decide) (table ⟨_,small x⟩)
  exact Relay.act (k:=2) (m:=8) cmd (k rfl) (by decide) muted

theorem Ramp.gate (h : Ramp x b y) :
    LeftEq (run x 10063) (Bell110.send.load y) ∧
    Has (run x 10063) 0 8 (output b (face x)) := by
  obtain ⟨cmd,k⟩ := readied safe (y:=Bell110.send.load y) h.front
  have e : op.turn (face x)=run x 10063 := by
    funext i
    change run (face x) 8 (i+8-14)=run x 10063 i
    rw [face,view_run,←run_add,view]
    congr 1 <;> omega
  have z := select (b:=b) cmd (fun r => Ramp.packet (r ▸ h)) (fun r => Ramp.closed (r ▸ h))
  rw [e] at z k
  exact ⟨k,z⟩

def encoded (x : Row) (s : Mode) :=
  Has x 0 (if s=.sleep then 8 else 9)
    (match s with | .listen => 256 | .sleep => 16 | .ring => 0)

theorem restored {m : Mode} {x : Row} (g : encoded (view x (-9)) m) : LinkState x m := by
  cases m with
  | listen =>
    refine ⟨?_,fun _ => (g 8 (by decide)).symm,by intro u; contradiction⟩
    have z : ∀j : Fin 8,(0:Nat).testBit j.val=(256:Nat).testBit j.val := by decide
    exact fun i l => (z ⟨i,l⟩).trans (g i (show i<9 by omega))
  | ring =>
    refine ⟨?_,by intro u; contradiction,fun _ => (g 8 (by decide)).symm⟩
    exact fun i l => g i (show i<9 by omega)
  | sleep => exact ⟨g,by simp [phase,Bell110.allowed]⟩

set_option maxHeartbeats 5000000 in
theorem ringing : ∀e : Fin 512,Relay.test Bell110.send 8 9 48 0 e.val=true := by decide +kernel

theorem consume (s : Mode) {x : Row} (cmd : Bell110.send.Present x)
    (h : Has x 0 8 (byte s)) : encoded (Bell110.send.turn x) s := by
  cases s
  · exact Relay.act (k:=9) (m:=9) (v:=256) cmd h (by decide) Bell110.high
  · exact Relay.act (k:=9) (m:=9) (v:=0) cmd h (by decide) ringing
  exact Relay.act (k:=8) (m:=8) (v:=16) cmd h (by decide) (Bell110.sent .low)

theorem deliver (cmd : Bell110.send.Present x)
    (h : Has x 0 8 (output b y)) : encoded (Bell110.send.turn x) (result b y) := by
  cases b
  · exact consume (answer y) cmd h
  exact Relay.act (k:=8) (m:=8) (v:=16) cmd h (by decide) dormant

theorem Ramp.next (h : Ramp x b y) :
    LeftEq (view (run x period) (-9)) y ∧ LinkState (run x period) (result b (face x)) := by
  obtain ⟨cmd,k⟩ := readied Bell110.safeSend h.gate.1
  have e : Bell110.send.turn (run x 10063)=view (run x period) (-9) := by
    funext i
    change run (run x 10063) 17 (i+17-26)=run x period (-9+i)
    rw [←run_add,show i+17-26= -9+i by omega]
    rfl
  have z := deliver cmd h.gate.2
  rw [e] at z k
  exact ⟨k,restored z⟩

theorem Ramp.resume {z : Row} (h : Ramp x b (complete z)) :
    At (run x period) (result b (face x)) z := h.next

end Rule30.ForwardLoom.Braid.Bell110Dock.East.Link.Latch
