import Rule30.ForwardLoomBraidBell110LinkControl

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East.Link
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)
open Holly.Home (low pulse label rail)
open Rotor.Front.Pair.Compass (stock)

def byte (b : Bool) := if b then 255 else 95
def token (b : Bool) := if b then 0 else 432

theorem testFinal : ∀a b c : Bool,∀u : Fin 16,
    Relay.test finalOp 5 8 (input a b c) (byte (mux a b c)) u.val=true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem testSend : ∀b : Bool,∀u : Fin 512,
    Relay.test Bell110.send 8 9 (byte b) (token b) u.val=true := by decide +kernel

variable {x : Row} {b : Bool}

theorem Station.opening (g : Station x false) : Round x true hold :=
  ⟨g.1,g.2.1,g.2.2.1 rfl⟩

theorem Station.again (g : Station x false) (q : read (face x)=false) :
    Station (run x period) true := by
  have e := g.opening.next
  rw [q] at e
  exact ⟨e.1,e.2.1,fun _ => e.2.2,fun h => nomatch h⟩

theorem Station.output (g : Station x true) :
    LeftEq (run x 10062) (Bell110.send.load pause) ∧
    Has (run x 10062) 0 8 (byte (read (face x))) := by
  obtain ⟨cmd,k⟩ := readied safeFinal (y:=Bell110.send.load pause) g.front.1
  have z := Relay.act (k:=4) cmd (packet g.front.2) (by decide) (testFinal _ _ _)
  have e : finalOp.turn (face x)=run x 10062 := by
    funext i
    change run (face x) 7 (i+7-13)=run x 10062 i
    rw [face,view_run,←run_add,view]
    congr 1 <;> omega
  rw [e] at z k
  exact ⟨k,z⟩

theorem encoded (g : Has (view x (-9)) 0 9 (token b)) :
    Ready (view x (-9)) (Bell110.stage (result b)) ∧ Bell110.allowed (result b) (x (-1)) := by
  cases b
  · refine ⟨?_,by simp [result,Bell110.allowed]⟩
    intro i l
    have a : ∀k : Fin 8,(176:Nat).testBit k.val=(432:Nat).testBit k.val := by decide
    exact (a ⟨i,l⟩).trans (g i (by omega))
  refine ⟨?_,by intro h;contradiction,fun _ => (g 8 (by decide)).symm⟩
  exact fun i l => g i (by omega)

theorem Station.release (g : Station x true) : End (run x period) (read (face x)) := by
  obtain ⟨cmd,k⟩ := readied Bell110.safeSend (y:=pause) g.output.1
  have z := Relay.act (k:=9) cmd g.output.2 (by decide) (testSend _)
  have e : Bell110.send.turn (run x 10062)=view (run x period) (-9) := by
    funext i
    change run (run x 10062) 17 (i+17-26)=run x period (-9+i)
    rw [←run_add,show i+17-26= -9+i by omega]
    rfl
  rw [e] at z k
  exact ⟨k,encoded z⟩

end Rule30.ForwardLoom.Braid.Bell110Dock.East.Link
