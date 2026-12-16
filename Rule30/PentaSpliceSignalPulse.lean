import Rule30.PentaSpliceSignalLead

/-! A single generated command width, then a three-way pulse.
Site 7 of the completed pulse reports prior exhaustion. On a
live tape site 5 copies the wire. The two live settings can be
forced by changing only the generated cell. -/
namespace Rule30.Penta.Splice.Signal
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.Two.Feedback.Five (Held packet)
open Packet Stride Plan.Packed Routing Routing.Op
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {b c d : Bool} {s : Option Bool}

def armBit (s : Option Bool) (c : Bool) := s.isSome && c
def tag (s : Option Bool) (c : Bool) := s.map (fun _ => c)

def path (b : Bool) (s : Option Bool) (c : Bool) : Dense.Steps := [
  [(8,"31333"),(9,"13333"),(13,"33133"),(13,"31333")],
  [(7,"31333"),(7,"13333"),(9,"31333"),(8,"13333")],
  [(8,"13333"),(9,"13333"),(13,"33133"),(13,"31333")],
  [(4,"33133"),(7,"13333"),(9,"31333"),(8,"13333")],
  [(5,"13333"),(7,"13333"),(8,"13333"),(8,"13333")],
  [(7,"33313"),(9,"13333"),(10,"13333"),(10,"33133")],
  [(6,"31333"),(6,"13333"),(9,"31333"),(8,"13333")],
  [(11,"13333"),(11,"13333"),(10,"13333"),(10,"33133")],
  [(9,"13333"),(10,"13333"),(12,"13333"),(12,"33133")],
  [(8,"31333"),(9,"31333"),(8,"13333"),(8,"13333")]][5*b.toNat+(if s.isNone then 4 else 2*(s.getD false).toNat+c.toNat)]!

set_option maxHeartbeats 2000000 in
theorem checked (b : Bool) (s : Option Bool) (c : Bool) :
    Five.check (after (tag s c)) (keys b (armBit s c))
      (path b s c) (width b s-3) (born b s >>> 3)=true := by
  cases s <;> decide +revert +kernel

theorem accept (h : Ready x b s y) (c : Bool) :
    Held (Recurrent.frame (set x (armBit s c)) 4) y (after (tag s c)) := by
  obtain ⟨a,g⟩ := fed h (armBit s c)
  exact Five.run_all (qs:=keys b (armBit s c)) (ps:=path b s c)
    (guarded ..) a g (checked b s c)

theorem delivered (h : Ready x b s y) :
    Held (turn x) y (after (tag s (wire b s))) := by
  have g := accept h (wire b s)
  rw [show armBit s (wire b s)=wire b s by cases s <;> rfl,actual h,aligned] at g
  exact g

theorem latch (h : Held x y (before b s)) : x 3=s.isNone :=
  (h.data 3 (by decide)).symm.trans (by rcases s with _|(_|_) <;> cases b <;> decide)

theorem marked (h : Held x y (after s)) : x 7=s.isNone :=
  (h.data 7 (by decide)).symm.trans (by rcases s with _|(_|_) <;> decide)

theorem copied (h : Held x y (after (some c))) : x 5=c :=
  (h.data 5 (by decide)).symm.trans (by cases c <;> decide)

theorem pulse (h : Ready x b (some d) y) :
    run x 13 (-4)=(b || d) ∧ run x 65 (-22)=(b || d) ∧ run x 65 (-20)=false :=
  ⟨query h,copied (delivered h),marked (delivered h)⟩

end Rule30.Penta.Splice.Signal
