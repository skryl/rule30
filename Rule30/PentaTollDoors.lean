import Rule30.PentaTollDrift

/-! A pair of inverse physical adapters between the incoming
Holly labels and all five command packets. Label 4 gives the
Holly detector. It is used for Five state 2. -/
namespace Rule30.Penta.Toll
open Rule30.HiddenTile
open Rule30.HiddenTile.Ivy.Bud (Stored check)
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Five (Held packet State)
open Packet Stride Plan.Packed Routing
set_option Elab.async false
set_option maxRecDepth 5000
variable {x y : Row} {a : State}

def seat (a : State) : Holly.Value := [3,2,4,7,6][a.val]!
def landing (a : State) := Holly.Home.arrive (Holly.Home.label (seat a))

theorem alarm (a : State) : seat a=4 ↔ a=2 := by decide +revert +kernel

def enter := [317125,140453]
def entry (y : Row) := Dense.load enter y
def inPlan (a : State) : Dense.Steps := [
  [(11,"13333"),(10,"13333")],
  [(10,"31333"),(10,"33313")],
  [(13,"31333"),(10,"13333")],
  [(10,"31333"),(11,"31333")],
  [(14,"31333"),(15,"33331")]][a.val]!

theorem inGuard : enter.all Dense.safe=true := by decide +kernel

theorem inCheck (a : State) :
    check 8 (packet a) enter (inPlan a) (Holly.width (Holly.entry (landing a)))
      (Holly.data (Holly.entry (landing a)))=true := by decide +revert +kernel

theorem ingress (h : Holly.Packet x (entry y) (landing a)) :
    Held (drift x 26 (-12)) y a := by
  have z := Stored.route (y:=y) inGuard h (inCheck a)
  rw [frame] at z
  exact ⟨z.base,z.word⟩

def door : Op := ⟨13,22,1120577,11⟩
def exit := [327684,327684,327684,327684]
def gate (y : Row) := door.load (Holly.batch exit y)
def size (a : State) := [12,11,11,11,13][a.val]!
def path (a : State) := ["33313","1133311","13333","13333","33331"][a.val]!
def outPlan (a : State) : Dense.Steps := [
  [(11,"13333"),(11,"13333"),(12,"13333"),(12,"13333")],
  [(10,"13333"),(10,"13333"),(12,"13333"),(11,"13333")],
  [(12,"33313"),(12,"13333"),(13,"33133"),(13,"13333")],
  [(10,"33331"),(11,"13333"),(14,"13333"),(15,"13333")],
  [(14,"13333"),(14,"31333"),(13,"33331"),(13,"33133")]][a.val]!

theorem doorGuard : door.Safe := by
  constructor
  · change 11≤13;decide
  · change 22≤22;decide
  change ∀i : Fin 1,∀j : Fin 16,door.guard i.val j.val=true
  decide +kernel

theorem outGuard : exit.all Holly.guard=true := by
  have g := Holly.safe 0
  change [327684].all Holly.guard=true at g
  simp only [List.all_cons,List.all_nil,Bool.and_true] at g
  simp only [exit,List.all_cons,List.all_nil,g,Bool.and_true]

set_option maxHeartbeats 1500000 in
theorem outCheck (a : State) :
    elapsed (parse (path a))=door.ticks ∧
    checkSteps (mixed door (packet a)) (size a) (door.width+8)
      (join 1 door.width door.bits (packet a)) (parse (path a))=true ∧
    check (Holly.width (Holly.entry (seat a))) (Holly.data (Holly.entry (seat a)))
      exit (outPlan a) (size a) (mixed door (packet a))=true := by
  decide +revert +kernel

theorem egress (h : Held x (gate y) a) :
    Holly.Packet (drift x 65 (-33)) y (seat a) := by
  obtain ⟨b,c,d⟩ := outCheck a
  have r : Stored x (door.load (Holly.batch exit y)) 8 (packet a) := ⟨h.base,h.data⟩
  have q := Holly.route outGuard (send doorGuard r b c) d
  rw [frame,more] at q
  exact q

end Rule30.Penta.Toll
