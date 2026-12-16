import Rule30.PentaTollRun

/-! An 18-cell command followed by an ordinary 19-cell command
permutes three of the five states and fixes the other two. Three
uses recover every state and save the three cells needed for
stationary return with ordinary devices. -/
namespace Rule30.Penta.Toll
open Rule30.HiddenTile.Ivy.Bud (Stored check)
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Five (Held packet State)
open Packet Stride Plan.Packed Routing
set_option Elab.async false
set_option maxRecDepth 5000
variable {x y : Row} {a : State} {k : Nat}

def skewKey : Op := ⟨13,18,136166,9⟩
def skewTail := [140453]
def skew (y : Row) := skewKey.load (Dense.load skewTail y)
def skewState (a : State) : State := [2,1,4,3,0][a.val]!
def cut (a : State) := [7,8,8,9,10][a.val]!
def way (a : State) := ["13333","13333","13333","13333","31333"][a.val]!
def again (a : State) : Dense.Steps := [
  [(9,"13333")],[(10,"33313")],[(9,"13333")],[(8,"13333")],[(13,"31333")]][a.val]!

theorem skewGuard : skewKey.Safe := by
  constructor
  · change 9≤13;decide
  · change 18≤18;decide
  change ∀i : Fin 1,∀j : Fin 256,skewKey.guard i.val j.val=true
  decide +kernel

theorem skewLast : skewTail.all Dense.safe=true := by decide +kernel

theorem skewCheck (a : State) :
    elapsed (parse (way a))=skewKey.ticks ∧
    checkSteps (mixed skewKey (packet a)) (cut a) (skewKey.width+8)
      (join 1 skewKey.width skewKey.bits (packet a)) (parse (way a))=true ∧
    check 8 (packet (skewState a)) skewTail (again a) (cut a)
      (mixed skewKey (packet a))=true := by
  decide +revert +kernel

theorem skewPins (h : Op.Pins x k y) : Op.Pins (skew x) (37+k) (skew y) := by
  rw [show 37+k=18+(19+k) by omega]
  exact Op.preserve skewGuard (Dense.pins skewLast h)

theorem skewHeld (h : Held x (skew y) a) :
    Held (drift x 26 (-11)) y (skewState a) := by
  obtain ⟨b,c,d⟩ := skewCheck a
  have r : Stored x (skewKey.load (Dense.load skewTail y)) 8 (packet a) := ⟨h.base,h.data⟩
  have q := Stored.route (y:=y) skewLast (send skewGuard r b c) d
  rw [frame,more] at q
  exact ⟨q.base,q.word⟩

theorem triple (h : Held x (skew (skew (skew y))) a) :
    Held (drift x 78 (-33)) y a := by
  have q := skewHeld (skewHeld (skewHeld h))
  rw [more,more,((by decide +kernel : ∀s : State,skewState (skewState (skewState s))=s) a)] at q
  exact q

end Rule30.Penta.Toll
