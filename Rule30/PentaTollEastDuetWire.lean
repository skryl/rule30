import Rule30.PentaTollEastDuetTurn

namespace Rule30.Penta.Toll.East.Duet
open HiddenTile
open HiddenTile.Holly.Home (wait cover size sample Contact port)
open Two.Feedback.Five (State Held packet)
open Plan.Packed (join)
open Rule30.Packet (Has agree evolve)
open Routing.Op (LeftEq)
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8500

/-! Mix standard and open receivers freely in the same
western program. The first k controls fix the next 69537k sites. -/

open HiddenTile.Holly.Home (rail date batchSame outgoing Launch cold)
open Routing.Op (Pins)
open Fir (view)

theorem armSame {x y : Row} {i : Int} (n : Nat)
    (h : ∀k,i+833+9*↑n≤k → k<0 → x k=y k) :
    arm n x i=arm n y i := by
  rw [arm,arm]
  split
  · apply Birch.sameUnder _ _ _ _ (by omega)
    intro j p _
    rw [target,target,view,view,panel,panel]
    split
    · rw [bottom,bottom]
      apply Birch.sameUnder _ _ _ _ (by omega)
      intro t b c
      rw [view,view]
      apply h _ (by unfold rail at b;omega) (by omega)
    rfl
  rfl

theorem count : keys.length=9 := rfl

theorem launchSame {x y : Row} {j : Int} (l : j<0)
    (h : ∀a,j+54527≤a → a<0 → x a=y a) : flight x j=flight y j := by
  rw [flight,flight,Launch,Launch]
  apply batchSame Holly.Home.send outgoing l
  intro a b _
  change j+19*↑(25:Nat)≤a at b
  rw [cold,cold]
  split
  · apply Birch.sameUnder _ _ _ _ (by omega)
    intro t u _
    rw [view,view]
    apply armSame 5752
    intro s q r
    apply batchSame keys shield r
    intro c d e
    rw [count] at d
    exact h c (by omega) e
  rfl

theorem supplyPins {x y : Row} {n : Nat} (q : Slot) (g : Pins x n y) :
    Pins (circuit q x) (69537+n) (circuit q y) := by
  have z : Pins (flight x) (54527+n) (flight y) := by
    intro j l u
    exact launchSame u (fun i a b => g i (by omega) b)
  rw [show 69537+n=14912+(98+(54527+n)) by omega]
  exact q.guard (gatePins z)

/-! An extensible card interface. A turn with a proved fixed
consumption and a proved physical update law may be interleaved
with any other such turn. -/

structure Card where
  load : Row → Row
  update : Register → Row → Register
  application : ∀{x y a}, Held x (load y) a →
    Held (run x Holly.Home.period) y (update a x)
  same : ∀{x y n}, Pins x n y → Pins (load x) (69537+n) (load y)

def previous (p : Quartet.Card) : Card where
  load := Quartet.load p
  update := Quartet.update p
  application := Quartet.application (p:=p)
  same := Quartet.same p

def listen : Card where
  load := circuit Quartet.reset
  update := fun _ x => destination (sensor x)
  application := fun {_x _y a} h => round (Quartet.erased a) h
  same := supplyPins Quartet.reset

end Rule30.Penta.Toll.East.Duet
