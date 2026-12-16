import Rule30.PentaTollEyeEntry

/-! The new receiver is an alternative ending of a Toll turn.
Its input is on the same ordinary orbit, 344 ticks before the
stationary packet reappears. -/
namespace Rule30.Penta.Toll.Eye
open Rule30.HiddenTile
open Holly.Home (Launch label period send outgoing cold batchSame rail)
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Five (Held)
open Routing.Op (Pins)
set_option Elab.async false

def flight (y : Row) := Launch (arm (endTape y))
def Boarding (x y : Row) (q : Bool) := Holly.Packet x (flight y) (seat (launchState q))
def channel (x : Row) := run x 69193 220
def lateral (x : Row) := run x 58923 4960

theorem maps (q : Bool) : label (seat (launchState q))=delay q := by cases q <;> decide

variable {x y : Row} {q : Bool}

theorem Boarding.takeoff (g : Boarding x y q) : Sent (Holly.Home.start x) q (endTape y) := by
  obtain ⟨a,b⟩ := Holly.Home.launch (y:=arm (endTape y)) g
  rw [maps] at b
  exact ⟨a,b⟩

theorem pulls (x : Row) :
    run (Holly.Home.start x) 57958 5750=lateral x ∧
    drift (Holly.Home.start x) 58302 5530=drift x 59267 4740 := by
  change run (Fir.view (run x 965) (-790)) 57958 5750=lateral x ∧
    drift (drift x 965 (-790)) 58302 5530=_
  rw [Fir.view_run,←run_add,more]
  exact ⟨rfl,rfl⟩

theorem Boarding.returned (g : Boarding x y q) :
    Held (drift x 59267 4740) y (state q (lateral x)) := by
  have a := g.takeoff.ingress
  rwa [(pulls x).1,(pulls x).2] at a

theorem arrival (g : Boarding (drift x 10270 (-4740)) y q) :
    Held (run x period) y (state q (channel x)) := by
  have a := g.returned
  rw [more,show (-4740:Int)+4740=0 by decide,origin,lateral,drift,Fir.view_run,←run_add] at a
  exact a

theorem endPins {n : Nat} (g : Pins x n y) :
    Pins (endTape x) (285+n) (endTape y) := by
  have e : Pins (Five.load clocks x) (228+n) (Five.load clocks y) := by
    have h := Five.safe false
    rw [show 228+n=57+(57+(57+(57+n))) by omega]
    exact Dense.pins h (Dense.pins h (Dense.pins h (Dense.pins h g)))
  rw [show 285+n=57+(228+n) by omega]
  exact Dense.pins safe e

theorem armSame {i : Int} (h : ∀k,i+52487≤k → k<0 → x k=y k) :
    arm x i=arm y i := by
  rw [arm,arm]
  split
  · apply Birch.sameUnder _ _ _ _ (by omega)
    intro j p _
    rw [target,target,Fir.view,Fir.view,panel,panel]
    split
    · rw [bottom,bottom]
      apply Birch.sameUnder _ _ _ _ (by omega)
      intro t b c
      rw [Fir.view,Fir.view]
      apply h _ (by unfold rail at b;omega) (by omega)
    rfl
  rfl

theorem guard {n : Nat} (g : Pins x n y) : Pins (flight x) (54527+n) (flight y) := by
  intro j l u
  rw [flight,flight,Launch,Launch]
  apply batchSame Holly.Home.send outgoing u
  intro a b _
  change j+19*↑(25:Nat)≤a at b
  rw [cold,cold]
  split
  · apply Birch.sameUnder _ _ _ _ (by omega)
    intro t p _
    rw [Fir.view,Fir.view]
    apply armSame
    intro s q r
    exact endPins g s (by omega) r
  rfl

end Rule30.Penta.Toll.Eye
