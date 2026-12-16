import Rule30.ForwardLoomBraidBell110DockLink

namespace Rule30.ForwardLoom.Braid.Bell110Dock
open Pulse110 (Phase Holds stored)
open Bell110 (Ready lap)
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly (Value entry data width)
open Routing.Op (LeftEq readied)

open Holly.Home (issue Flight)

abbrev Map := Phase → Phase
def period : Nat := 69936
def carry (f : Map) (y : Row) := outward.load (issue 5785 (lift f) (inward.load y))
def turn (f : Map) (y : Row) := Bell110.instruction (carry f y)
def landed (x : Row) := view (run x 69897) 18

variable {x y : Row} {s : Phase} {f : Map}

theorem into (l : LeftEq x (outward.load y)) (h : Ready x s) :
    Holly.Packet (view (run x 18) (-10)) y (enter s) := by
  obtain ⟨cmd,k⟩ := readied safeOut l
  have eq : outward.turn x=view (run x 18) (-10) := by
    funext i
    change run x 18 (i+18-28)=run x 18 (-10+i)
    congr 1
    omega
  rw [←eq]
  exact ⟨k,Relay.act (k:=11) cmd h (by cases s <;> decide) (outTable s)⟩

theorem back (h : Holly.Packet x (inward.load y) (exitPort s)) :
    let r := view (run x 12) (-5)
    LeftEq r y ∧ Ready r s := by
  obtain ⟨cmd,k⟩ := readied safeIn h.base
  have eq : inward.turn x=view (run x 12) (-5) := by
    funext i
    change run x 12 (i+12-17)=run x 12 (-5+i)
    congr 1
    omega
  dsimp only
  rw [←eq]
  exact ⟨k,Relay.act (k:=6) cmd h.word (by cases s <;> decide) (inTable s)⟩

theorem carried (l : LeftEq x (carry f y)) (h : Ready x s) :
    LeftEq (landed x) y ∧ Ready (landed x) (f s) := by
  have start : Flight (view (run x 18) (-10)) 5785 (enter s) (lift f) (inward.load y) :=
    ⟨by decide,into l h⟩
  have finish := start.output
  rw [lifted] at finish
  change Holly.Packet (view (run (view (run x 18) (-10)) 69867) 33)
    (inward.load y) (exitPort (f s)) at finish
  have result := back finish
  have e : view (run (view (run (view (run x 18) (-10)) 69867) 33) 12) (-5)=landed x := by
    funext i
    rw [view_run,view_run,←run_add,view_run,←run_add,landed,view,view,view,view]
    congr 1 <;> omega
  dsimp only at result
  rwa [e] at result

theorem lapTime (x : Row) : landed (Bell110.next x)=run x period := by
  funext i
  rw [landed,Bell110.next,view_run,←run_add,view,view,period]
  congr 1 <;> omega

theorem returned (l : LeftEq x (turn f y)) (h : Ready x s) :
    LeftEq (run x period) y ∧ Ready (run x period) (f (lap s)) := by
  obtain ⟨n,r⟩ := Bell110.regenerate (y:=carry f y) l h
  have z := carried (f:=f) (y:=y) n r
  rwa [lapTime] at z

end Rule30.ForwardLoom.Braid.Bell110Dock
