import Rule30.BobbinLoopSettle

/-!
Both rows resume the same stationary return. A true final marker
cell enters the all-zero state. A false one returns the live Z state.
-/
namespace Rule30.ForwardLoom.Bobbin.Loop
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Ivy.Bud (Stored check)
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Four
open HiddenTile.Holly.Home.Four.Station
open HiddenTile.Fir (view)
open Recurrent (frame frame_add)
open Rule30.Packet (Has evolve)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 1400000

variable {x y : Row} {n : Nat}

theorem outlet (g : Round x 3 false y) :
    Packet (view (run (choose (moment x) true) 1766) 1734)
      (endTape false y) (routeOut 4) := by
  have a := Ring.selected (settled g)
  rw [(routed false 4).1] at a
  have z := emit (y:=endTape false y) (routed false 4).2 a
  rw [←frame_add,←frame_add,show 15+(Ring.startSteps false+83+28)=135 by rfl] at z
  have e : frame (view (run (choose (moment x) true) 11) 2544) 135=
      view (run (choose (moment x) true) 1766) 1734 := by
    funext j
    rw [frame,HiddenTile.Fir.view_run,←run_add,view,view]
    congr 1 <;> omega
  rw [e] at z
  exact z

theorem returnTrue (g : Round x 3 false y) :
    Packet (run (choose (moment x) true) 5523) y 4 := by
  have a := Held.step (a:=afterGate false) (y:=y) (outlet g)
  rw [afterAction,afterCost,if_neg (by decide)] at a
  have e : frame (view (run (choose (moment x) true) 1766) 1734) 289=
      run (choose (moment x) true) 5523 := by
    funext j
    rw [frame,HiddenTile.Fir.view_run,←run_add,view]
    congr 1 <;> omega
  rw [e] at a
  exact a

theorem reset (g : Station.Ready x repeatN n 3) (b : Bool) :
    Station.Ready (run (choose (moment x) b) 5523) repeatN (n+1) (if b then 4 else 1) := by
  have u : Round x 3 false (deck repeatN (n+1)) := g.round
  cases b
  · rw [quiet u,moment,←run_add]
    exact u.returns
  exact returnTrue u

theorem beforeRestart {z : Row} {p : Program} {i : Value} {s t : Nat}
    (g : Station.Ready (run z s) p n i) (l : s≤16780) (a : t<s) :
    ¬found z t := by
  intro h
  let d := s+965-t
  have e : t+d=s+anchor 0 := by unfold d anchor;omega
  apply conflict (label (state (maps p) n i 0)) (d:=d) (by unfold d;omega)
  · intro j
    rw [←h _ (by unfold d;omega),←Nat.add_assoc,e,Nat.add_assoc,run_add,g.hears _ _ (by omega)]
  intro _
  rw [←h _ (by unfold d;omega),show t+(d-63)=s+902 by unfold d;omega,run_add]
  exact g.round.blank

end Rule30.ForwardLoom.Bobbin.Loop
