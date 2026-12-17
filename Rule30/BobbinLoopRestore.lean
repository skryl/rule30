import Rule30.BobbinLoopRelay

/-!
Correct the last Y bit while leaving both other changed sites
untouched. The correction restores the live route at the next
stationary reset. Leaving the bit high enters the zero route.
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
open Two.Feedback.Control.Dense (Steps)

private def revised (b : Bool) :=
  let u := evolve (evolve (Ring.packet 8) 1 ^^^ 2^31) 1
  if b then u else u ^^^ 2^29

private def path (b : Bool) : Steps := if b then
  [(30,"33331"),(30,"33331"),(29,"33133"),(30,"33313"),(30,"33331"),
   (29,"33313"),(30,"33133"),(30,"13333"),(30,"33313"),(30,"33331"),
   (30,"33313"),(30,"33313"),(30,"33331"),(30,"33331"),(29,"33133")]
  else
  [(30,"33331"),(30,"33313"),(29,"33133"),(29,"33331"),(30,"33313"),
   (30,"33331"),(30,"33313"),(30,"33313"),(30,"33331"),(30,"33331"),
   (30,"33331"),(30,"13333"),(30,"33313"),(30,"33331"),(30,"33313")]

private def bits (b : Bool) := if b then 290528114 else 833385330
private def send (b : Bool) : Value := if b then 4 else 6

variable {x y : Row} {n : Nat} (b : Bool)

private theorem relaySignal (g : Round x 3 false y) :
    Has (bridge x true b) 2533 45 (revised b) := by
  have u := highChunk g
  have d : ∀ i : Fin 45,(revised b).testBit i.val=
      (if i.val=29 then b else (evolve (evolve (Ring.packet 8) 1 ^^^ 2^31) 1).testBit i.val) := by
    cases b <;> decide +kernel
  intro i l
  simp only [bridge,choose,Hub.replace,show (2533:Int)+↑i=2562 ↔ i=29 by omega,←u i l]
  exact d ⟨i,l⟩

private theorem firstCheck :
    Stride.checkSteps (bits b) 31 45 (revised b) (Stride.parse "33113")=true := by
  cases b <;> decide +kernel

private theorem settledCheck :
    check (Four.span (Ring.code (items (send b)))) (shell (Ring.code (items (send b))))
      (List.replicate 15 431285) (path b) 31 (bits b)=true := by
  cases b <;> decide +kernel

private theorem start (g : Round x 3 false y) :
    Stored (view (run (bridge x true b) 11) 2544)
      (carry 15 (Ring.finish false (back false y))) 31 (bits b) := by
  refine ⟨?_,?_⟩
  · have u := received g
    intro i l
    have h := u.base i l
    rw [←h,view,view]
    apply light_cone
    intro j _ hj
    rw [bridge,choose,Hub.replace,if_neg (by omega),choose,Hub.replace,if_neg (by omega),
      ←normal g]
    apply Eq.symm
    apply Decidable.byContradiction
    intro h
    have := (fanout g j).mp h
    omega
  have a := Stride.sound (relaySignal b g) (firstCheck b)
  rw [show Stride.elapsed (Stride.parse "33113")=11 by rfl] at a
  intro i l
  rw [a i l,view]
  congr 1 <;> omega

private theorem restores (g : Round x 3 false y) :
    Packet (run (bridge x true b) 5523) y (Station.next false (send b)) := by
  have a : guard 431285=true := by have z := advanceSafe;simpa [advance] using z
  have s : (List.replicate 15 431285).all guard=true := by simp [a]
  have h := route (y:=Ring.finish false (back false y)) s (start b g) (settledCheck b)
  have q := Ring.selected (y:=back false y) (op:=false) (i:=items (send b)) h
  rw [(routed false (send b)).1] at q
  have z := emit (y:=endTape false y) (routed false (send b)).2 q
  have d := Held.step (a:=afterGate false) (y:=y) z
  rw [afterAction,afterCost,if_neg (by decide),←frame_add,←frame_add,←frame_add,
    List.length_replicate,show 15+(Ring.startSteps false+83+(28+289))=424 by rfl] at d
  have e : frame (view (run (bridge x true b) 11) 2544) 424=
      run (bridge x true b) 5523 := by
    funext j
    rw [frame,HiddenTile.Fir.view_run,←run_add,view]
    congr 1 <;> omega
  rw [e] at d
  exact d

theorem backToRing (g : Station.Ready x repeatN n 3) (a : Bool) :
    Station.Ready (run (bridge x a b) 5523) repeatN (n+1) (if b then 4 else 1) := by
  cases a
  · rw [bridge,normal g.round]
    exact reset g b
  have z : Station.next false (send b)=(if b then 4 else 1) := by cases b <;> rfl
  rw [←z]
  exact restores b g.round

end Rule30.ForwardLoom.Bobbin.Loop
