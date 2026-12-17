import Rule30.BobbinLoopSlice

/-!
A one-site difference at the last bit of Y survives the first
eleven ticks, then the same fifteen turns of the carrier restore
a legal packet. The proof allows an arbitrary eastern continuation.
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

private def revised := evolve (Ring.packet 8) 2 ^^^ 2^29
private def path : Steps :=
  [(28,"33313"),(30,"33313"),(30,"33313"),(30,"33313"),(30,"33331"),
   (29,"33313"),(30,"33133"),(30,"13333"),(30,"33313"),(30,"33331"),
   (30,"33313"),(30,"33313"),(30,"33331"),(30,"33331"),(29,"33133")]

variable {x y : Row}

private theorem changed (g : Round x 3 false y) :
    Has (choose (moment x) true) 2533 45 revised := by
  have u : Has (moment x) 2533 45 (evolve (Ring.packet 8) 2) := segment g
  have b : ∀ i : Fin 45,revised.testBit i.val=
      (if i.val=29 then true else (evolve (Ring.packet 8) 2).testBit i.val) := by
    decide +kernel
  intro i l
  simp only [choose,Hub.replace,show (2533:Int)+↑i=2562 ↔ i=29 by omega,←u i l]
  exact b ⟨i,l⟩

private theorem firstCheck :
    Stride.checkSteps 154344306 30 45 revised (Stride.parse "33113")=true := by
  decide +kernel

private theorem settledCheck :
    check (Four.span 4) (shell 4) (List.replicate 15 431285) path 30 154344306=true := by
  decide +kernel

theorem received (g : Round x 3 false y) :
    Stored (view (run (choose (moment x) true) 11) 2544)
      (carry 15 (Ring.finish false (back false y))) 30 154344306 := by
  refine ⟨?_,?_⟩
  · have u : Store (mount x)
        (carry 1 (carry 15 (Ring.finish false (back false y)))) 8 := by
      rw [←carry_add]
      exact g.ring
    have d := pass (y:=carry 15 (Ring.finish false (back false y))) u
    intro i l
    have h := d.base i l
    rw [frame,mount,HiddenTile.Fir.view_run,←run_add,view,
      show 64012+13*1=64014+11 by rfl,run_add] at h
    rw [←h,view,show (2550:Int)+(i-6*↑(1:Nat))=2544+i by omega]
    apply light_cone
    intro j _ hj
    rw [choose,Hub.replace,if_neg (by omega)]
    rfl
  have a := Stride.sound (changed g) firstCheck
  rw [show Stride.elapsed (Stride.parse "33113")=11 by rfl] at a
  intro i l
  rw [a i l,view]
  congr 1 <;> omega

theorem settled (g : Round x 3 false y) :
    Ring.Stored (frame (view (run (choose (moment x) true) 11) 2544) 15)
      (Ring.finish false (back false y)) (items 4) := by
  have a : guard 431285=true := by have z := advanceSafe;simpa [advance] using z
  have s : (List.replicate 15 431285).all guard=true := by simp [a]
  exact route s (received g) settledCheck

end Rule30.ForwardLoom.Bobbin.Loop
