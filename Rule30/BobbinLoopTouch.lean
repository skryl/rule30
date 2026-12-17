import Rule30.BobbinLoopWindow

/-!
Three local diagnostics on the same six sites. No edit belongs
to the ordinary evolution. Each certificate uses the same western
program and is uniform over arbitrary eastern continuations.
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

inductive Tap where
  | muteZ
  | muteX
  | haltX
  deriving DecidableEq

def Tap.source : Tap → Value
  | .muteZ => 1
  | _ => 0

def Tap.target : Tap → Value
  | .haltX => 5
  | _ => 6

def Tap.site : Tap → Nat
  | .haltX => 2563
  | _ => 2560

def Tap.hit (d : Tap) (x : Row) := Hub.replace (early x) d.site (decide (d=.haltX))
private def old (d : Tap) := evolve (Ring.packet (Ring.code (items d.source))) 1
private def revised (d : Tap) := old d ^^^ 2^(d.site-2532)
private def width : Tap → Nat
  | .haltX => 31
  | _ => 30
private def bits : Tap → Nat
  | .muteZ => 1005444466
  | .muteX => 544363890
  | .haltX => 632946
private def path : Tap → Steps
  | .muteZ =>
    [(30,"33331"),(30,"33331"),(29,"33331"),(30,"33331"),(30,"33133"),(30,"33331"),
     (30,"33313"),(30,"33313"),(30,"33331"),(30,"33331"),(30,"33331"),(30,"13333"),
     (30,"33313"),(30,"33331"),(30,"33313"),(30,"33313"),(30,"33331"),(30,"33331"),
     (29,"33133"),(29,"33331"),(30,"33313"),(30,"33331"),(30,"33313"),(30,"33313")]
  | .muteX =>
    [(30,"33331"),(30,"33313"),(25,"33331"),(26,"33331"),(27,"33331"),(25,"33313"),
     (27,"33331"),(27,"33313"),(29,"33133"),(28,"33331"),(28,"33133"),(26,"33331"),
     (25,"33331"),(26,"33133"),(25,"33331"),(26,"33313"),(28,"33313"),(27,"33331"),
     (29,"31333"),(29,"33331"),(30,"33313"),(30,"33331"),(30,"33313"),(30,"33313")]
  | .haltX =>
    [(26,"33331"),(23,"33331"),(26,"33133"),(25,"33331"),(25,"33331"),(26,"33313"),
     (28,"33313"),(27,"33331"),(29,"31333"),(29,"33331"),(30,"33313"),(30,"33331"),
     (30,"33313"),(30,"33313"),(30,"33331"),(30,"33331"),(30,"33331"),(30,"13333"),
     (30,"33313"),(30,"33331"),(30,"33313"),(30,"33313"),(30,"33331"),(30,"33331")]

private def finalCode (d : Tap) := shiftBy (Ring.code (items d.target)) 9

variable {x y : Row} {d : Tap}

private theorem changed (g : Round x d.source false y) :
    Has (d.hit x) 2532 47 (revised d) := by
  have u : Has (early x) 2532 47 (old d) := by cases d <;> exact launch g
  have b : ∀ i : Fin 47,(revised d).testBit i.val=
      (if 2532+i.val=d.site then decide (d=.haltX) else (old d).testBit i.val) := by
    cases d <;> decide +kernel
  intro i l
  simp only [Tap.hit,Hub.replace,show (2532:Int)+↑i=↑d.site ↔ 2532+i=d.site by omega,←u i l]
  exact b ⟨i,l⟩

private theorem earlyCheck (d : Tap) :
    Stride.checkSteps (bits d) (width d) 47 (revised d) (Stride.parse "3333")=true := by
  cases d <;> decide +kernel

private theorem settledCheck (d : Tap) :
    check (Four.span (finalCode d)) (shell (finalCode d))
      (List.replicate 24 431285) (path d) (width d) (bits d)=true := by
  cases d <;> decide +kernel

private theorem receiveTap (g : Round x d.source false y) :
    Stored (view (run (d.hit x) 12) 2544)
      (carry 24 (Ring.circuit (back false y))) (width d) (bits d) := by
  refine ⟨?_,?_⟩
  · have u : Store (mount x)
        (carry 1 (carry 15 (Ring.finish false (back false y)))) (Ring.code (items d.source)) := by
      rw [←carry_add]
      exact g.ring
    have r := pass (y:=carry 15 (Ring.finish false (back false y))) u
    intro i l
    have h := r.base i l
    rw [frame,mount,HiddenTile.Fir.view_run,←run_add,view,
      show 64012+13*1=64013+12 by rfl,run_add,Ring.finish,←carry_add] at h
    change view (run _ _) _ _=carry (15+Ring.startSteps false) (Ring.circuit (back false y)) i
    rw [←h,view,show (2550:Int)+(i-6*↑(1:Nat))=2544+i by omega]
    apply light_cone
    intro j _ hj
    have c : 2560≤d.site := by cases d <;> decide
    rw [Tap.hit,Hub.replace,if_neg (by omega)]
    rfl
  have a := Stride.sound (changed g) (earlyCheck d)
  rw [show Stride.elapsed (Stride.parse "3333")=12 by rfl] at a
  intro i l
  rw [a i l,view]
  congr 1 <;> omega

theorem Tap.transmit (g : Round x d.source false y) :
    Ring.Stored (frame (view (run (d.hit x) 12) 2544) (24+83))
      (back false y) (items (Station.next false d.target)) := by
  have a : guard 431285=true := by have z := advanceSafe;simpa [advance] using z
  have s : (List.replicate 24 431285).all guard=true := by simp [a]
  rw [frame_add,←(routed false d.target).1]
  have z := route (y:=Ring.circuit (back false y)) s (receiveTap g) (settledCheck d)
  exact Ring.routeCore (i:=items d.target) (y:=back false y) z

end Rule30.ForwardLoom.Bobbin.Loop
