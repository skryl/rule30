import Rule30.CyclicScanHornRefeedCycle
import Rule30.ForwardLoomCarouselContact

/-! A further ten-cell writable output on every other visit of the surviving cycle. It uses a different return and the same site seven, with reversed polarity. -/
namespace Rule30.CyclicScan.Horn.Encore
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine
open Refeed
set_option Elab.async false

open HiddenTile.Fir (view)
open HiddenTile.Ivy.Bud (Stored)
open Recurrent (frame frame_add)

variable {x y : Row} {a : Bool}

private theorem done (x : Row) :
    frame (view (run (frame x 1) (1847+10*1031+13*(landing false).length))
      (↑(1031:Nat)-971-6*↑(landing false).length)) 4=run x period := by
  have q : frame x 1=view (run x (13*1)) (-6*↑(1:Nat)) := by
    funext j
    rw [frame,view]
    congr 1 <;> omega
  funext j
  rw [q,frame,HiddenTile.Fir.view_run,←run_add,HiddenTile.Fir.view_run,←run_add,view,view]
  rw [show (landing false).length=5 by rfl]
  unfold period
  congr 1 <;> omega

theorem dead (h : Held x (turn (opcode 1) y) 6) :
    Stored (run x period) y 10 643 := by
  have f : Flight false (frame x 1) 1031 7 (load [0,0,0,0] y) :=
    ⟨by decide,Held.step (a:=[0]) (y:=issue false 1031 (load [0,0,0,0] y)) h⟩
  have u := Held.step (a:=[0,0,0]) (i:=5) (y:=load [0] y) f.read
  have t := ForwardLoom.Carousel.extend u
  change Rule30.Packet.Has (frame (frame _ 3) 1) 0 10 643 at t
  rw [←frame_add,show 3+1=4 by rfl,done] at t
  exact ⟨(Home.Nine.returned h).base,t⟩

theorem transfer (h : Held x (turn (opcode 1) y) (effect (opcode 5) (final a false))) :
    Stored (run x period) y 10 (box (!a)) := by
  cases a
  · exact dead h
  exact Home.Nine.returned h

end Rule30.CyclicScan.Horn.Encore
