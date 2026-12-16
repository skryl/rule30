import Rule30.ForwardLoomTreadleLine
import Rule30.ForwardLoomCarouselContact

/-! Every phase-zero return reached through the final opcode has
two additional fixed bits. They license an actual one-site edit. -/
namespace Rule30.ForwardLoom.Treadle
open HiddenTile.Holly (Phase Held apply load cost)
open HiddenTile.Fir (view view_run)
open HiddenTile.Holly.Home.Nine
open Recurrent (frame frame_add)
open Rule30.Packet (Has)

variable {x y : Row} {f : Feed} {i : Phase}

theorem extended (g : Held x (turn (opcode 0) y) i) (l : effect (opcode 0) i=0) :
    Has (run x period) 0 10 643 := by
  have a : Flight false x 1031 i (load [0,0,0,0] (load [0] y)) := ⟨by decide,g⟩
  have b := Held.step (a:=[0,0,0,0]) (y:=load [0] y) a.read
  have d : apply [0,0,0,0] (landedPhase false i)=8 :=
    (show ∀p : Phase,effect (opcode 0) p=0 → apply [0,0,0,0] (landedPhase false p)=8
      by decide +kernel) i l
  rw [d] at b
  have h := Carousel.extend b
  change Has (frame (frame (view (run x 12222) 30) 4) 1) 0 10 643 at h
  have e : frame (view (run x 12222) 30) (4+1)=run x period := by
    funext j
    rw [frame,view_run,view,←run_add]
    unfold period
    congr 1 <;> omega
  rwa [←frame_add,e] at h

theorem fromZero (g : Aligned x f 0 i) (k : Nat) (a : f k=opcode 0)
    (l : state f 0 i (k+1)=0) : Has (orbit x (k+1)) 0 10 643 := by
  have b := (g.after k).ready
  rw [Nat.zero_add,a] at b
  rw [state,Nat.zero_add,a] at l
  rw [orbit,Nat.mul_succ,run_add]
  exact extended b l

def lower (x : Row) := Carousel.set x false

theorem repin (g : Held x y 0) (h : Has x 0 10 643) :
    Held (lower x) y 3 := by
  constructor
  · intro j l
    rw [lower,Carousel.set,if_neg (by omega),g.base _ l]
  change Has (lower x) 0 10 515
  intro k l
  have e := (show ∀j : Fin 10,(515:Nat).testBit j.val=
    if j.val=7 then false else (643:Nat).testBit j.val by decide +kernel) ⟨k,l⟩
  simp only at e
  simp only [lower,Carousel.set,show (0:Int)+↑k=7 ↔ k=7 by omega,e,h k l]

end Rule30.ForwardLoom.Treadle
