import Rule30.ForwardLoomCarouselContact

/-! A visit takes exactly 126 elementary commands. The packet
at command 71 exposes bit seven. -/
namespace Rule30.ForwardLoom.Carousel
open HiddenTile.Holly
open Recurrent (frame frame_add)

def station (p : Pair) : Code := send p ++ ([0] ++ getBack p)
def restore (x : Row) (v : Bool) := frame (set (frame x 71) v) 55

variable {x y : Row} {a b c : Bool} {p : Pair}

theorem landed (g : Packet x (load (station p) y) (bits a b c)) :
    Contact (frame x 71) y p a b c := by
  rw [station,load.add,load.add] at g
  have h := Held.step (a:=send p) g
  rw [sendCost] at h
  have z := Held.step (a:=[0]) h
  change Held (frame (frame x 70) 1) (load (getBack p) y)
    (act 0 (apply (send p) (entry (bits a b c)))) at z
  rw [sent _ _ _ _] at z
  rw [show 71=70+1 by decide,frame_add]
  refine ⟨z,?_⟩
  intro r
  subst p
  rw [before _ _ _] at h
  rw [active _ _ _] at z
  cases a
  · exact z.word
  · exact extend h

theorem Contact.sentHome (h : Contact x y p a b c) :
    Packet (frame x 55) y (bits a b c) := by
  have v := Held.step h.held
  rw [backCost,back _ _ _ _] at v
  exact v

theorem passthrough (g : Packet x (load (station p) y) (bits a b c)) :
    Packet (frame x 126) y (bits a b c) := by
  rw [show 126=71+55 by decide,frame_add]
  exact (landed g).sentHome

theorem overwrite (g : Packet x (load (station (slot b c)) y) (bits a b c)) (v : Bool) :
    Packet (restore x v) y (bits v b c) :=
  ((landed g).replace v).sentHome

theorem see (g : Packet x (load (station p) y) (bits a b c)) :
    run x 923 (-419)=a := (landed g).read

end Rule30.ForwardLoom.Carousel
