import Rule30.TrackSpoolSpindleAxleDialMeterCount
import Rule30.TrackSpoolSpindleAxleDialMemory

/-!
At a late edit the phase accumulated before that edit is kept. Only
the unexpired part of the clock proof is needed from the new route.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter
open Ruler (frame)
open Packet (Has trit)
open HiddenTile.Cascade (set)
set_option maxHeartbeats 1400000
set_option maxRecDepth 6900

variable {x v w : Row} {j z : Int} {t s u a : Nat} {b : Bool}

theorem history (h : Holds x j u) (e : Border x j) (y : Row) (a : Nat) :
    Head (frame (install x y j a) u) j (digit (a+u/12)) := by
  have l : 12*(u/12)=u := by have := h.aligned;omega
  have c : Clock (install x y j a) j (u/12) := by
    have g := h
    rw [←l] at g
    intro k d i p
    rw [preserved _ _ _ _ _ _ (by omega)]
    exact g.clock e k d i p
  have s := (installed x y j a).elapsed c
  rwa [l] at s

theorem resume (h : Input x j t b) (e : Agree v x (j-24)) (g : Head v j (digit a)) :
    Branch (frame v t) j (digit (a+t/12)) b := by
  have l : 12*(t/12)=t := by have := h.1.aligned;omega
  have c : Clock v j (t/12) := by
    have q := h.1
    rw [←l] at q
    intro k d i p
    rw [e.front _ _ (by omega)]
    exact q.clock h.2.1 k d i p
  have u := g.elapsed c
  have p := c (t/12) (Nat.le_refl _)
  rw [l] at u p
  apply branch u p
  intro i q
  rw [e.front _ _ (by omega)]
  exact h.2.2 i q

def edit (x : Row) (u : Nat) (z : Int) : Row :=
  set (frame x u) z (!(frame x u z))

theorem joint (e : Agree v x (j-24)) (l : j≤z) :
    Agree (edit v u z) (edit x u z) (j-24) := by
  intro i d
  rw [edit,edit,HiddenTile.Cascade.set,HiddenTile.Cascade.set,
    e.front _ _ d,e.front _ _ (by omega)]

theorem behind (x : Row) (u s : Nat) (z : Int) {i : Int} (r : i+2*↑s<z) :
    frame (edit x u z) s i=frame x (u+s) i := by
  rw [Ruler.add]
  apply light_cone
  intro k _ l
  exact if_neg (by omega)

theorem switch (h : Holds x j (u+s)) (l : Border x j) (r : j+2*↑s≤z)
    (d : Input (frame (edit x u z) s) j t b) (y : Row) (a : Nat) :
    Branch (frame (edit (install x y j a) u z) (s+t)) j (digit (a+(u+s+t)/12)) b := by
  have g := history h l y a
  have m : Head (frame (edit (install x y j a) u z) s) j (digit (a+(u+s)/12)) := by
    intro i p
    rw [behind _ _ _ _ (by omega)]
    exact g i p
  have eq : Agree (install x y j a) x (j-24) := by
    intro i l
    rw [install,if_neg (by omega),if_neg (by omega)]
  rw [Ruler.add,show a+(u+s+t)/12=a+(u+s)/12+t/12 by have := h.aligned;omega]
  exact resume d ((joint eq (by omega)).front s) m

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter
