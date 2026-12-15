import Rule30.Quad.GliderFetchOrbit

/-! A separate diagnostic. Restoring just the lower control operand
at the selected visit reverses the address of the next write. -/
namespace Rule30.Quad.Glider.Fetch
open Ruler
open Branch (Block)
open Tally (program deck elapsed tail Machine)
open Threshold (source top edge)

def restore (x : Row) (t : Nat) := Courier.set (run x (t+1035)) (-423) true

def startRay (w : Block) (i : Nat) := source w.length-5048*↑i
def virtual (w : Block) (i t : Nat) := Tally.request (frame (top w) t) (startRay w i)

structure Redirect (x : Row) (r : Record) : Prop where
  answer : run x 67 (-388)=true
  upper : run x 3910 (-1560)=r.c
  lower : run x 3910 (-1561)=(!r.d)
  reads : run x 3911 (-1561)=(r.c && r.d)

variable {x y : Row} {j b : Int} {w : Block} {i t : Nat} {r : Record}

private theorem shifted (h : ∀ k : Int,j≤k → x k=y (k+b)) (s : Nat)
    (k : Int) (e : j≤k) : frame x s k=frame y s (k+b) := by
  induction s generalizing k with
  | zero => rw [origin,origin,h _ e]
  | succ s ih =>
    rw [add,add,Courier.tick,Courier.tick,ih _ e,ih _ (by omega),ih _ (by omega),
      show k+1+b=k+b+1 by omega,show k+2+b=k+b+2 by omega]

theorem editColumns (loc : startRay w i+↑t= -78) (s : Nat)
    (k : Int) (e : edge w.length≤k) :
    frame (virtual w i t) s k=frame (restore (Threshold.seed w) t) s (k+↑(t+1035:Nat)) := by
  apply shifted _ s k e
  intro v hv
  rw [virtual,Tally.request,Courier.set,restore,Courier.set]
  split
  · rw [if_pos (by omega)]
  rw [if_neg (by omega),←add,←Threshold.high _ _ _ hv,frame]

structure Kicked (w : Block) (i t : Nat) : Prop where
  control : frame (virtual w i t) 67 (startRay w i-1412)=true
  ready : Machine (frame (virtual w i t) 2875) (startRay w (i+1)) false
    (deck (tail (program w) (i+1)))

theorem kick (h : Position w i r) (p : r.a=false) (q : r.b=true)
    (e : elapsed (program w) i=t) : Kicked w i t := by
  have a := ((Threshold.machine w).run i).ready
  rw [e] at a
  have f : deck (tail (program w) i) 0=.probe false true := by
    change (program w (i+0)).first=_
    rw [Nat.add_zero,h.head,p,q];rfl
  have g : deck (tail (program w) i) 1=.gain := by
    change (program w (i+0)).second=_
    rw [Nat.add_zero,h.head];rfl
  obtain ⟨_,_,c,_,_,_,d⟩ := a.relay f g
  refine ⟨c,?_⟩
  rw [show 2=2*1 by rfl,Tally.deck_rest,Tally.tail_add,
    show source w.length-5048*↑i-5048=startRay w (i+1) by unfold startRay;omega] at d
  exact d

theorem effect (h : Position w i r) (loc : startRay w i+↑t= -78) (k : Kicked w i t) :
    Redirect (restore (Threshold.seed w) t) r := by
  have f : Tally.Input (frame (virtual w i t) 2875) (startRay w (i+1)-2524) r.c r.d := by
    apply Tally.Input.ofPair
    · have u := k.ready.bank.first
      rw [show deck (tail (program w) (i+1)) 0=.probe r.c r.d by
        change (program w (i+1+0)).first=_
        rw [Nat.add_zero,h.next];rfl] at u
      exact u
    rw [Int.sub_add_cancel]
    exact k.ready.mark
  have g : Tally.Ink (frame (virtual w i t) 3910) (startRay w (i+1)-2524) r.c r.d false := by
    rw [show 3910=2875+1035 by decide,add]
    exact f.idle ⟨22,by decide⟩
  have take {d : Nat} {a j : Int} {v : Bool} (p : frame (virtual w i t) d a=v)
      (lo : edge w.length≤a) (site : a+↑(t+1035:Nat)+↑d=j) :
      run (restore (Threshold.seed w) t) d j=v := by
    rwa [editColumns loc _ _ lo,frame,site] at p
  have z := g.next
  rw [←add] at z
  have b := Threshold.endSlot w.length
  have room := h.room
  have eq : startRay w (i+1)=startRay w i-5048 := by unfold startRay;omega
  have left : edge w.length≤startRay w i-6429 := by unfold startRay;omega
  refine ⟨take k.control (by omega) (by omega),?_,?_,?_⟩
  · simpa using take (j:= -1560) g.upper (by omega) (by omega)
  · simpa using take (j:= -1561) g.lower (by omega) (by omega)
  simpa using take (j:= -1561) z (by omega) (by omega)

end Rule30.Quad.Glider.Fetch
