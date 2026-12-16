import Rule30.CouplerBadgeOrbit

/-! Each symbol uses three new physical sites, all low except
the one reserved for the symbol. Sites farther west are free. -/
namespace Rule30.Coupler.Badge
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Ruler (frame)
open QueueVeto.Stride (density oddPart)
set_option maxHeartbeats 340000
set_option maxRecDepth 5200
set_option Elab.async false

def slot (s : Word) (b : Bool) : Word :=
  s ++ [decide (0=place s) && b,decide (1=place s) && b,decide (2=place s) && b]

theorem length (s : Word) (b : Bool) : (slot s b).length=s.length+3 := by
  rw [slot,List.length_append]
  rfl

theorem range (s : Word) : s.length<index s ∧ index s≤s.length+3 := by
  have := limit s
  unfold index
  omega

theorem inherits (s v : Word) : Holds (top (s++v)) s := by
  intro i l
  by_cases g : i=0
  · rw [g,high,high]
  rw [top,top,List.length_append,if_neg (by omega : ¬(i=0 ∨ i= -↑(s.length+v.length:Nat)-4)),
    if_neg (by omega : ¬(i=0 ∨ i= -↑s.length-4))]
  by_cases e : i<0
  · rw [if_pos e,if_pos e,List.getElem?_append_left (by omega)]
  rw [if_neg e,if_neg e]

theorem pins (s : Word) (b : Bool) (j : Nat) (e : j≤place s) :
    top (slot s b) (-↑s.length-1-↑j)=(decide (j=place s) && b) := by
  have p := limit s
  rw [top,length,if_neg (by omega),if_pos (by omega),
    show (-(-↑s.length-1-↑j)-1:Int).toNat=s.length+j by omega,slot,
    List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;>
    rfl

variable {x y : Row} {s : Word} {b : Bool} {u v : Nat}

theorem prior (h : Holds x (slot s b)) (i : Int) (l : -↑(index s)<i) :
    x i=top s i := by
  have r := range s
  rw [h i (by rw [length];omega)]
  by_cases z : -↑s.length≤i
  · exact inherits s _ i z
  let j := (-i-1-↑s.length).toNat
  have a : j<place s := by unfold index at l;unfold j;omega
  rw [show i= -↑s.length-1-↑j by unfold j;omega,pins _ _ _ (by omega),
    decide_eq_false (by omega : j≠place s),Bool.false_and]
  have p := limit s
  rw [top,if_neg (by omega),if_pos (by omega),List.getElem?_eq_none (by omega)]
  rfl

theorem data (h : Holds x (slot s b)) : x (-↑(index s))=b := by
  have r := range s
  rw [h _ (by rw [length];omega),show -↑(index s)= -↑s.length-1-↑(place s) by unfold index;omega,
    pins _ _ _ (Nat.le_refl _),decide_eq_true rfl,Bool.true_and]

theorem low (h : Holds x (slot s false)) : same x (top s) (index s) := by
  intro i l
  by_cases e : i= -↑(index s)
  · have r := range s
    rw [e,data h,top,if_neg (by omega),if_pos (by omega),List.getElem?_eq_none (by omega)]
    rfl
  exact prior h _ (by omega)

theorem charged (h : Holds x (slot s true)) : Rightmost x (top s) (-↑(index s)) := by
  refine ⟨?_,prior h⟩
  have r := range s
  rw [data h,top,if_neg (by omega),if_pos (by omega),List.getElem?_eq_none (by omega)]
  decide

theorem agree {c : Bool} (g : 1≤s.length) (h : Holds x (slot s b)) (l : Holds y (slot s c))
    (q : same (frame x u) (frame y v) (s.length+3)) : b=c := by
  have r := q.shrink (range s).2
  cases b <;> cases c
  · rfl
  · exact False.elim (separate g (low h) (charged l) r)
  · exact False.elim (separate g (low l) (charged h) r.symm)
  rfl

end Rule30.Coupler.Badge
