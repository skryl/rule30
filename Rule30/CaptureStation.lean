import Rule30.CaptureBridge

/-!
A stationary readout for an arbitrary prescribed source bit. The
right-hand source can continue forever. At the capture tick precisely
one exposed cell enters the readout, and all receiver cells at that
tick are independent of both the bit and the source.
-/
namespace Rule30.Capture
open Ruler
open TritLatch (pulse)

def length (h : Nat) (a : Bool) := Runway.distance (h+15) (!a)
def axis (h : Nat) (a : Bool) := pin (length h a)-↑h
def program (x : Row) (h : Nat) (a : Bool) := rewind x h (receiver (length h a))
def install (x : Row) (h : Nat) (a : Bool) :=
  shift (glue x (program x h a)) (-axis h a)
def time (h : Nat) (a : Bool) := Runway.time (h+15) (!a)

theorem source (x : Row) (h : Nat) (a : Bool) (t : Nat) (i : Int) (hi : 0≤i) :
    run (install x h a) t (axis h a+t+i)=frame x t i := by
  rw [install,translate,shift,show -axis h a+(axis h a+t+i)=i+↑t by omega]
  exact right x _ t i hi

theorem prepared (x : Row) (h : Nat) (a : Bool) :
    run (install x h a) h=armed (frame x h) (length h a) := by
  funext i
  rw [install,translate,armed,shift,shift,show -axis h a+i= -pin (length h a)+i+↑h by
    unfold axis;omega]
  exact congrFun (at_time x h _) _

theorem feeds (x : Row) (h : Nat) (a : Bool) :
    Runway.Linked (run (install x h a) (h+15)) (length h a) (!(frame x h 0)) := by
  rw [run_add,prepared]
  exact linked _ _

theorem fires (x : Row) (h : Nat) (a : Bool) (t : Nat) :
    pulse.fires (run (install x h a) t) ↔
      time h a≤t ∧ (t-time h a)%17=0 ∧ frame x h 0=a := by
  rw [Runway.handoff (a:= !a) (feeds x h a),time]
  simp

theorem eventual (x : Row) (h : Nat) (a : Bool) :
    pulse.eventually (install x h a) ↔ frame x h 0=a := by
  constructor
  · rintro ⟨t,p⟩
    exact ((fires _ _ _ _).mp p).2.2
  intro e
  exact ⟨time h a,(fires _ _ _ _).mpr (by simp [e])⟩

theorem independent (x y : Row) (h : Nat) (a : Bool)
    (i : Int) (hi : i<pin (length h a)) :
    run (install x h a) h i=run (install y h a) h i := by
  rw [prepared,prepared,armed,armed,shift,shift,glue,glue,if_pos (by omega),if_pos (by omega)]

theorem current (x : Row) (h : Nat) (a : Bool) :
    run (install x h a) h (pin (length h a))=frame x h 0 := by
  rw [show pin (length h a)=axis h a+↑h+0 by unfold axis;omega,source _ _ _ _ _ (by decide)]

def change (x : Row) (j : Int) : Row := fun i => if i=j then !x i else x i

theorem altered (x : Row) (h : Nat) (a : Bool) :
    let m := length h a
    let y := run (install x h a) h
    change y (pin m)=armed (change (frame x h) 0) m := by
  funext i
  rw [prepared]
  rw [change,armed,armed,shift,shift,glue,glue]
  by_cases e : i=pin (length h a)
  · rw [e,if_pos rfl,show -pin (length h a)+pin (length h a)=0 by omega];rfl
  rw [if_neg e,change,if_neg (by omega : -pin (length h a)+i≠0)]

theorem opposing (x : Row) (h : Nat) (a : Bool) :
    let z := change x 0
    frame z h 0= !(frame x h 0) ∧
    run (install z h a) h=change (run (install x h a) h) (pin (length h a)) := by
  let z := change x 0
  have r : Rightmost z x 0 := by
    constructor
    · simp [z,change]
    intro i hi
    exact if_neg (by omega)
  have actual := front r h
  have v := Bool.eq_not_of_ne actual.1
  refine ⟨v,?_⟩
  funext i
  by_cases l : i<pin (length h a)
  · rw [change,if_neg (by omega)]
    exact independent _ _ _ _ _ l
  by_cases e : i=pin (length h a)
  · rw [e,change,if_pos rfl,current,current];exact v
  let j := i-pin (length h a)
  have hi : 0<j := by unfold j;omega
  rw [change,if_neg e,show i=axis h a+↑h+j by unfold axis j;omega,
    source _ _ _ _ _ (by omega),source _ _ _ _ _ (by omega)]
  exact actual.2 _ hi

theorem sensitivity (x : Row) (h : Nat) (a : Bool) (t : Nat) :
    let y := run (install x h a) h
    pulse.fires (run (change y (pin (length h a))) t) ↔
      time h a≤h+t ∧ (h+t-time h a)%17=0 ∧ frame x h 0≠a := by
  obtain ⟨v,p⟩ := opposing x h a
  dsimp only
  rw [←p,←run_add,fires,v]
  have m : ∀ u b : Bool, ((!u)=b) ↔ u≠b := by decide
  rw [m]

def margin (h : Nat) (a : Bool) := size (length h a)+143*h

theorem left_tail (x : Row) (h : Nat) (a : Bool) (i : Nat) :
    install x h a (axis h a-↑(margin h a)-1-↑i)=Latched.encode.left.read i := by
  rw [Latched.left_at,install,shift,
    show -axis h a+(axis h a-↑(margin h a)-1-↑i)= -1-↑(margin h a+i:Nat) by omega,left]
  exact (finite (length h a)).rewind x h i

theorem right_tail (x : Row) (h : Nat) (a : Bool) (i : Nat) :
    install x h a (axis h a+↑i)=x i := by
  rw [install,shift,show -axis h a+(axis h a+↑i)=↑i by omega,glue,if_neg (by omega)]

end Rule30.Capture
