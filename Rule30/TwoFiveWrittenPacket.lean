import Rule30.TwoFiveWrittenGate

/-!
Two consecutive base-four stages, with a zero immediately below
the leading digit, produce one of eight nine-cell words. Three
fixed command turns send them to the five distinct outcomes of
a base-four subtraction including its final borrow.
-/
namespace Rule30.Two.Feedback.Five.Written.Packet
open Rotor.Front.Pair.Compass.DoubleTape
open Direction.Cascade (Digit Train Stage minus borrow word)
open Routing Routing.Op Rule30.Packet Plan.Packed Control Recurrent

def bits (d : Digit) (q : Bool) :=
  [290,511,370,434,298,502,382,442][2*d.val+q.toNat]!

def result (d : Digit) (q : Bool) : State :=
  [4,1,0,4,2,0,3,2][2*d.val+q.toNat]!

def top (s : State) : Digit := [1,3,2,3,0][s.val]!
def wrap (s : State) := decide (s=1)

theorem decode (d : Digit) (q : Bool) :
    (top (result d q)).val=minus d q ∧ wrap (result d q)=borrow d q := by
  decide +revert +kernel

theorem distinct (s r : State) : top s=top r → wrap s=wrap r → s=r := by
  decide +revert +kernel

theorem available (s : State) : ∃ d q, result d q=s := by
  refine ⟨if wrap s then 0 else top s,wrap s,?_⟩
  decide +revert +kernel

private theorem tested (d : Digit) (q : Bool) (v : Fin 4) :
    agree 9 (evolve (join 1 23 (join 1 16 (word d) (raw 0 q)) v.val) 8)
      (bits d q)=true := by
  decide +revert +kernel

variable {x y : Row} {j : Int} {d : Digit} {q : Bool}

theorem pair (h : Train x j [0,d]) :
    Has (Ruler.frame x 16) (j-32) 9 (bits d (x j)) := by
  obtain ⟨a,b,_⟩ := h
  rw [show j-16-16=j-32 by omega] at b
  let z := Ruler.frame x 8
  have f : Has z (j-32) 16 (word d) := fun i hi => (b.1 i hi).symm
  have g : Has z (j-32+16) 7 (raw 0 (x j)) := by
    have l := raw_stage a
    rw [Int.sub_add_cancel] at l
    rw [show j-32+16=j-16 by omega]
    exact l
  let r := Center.Reverse.word z (j-32+23) 2
  have hr : r<4 := Center.Reverse.short ..
  have v : Has z (j-32+23) 2 r := fun _ hi => Center.word_bit _ _ hi
  have l := ((f.append g).append v).after (m:=9) 8 (by decide)
  have c := l.replace (Nat.le_refl _) (tested d (x j) ⟨r,hr⟩)
  rw [show 16=8+8 by decide,Ruler.add]
  intro i hi
  rw [Ruler.frame,show j-32+i+↑(8:Nat)=j-32+↑(8:Nat)+i by omega]
  exact c i hi

def turns := [135577,140453,140453]
def load (y : Row) := Dense.load turns y

theorem safe : turns.all Dense.safe=true := by decide +kernel

private def plans (d : Digit) (q : Bool) : Dense.Steps := [
  [(10,"31333"),(11,"31333"),(11,"33331")],
  [(9,"31333"),(10,"13333"),(10,"33313")],
  [(10,"31333"),(9,"13333"),(10,"13333")],
  [(11,"33313"),(8,"31333"),(8,"13333")],
  [(9,"13333"),(10,"33331"),(10,"33133")],
  [(10,"31333"),(9,"13333"),(10,"13333")],
  [(9,"31333"),(9,"13333"),(8,"13333")],
  [(8,"33331"),(10,"33313"),(12,"13333")]][2*d.val+q.toNat]!

private theorem checked (d : Digit) (q : Bool) :
    Five.check (result d q) turns (plans d q) 9 (bits d q)=true := by
  decide +revert +kernel

theorem send (h : LeftEq x (load y)) (v : Has x 0 9 (bits d q)) :
    Held (frame x 3) y (result d q) :=
  run_all (qs:=turns) (ps:=plans d q) (y:=y) safe h v (checked d q)

end Rule30.Two.Feedback.Five.Written.Packet
