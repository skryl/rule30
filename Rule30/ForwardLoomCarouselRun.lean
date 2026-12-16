import Rule30.ForwardLoomCarouselLine

/-! Carry two physical values across an arbitrary number of Rule 110
windows. Every sliding window is evaluated on one uninterrupted orbit. -/
namespace Rule30.ForwardLoom.Carousel
open HiddenTile.Holly
open Recurrent (frame frame_add)
open Braid.Scan (rule110)

def board (v : Row) (d : Nat) (j : Int) :=
  pack (load (boot v d j) (deck v d j)) (bits false false false)
def start (d k : Nat) := ready d+stride d*k
def date (d k : Nat) := start d k+latency d
def answer (d k : Nat) := date d k+1767

def Live (x v : Row) (d : Nat) (i : Int) :=
  Packet x (deck v d i) (bits (layer v d (i-1)) (layer v d i) false)
def Window (x v : Row) (d : Nat) (i : Int) :=
  Packet x (load gate (load erase (deck v d (i+1))))
    (bits (layer v d (i-1)) (layer v d i) (layer v d (i+1)))

variable {x y v : Row} {i : Int} {d : Nat} {a b c : Bool}

theorem place (g : Packet x (load (source v d i) y) (bits a b false)) :
    Packet (frame x (latency d)) y (bits a b (layer v d i)) := by
  have h := raised g
  rwa [Bool.false_xor] at h

theorem first (v : Row) (d : Nat) (j : Int) :
    Live (frame (board v d j) (ready d)) v d j := by
  have e := packed (load (boot v d j) (deck v d j)) (bits false false false)
  rw [boot,load.add,load.add,load.add] at e
  rw [board,boot,load.add,load.add,load.add,ready,frame_add,frame_add,frame_add]
  exact rolled (place (rolled (place e)))

theorem present (h : Live x v d i) : Window (frame x (latency d)) v d i := by
  have a : Packet x (load (stage v d i) (deck v d (i+1)))
      (bits (layer v d (i-1)) (layer v d i) false) :=
    ⟨h.base.trans (installed v d i),h.word⟩
  rw [stage,load.add,load.add] at a
  exact place a

theorem reset (g : Packet x (load erase y) (bits a b c)) :
    Packet (frame x 39) y (bits a b false) := by
  have h := Held.step g
  rw [eraseCost,clear _ _ _] at h
  exact h

theorem move (h : Live x v d i) : Live (frame x (stride d)) v d (i+1) := by
  have t := reset (result (present h))
  rw [Live,Int.add_sub_cancel,stride,show latency d+1806=latency d+1767+39 by omega,
    frame_add,frame_add]
  exact t

theorem sliding (v : Row) (d : Nat) (j : Int) (k : Nat) :
    Live (frame (board v d j) (start d k)) v d (j+↑k) := by
  induction k with
  | zero => simpa only [start,Nat.mul_zero,Nat.add_zero,Int.natCast_zero,Int.add_zero]
      using first v d j
  | succ k ih =>
    rw [start,Nat.mul_succ,←Nat.add_assoc,frame_add,Int.natCast_succ,←Int.add_assoc]
    exact move ih

theorem reached (v : Row) (d : Nat) (j : Int) (k : Nat) :
    Window (frame (board v d j) (date d k)) v d (j+↑k) := by
  rw [date,frame_add]
  exact present (sliding v d j k)

theorem taps (g : Packet x y (bits a b c)) : x 4=a ∧ x 6=b ∧ x 7=c :=
  ⟨g.cells.1.trans (digits a b c).1,g.cells.2.1.trans (digits a b c).2.1,
    g.cells.2.2.trans (digits a b c).2.2⟩

theorem inputs (v : Row) (d : Nat) (j : Int) (k : Nat) :
    let x := frame (board v d j) (date d k)
    let i := j+↑k
    x 4=layer v d (i-1) ∧ x 6=layer v d i ∧ x 7=layer v d (i+1) :=
  taps (reached v d j k)

theorem row (v : Row) (d : Nat) (j : Int) (k : Nat) :
    let x := run (board v d j) (13*answer d k)
    let s : Int := 6*↑(answer d k)
    let i := j+↑k
    x (4-s)=layer v d i ∧ x (6-s)=layer v d (i+1) ∧ x (7-s)=layer v (d+1) i := by
  have g := taps (result (reached v d j k))
  rw [←frame_add] at g
  exact g

end Rule30.ForwardLoom.Carousel
