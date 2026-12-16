import Rule30.PentaSpliceSignalAction
import Rule30.PentaSpliceBellMount

/-! Two traversals of the tag table and one ten-turn output
map. The terminal wall is the same for every installation. -/
namespace Rule30.Penta.Splice.Signal
open Rule30.Two.Feedback.Five (Held packet)
open Chime (Source)
open Bell (focus translate)
set_option Elab.async false
variable {x y : Row} {u : Source} {i : Nat} {d : Bool} {s : Option Bool}

def load (u : Source) (i : Nat) : Nat → Row
  | 0 => loadMap report Bell.wall
  | k+1 => block u i (load u (i+1) k)

def store (u : Source) (i : Nat) := load u i (2*u.r-i)
def periods (u : Source) := 6*u.r+2
def spot (u : Source) (i : Nat) : Int :=
  Bell.base (periods u)+12*↑u.r+6-87*↑i

def Bench (x : Row) (u : Source) (i : Nat) (s : Option Bool) :=
  Held (focus x (spot u i)) (store u i) (before (bit u i) s)

theorem supply (l : i<2*u.r) : store u i=block u i (store u (i+1)) := by
  rw [store,store,show 2*u.r-i=2*u.r-(i+1)+1 by omega,load]

theorem prepared (h : Bench x u i s) (l : i<2*u.r) :
    Held (focus x (spot u i)) (block u i (store u (i+1))) (before (bit u i) s) := by
  rwa [←supply l]

theorem shift (u : Source) (i : Nat) (x : Row) :
    Recurrent.frame (turn (focus x (spot u i))) 10=
      focus (run x 195) (spot u (i+1)) := by
  have g : turn (focus x (spot u i))=focus (run x 65) (spot u i-27) := by
    funext j
    rw [turn,translate,focus,show j-27+spot u i=j+(spot u i-27) by omega]
  rw [g]
  funext j
  change run (focus (run x 65) (spot u i-27)) 130 (j-60)=_
  rw [translate,←run_add,focus]
  have z : spot u (i+1)=spot u i-87 := by unfold spot;omega
  rw [z,show j-60+(spot u i-27)=j+(spot u i-87) by omega]

theorem later (h : Bench x u i s) (l : i<2*u.r) :
    Bench (run x 195) u (i+1) (advance u i s) := by
  have q := transfer (prepared h l)
  rwa [shift] at q

theorem finish (h : Bench x u (2*u.r) s) :
    Held (focus (run x 130) (Bell.center (periods u) (periods u))) Bell.wall (state s.isNone) := by
  rw [Bench,store,Nat.sub_self,load] at h
  have q := release h
  have g : Recurrent.frame (focus x (spot u (2*u.r))) 10=
      focus (run x 130) (Bell.center (periods u) (periods u)) := by
    funext j
    change run (focus x (spot u (2*u.r))) 130 (j-60)=_
    rw [translate,focus]
    congr 1
    unfold spot Bell.center periods;omega
  rwa [g] at q

def row (u : Source) (d : Bool) : Row := fun i =>
  let j := i-spot u 0
  if j<0 then store u 0 j
  else if j<8 then (packet (state d)).testBit j.toNat else false

theorem beginAt (u : Source) (d : Bool) : Bench (row u d) u 0 (some d) := by
  constructor
  · intro i l
    simp only [focus,row,Int.add_sub_cancel,if_pos l]
  intro i l
  simp only [focus,row,before,Int.zero_add,Int.add_sub_cancel,if_neg (by omega : ¬(i:Int)<0),
    if_pos (by omega : (i:Int)<8),Int.toNat_ofNat]

theorem reached (u : Source) (d : Bool) (i : Nat) (l : i≤2*u.r) :
    Bench (run (row u d) (195*i)) u i (live u d i) := by
  induction i with
  | zero => exact beginAt u d
  | succ i ih =>
    rw [Nat.mul_succ,run_add,live]
    exact later (ih (by omega)) l

end Rule30.Penta.Splice.Signal
