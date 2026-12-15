import Rule30.CompassGrowthCounterGuardDate

/-!
Translate a finite input to the left. A single physical gate edit
appears at the origin after an exact flight time. The entire raw
half-line from the detector rightwards is unaffected before then.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Guard
open Ruler (frame)

def left (x : Row) (d : Nat) : Row := fun i => x (i+↑d)

def translate (e : Encoding) (d : Nat) : Encoding :=
  {e with start := fun w => e.start w-↑d}

theorem translated (e : Encoding) (d : Nat) (w : Pulse.Word) :
    (translate e d).row w=left (e.row w) d := by
  funext i
  rw [left,Encoding.row,Encoding.row]
  simp only [translate]
  simp only [show i-(e.start w-↑d)=i+↑d-e.start w by omega,
    show e.start w-↑d-i=e.start w-(i+↑d) by omega,
    show i<e.start w-↑d ↔ i+↑d<e.start w by omega]

theorem run_left (x : Row) (d t : Nat) :
    run (left x d) t=left (run x t) d := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,ih,run]
    funext i
    simp only [left,step]
    rw [show i-1+↑d=i+↑d-1 by omega,show i+1+↑d=i+↑d+1 by omega]

def edit (x : Row) (t : Nat) (j : Int) (r : Nat) :=
  if r<t then run x r else run (replace (run x t) j (!(run x t j))) (r-t)

theorem front (x : Row) (t : Nat) (j : Int) {r : Nat} (e : t≤r) :
    Rightmost (edit x t j r) (run x r) (j+↑(r-t:Nat)) := by
  have h : Rightmost (replace (run x t) j (!(run x t j))) (run x t) j := by
    refine ⟨by simp [replace],?_⟩
    intro i l
    simp [replace,show i≠j by omega]
  rw [edit,if_neg (by omega)]
  have a := h.after (r-t)
  rw [←run_add,Nat.add_sub_of_le e] at a
  exact a

theorem arrive (x : Row) (t v : Nat) (j : Int) (e : t≤v) (a : j+↑v=↑t) :
    (∀ r<v, ∀ i≥0, edit x t j r i=run x r i) ∧
      Rightmost (edit x t j v) (run x v) 0 := by
  constructor
  · intro r l i u
    by_cases y : r<t
    · rw [edit,if_pos y]
    exact (front x t j (by omega : t≤r)).2 i (by omega)
  rw [show (0:Int)=j+↑(v-t:Nat) by omega]
  exact front x t j e

variable {k : Nat} (p : Program k) (c : State k) (d i : Nat)

def seed := (translate code d).row (input p c)
def site := port (visit (input p c) i)+↑(stamp p c i)-↑d
def altered := edit (seed p c d) (stamp p c i) (site p c d i)

theorem moving (t : Nat) (j : Int) :
    run (seed p c d) t j=Fast.origin (start p c+t) (j+↑d-↑t) := by
  rw [seed,translated,run_left,left,prepare]
  have y := (regular p c).synced.2
  rw [show (initial p c).data=Fast.origin (start p c) from y,
    Fast.origin,Fast.origin,Ruler.add]
  simp only [Ruler.frame,Int.sub_add_cancel]

theorem gate :
    let x := seed p c d
    let t := stamp p c i
    let j := site p c d i
    let v := visit (input p c) i
    run x t j=bit v ∧ bit v=expected p (source p c i) ∧
      altered p c d i t j=(!bit v) ∧ (∀ l, l≠j → altered p c d i t l=run x t l) := by
  let x := seed p c d
  let t := stamp p c i
  let j := site p c d i
  let v := visit (input p c) i
  have y := loop p c i
  have f : v.data=frame (code.row (input p c)) t := by
    have m := y.1
    rw [started] at m
    exact m
  have b : run x t j=bit v := by
    rw [show x=seed p c d from rfl,seed,translated,run_left,left,
      show j+↑d=port v+↑t by unfold j site t v;omega,bit,f]
    rfl
  have e : altered p c d i t=replace (run x t) j (!(run x t j)) := by
    rw [altered,edit,if_neg (by unfold t;omega),show t-stamp p c i=0 by unfold t;omega,run]
  refine ⟨b,y.2.2.1,?_,?_⟩
  · change altered p c d i t j=_
    rw [e,b,replace,if_pos rfl]
  intro l h
  change altered p c d i t l=_
  rw [e,replace,if_neg h]

theorem response (h : branch (p (source p c i).pc)=true)
    (l : stamp p c i≤d+depth (address p c i)) :
    let a := d+depth (address p c i)
    (∀ t<a, ∀ j≥0, altered p c d i t j=run (seed p c d) t j) ∧
      Rightmost (altered p c d i a) (run (seed p c d) a) 0 := by
  apply arrive _ _ _ _ l
  rw [site,port_at p c i h]
  omega

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Guard
