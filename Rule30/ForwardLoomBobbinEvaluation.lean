import Rule30.ForwardLoomBobbinProgram

/-! Run every compiled gate on the original X/Y source. A final
high and low force all gates to be reached before exhaustion.
A bit in the trace is the next write position at a whole tape
boundary, reduced modulo five. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Action
open HiddenTile.Ivy.Fifo (Word line)

def label (r : Digit) : Word :=
  let i := distance 1 (r+4)
  List.replicate i false++true::List.replicate (5-i) false

def labels (w : Tape) := w.flatMap label
def trailer : Word := [false,false,false,false]
def place (w : Tape) := load (labels w++trailer)

theorem label.ok (r : Digit) :
    (label r).length=6 ∧ count 1 (label r)=⟨1,[r]⟩ := by decide +revert

theorem place.ok (w : Tape) :
    turns (scan 0 (place w)) 2=⟨0,w⟩ := by
  rw [place,transduction]
  induction w with
  | nil => rfl
  | cons r w ih =>
    rw [labels,List.flatMap_cons,←labels,List.append_assoc,count.append,(label.ok r).2,ih]
    rfl

def armed (gs : List Gate) := gs++[fun _=>true,fun _=>false]
def install (u : Word) (gs : List Gate) := place (packet u (armed gs))
def result (u : Word) (gs : List Gate) := u++answers u gs

theorem answerEnd (u : Word) (gs : List Gate) :
    u++answers u (armed gs)=result u gs++[true,false] := by
  have h (u : Word) : answers u (armed gs)=answers u gs++[true,false] := by
    induction gs generalizing u with
    | nil => rfl
    | cons g gs ih =>
      rw [armed,List.cons_append,←armed,answers,ih,answers,List.cons_append]
  rw [h,result,List.append_assoc]

def age (u : Word) (gs : List Gate) (i : Nat) := stamp (install u gs) (2+i)
def position (u : Word) (gs : List Gate) (i : Nat) :=
  phase (age u gs i+(line source (install u gs) (age u gs i)).length)

theorem atBoundary (u : Word) (gs : List Gate) (i : Nat) :
    read (install u gs) (age u gs i)=turns ⟨0,packet u (armed gs)⟩ i := by
  rw [age,exact,turns.add,install,place.ok]

theorem observed (u : Word) (gs : List Gate) (i : Nat) :
    position u gs i=(turns ⟨0,packet u (armed gs)⟩ i).write := by
  rw [position,←scan.write,←read,atBoundary]

theorem traceAt (u : Word) (gs : List Gate) (i : Nat)
    (l : i<(result u gs).length+2) :
    some (position u gs (i+1))=(digits (result u gs++[true,false]))[i]? := by
  rw [observed,←answerEnd]
  apply answerAt
  rw [result,List.length_append,answers.length] at l
  simp only [armed,List.length_append,List.length_cons,List.length_nil]
  omega

theorem output (u : Word) (gs : List Gate) (i : Nat)
    (l : i<(result u gs).length) :
    position u gs (i+1)=value ((result u gs)[i]) := by
  have a := traceAt u gs i (by omega)
  rw [digits.join,List.getElem?_append_left (by rw [digits.length];exact l),
      digits,List.getElem?_map,List.getElem?_eq_getElem l] at a
  exact Option.some.inj a

theorem guards (u : Word) (gs : List Gate) :
    position u gs ((result u gs).length+1)=1 ∧
    position u gs ((result u gs).length+2)=0 := by
  let t := (result u gs).length
  have g := traceAt u gs t (by unfold t;omega)
  have j := traceAt u gs (t+1) (by unfold t;omega)
  rw [digits.join,List.getElem?_append_right (by rw [digits.length];exact Nat.le_refl _),
      digits.length,show t-(result u gs).length=0 by unfold t;omega] at g
  rw [digits.join,List.getElem?_append_right (by rw [digits.length];unfold t;omega),
      digits.length,show t+1-(result u gs).length=1 by unfold t;omega] at j
  exact ⟨Option.some.inj g,Option.some.inj j⟩

theorem alive (u : Word) (gs : List Gate) (i : Nat)
    (l : i≤(result u gs).length+1) :
    (read (install u gs) (age u gs i)).ones≠[] := by
  intro h
  rw [atBoundary] at h
  let s : State := ⟨0,packet u (armed gs)⟩
  have a : turn (turns s i)=turns s i := by
    rw [turn,show (turns s i).ones=[] from h,send.nil]
    exact congrArg (State.mk _) h.symm
  have b (j : Nat) (r : i≤j) : position u gs j=(turns s i).write := by
    rw [observed]
    change (turns s j).write=_
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le r
    have e : turns s (i+m)=turns s i := by
      clear r
      induction m with
      | zero => rfl
      | succ m ih => rw [Nat.add_succ,turns,ih,a]
    rw [e]
  have g := guards u gs
  rw [b _ l,b _ (by omega)] at g
  exact (by decide : (1 : Digit)≠0) (g.1.symm.trans g.2)

theorem progress (u : Word) (gs : List Gate) (i : Nat)
    (l : i≤(result u gs).length+1) : age u gs i<age u gs (i+1) := by
  have e : line source (install u gs) (age u gs i)≠[] := by
    intro h
    apply alive _ _ _ l
    rw [read,h]
    rfl
  have f := List.length_pos_iff.mpr e
  rw [age,age,Nat.add_succ,stamp]
  exact Nat.lt_add_of_pos_right f

end Rule30.ForwardLoom.Bobbin.Fifo.Action
