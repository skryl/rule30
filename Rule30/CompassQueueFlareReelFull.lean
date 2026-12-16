import Rule30.CompassQueueFlareReelResult

/-! The program (00,01) on arbitrary binary inputs. Every one appends zero followed by its phase. A complete pass preserves the order of these generated pairs. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Full

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Drift.Scan (yes date)
open Spool (first_step first_zero second_step second_zero)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

def state (p : Bool) (v : Word) : Cfg := if p then high v else low v
def advance (p : Bool) (j : Nat) := p ^^ decide (j%2=1)
def labels : Bool → Word → Word
  | _,[] => []
  | p,b::v => if b then p::labels (!p) v else labels (!p) v
def output (p : Bool) (v : Word) := written (labels p v)
def origin (v : Word) := CTS.initial program v
def move (c : Cfg) (j : Nat) := iterateSource CTS.next c j
def atStep (v : Word) (j : Nat) := move (origin v) j
def liveAt (v : Word) (j : Nat) := ∀k<j,¬CTS.halted (atStep v k)
def patch (p : Bool) (v : Word) (j : Nat) :=
  state (advance p j) (v.drop j ++ output p (v.take j))

variable {c : Cfg} {v : Word} {i j : Nat} {p : Bool}

theorem next (c : Cfg) (i : Nat) : move c (i+1)=CTS.next (move c i) := Spool.advance _ _

theorem join (c : Cfg) (i j : Nat) : move c (i+j)=move (move c i) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [←Nat.add_assoc,next,ih,next]

theorem toggle (p : Bool) (j : Nat) : advance p (j+1)=advance (!p) j := by
  unfold advance
  by_cases e : j%2=1
  · rw [decide_eq_true e,decide_eq_false (by omega : ¬(j+1)%2=1)]
    simp
  rw [decide_eq_false e,decide_eq_true (by omega : (j+1)%2=1)]
  simp

theorem label_length (v : Word) (p : Bool) : (labels p v).length=v.count true := by
  induction v generalizing p with
  | nil => rfl
  | cons b v ih =>
    cases b <;> simp [labels,ih,List.count_cons]

theorem written_length (v : Word) : (written v).length=2*v.length := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    change (false::b::written v).length=_
    simp only [List.length_cons,ih];omega

theorem append (v w : Word) : written (v++w)=written v++written w := by
  simp only [written,List.flatMap_append]

theorem first_step (p b : Bool) (v : Word) :
    CTS.next (state p (b::v))=state (!p) (v ++ if b then [false,p] else []) := by
  cases p <;> cases b
  · rw [if_neg (by decide),List.append_nil];exact (Spool.first_zero v).2
  · exact (Spool.first_step v).2
  · rw [if_neg (by decide),List.append_nil];exact (Spool.second_zero v).2
  exact (Spool.second_step v).2

theorem pass (v w : Word) (p : Bool) :
    move (state p (v++w)) v.length = state (advance p v.length) (w++output p v) := by
  induction v generalizing p w with
  | nil =>
    rw [List.nil_append,output,labels,show written []=[] by rfl,List.append_nil]
    cases p <;> rfl
  | cons b v ih =>
    rw [List.cons_append,List.length_cons,toggle]
    change move (CTS.next (state p (b::(v++w)))) v.length=_
    rw [first_step,List.append_assoc,ih,List.append_assoc]
    cases b
    · simp [output,labels]
    rfl

theorem whole (v : Word) (p : Bool) :
    move (state p v) v.length=state (advance p v.length) (output p v) := by
  have g := pass v [] p
  rw [List.append_nil] at g
  exact g

theorem inside (p : Bool) (h : j≤v.length) : move (state p v) j=patch p v j := by
  have g := pass (v.take j) (v.drop j) p
  rw [List.take_append_drop,List.length_take,Nat.min_eq_left h] at g
  exact g

theorem generated (v : Word) (p : Bool) :
    labels p (written v)=List.replicate (v.count true) (!p) := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    change labels p (false::b::written v)=_
    cases b <;> simp [labels,ih,List.count_cons,List.replicate_succ]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Full
