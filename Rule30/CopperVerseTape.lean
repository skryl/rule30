import Rule30.CopperVerseRank

/-! Use the literal fixed Script compiler and its unmodified four-instruction Mirror counter program. Swapping two unequal counters changes the first bank at a known letter. -/
namespace Rule30.Copper.Verse
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

def left (a b : Nat) (v : Bool) := if v then a else b
def right (a b : Nat) (v : Bool) := if v then b else a
def pc (a b : Nat) (v : Bool) := Track.Mirror.start (left a b v) (right a b v)
def cells (a b : Nat) (v : Bool) := Track.Latch.Script.cells Track.Mirror.program (pc a b v)
def word (a b : Nat) (v : Bool) := Track.Latch.Script.word Track.Mirror.program (pc a b v)
def tape (a b : Nat) (v : Bool) := Weave.input (word a b v)
def picked (v : Bool) := if v then Y else X

def trail (a : Nat) := List.replicate (extra a) X
def packet (x : Letter) := Track.Mirror.block (.cell false x)
def lead := Track.Latch.panel alphabet controller []++Track.Mirror.block (.cell true X)
def stem (a : Nat) := lead++(trail a).flatMap packet

variable {a b : Nat} (h : a<b) (v : Bool)
theorem bigger (h : a<b) : extra a<extra b := by
  have d := Nat.pow_le_pow_right (show 0<(2:Nat) by decide) (show a+1≤b from h)
  rw [Nat.pow_succ] at d
  have e := Nat.two_pow_pos a
  unfold extra
  omega

include h in
theorem position : ∃t,cells a b v=X::(trail a++picked v::t) := by
  have l := bigger h
  obtain ⟨k,w⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt l)
  have f (x : Letter) : List.replicate (extra b) x=
      List.replicate (extra a) x++x::List.replicate k x := by
    rw [show extra b=extra a+(k+1) by omega]
    have e (i j : Nat) : List.replicate (i+j) x=List.replicate i x++List.replicate j x := by
      induction i with
      | zero => simp
      | succ i ih => rw [Nat.succ_add,List.replicate_succ,List.replicate_succ (n:=i),ih,List.cons_append]
    rw [e,List.replicate_succ]
  rw [cells,pc,Track.Mirror.split]
  cases v
  · simp only [left,right,picked,Bool.false_eq_true,if_false]
    rw [Track.Mirror.variablePart,f X]
    simp only [trail,List.append_assoc,List.cons_append]
    exact ⟨_,rfl⟩
  simp only [left,right,picked,if_true]
  have e : List.replicate (extra b) Y=Y::List.replicate (extra b-1) Y := by
    rw [←List.replicate_succ,Nat.sub_add_cancel (by omega)]
  rw [Track.Mirror.variablePart,e]
  simp only [trail,List.append_assoc,List.cons_append]
  exact ⟨_,rfl⟩

theorem form (t : List Letter) :
    Track.Latch.input alphabet controller (X::t)=
      lead++(t.flatMap packet++Track.Mirror.block .last) := by
  rw [Track.Latch.input,Track.Latch.framed,Track.mark,Track.Latch.body,Track.Alphabet.tape,
    List.flatMap_append,List.flatMap_cons,List.flatMap_singleton,List.flatMap_map]
  simp only [lead,List.append_assoc]
  rfl

include h in
theorem decomposition : ∃t,word a b v=stem a++(packet (picked v)++t) := by
  obtain ⟨t,w⟩ := position h v
  change ∃t,Track.Latch.input alphabet controller (cells a b v)=_
  rw [w,form,List.flatMap_append,List.flatMap_cons,stem]
  simp only [List.append_assoc]
  exact ⟨_,rfl⟩

include h in
theorem uniform : (word a b v).length=(word a b true).length := by
  cases v
  · have d := (Track.Mirror.balance_tapes (M:=1) (Nat.le_of_lt h) (by omega)).1.1
    change (Weave.input (word a b false)).length=(Weave.input (word a b true)).length at d
    rw [Weave.length,Weave.length] at d
    omega
  rfl

end Rule30.Copper.Verse
