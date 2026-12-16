import Rule30.QueueVetoWireLimit
import Rule30.CopperFixed

/-! A nonempty write for each generated cell. Free data
occupy a silent phase. A separate final symbol selects between
exhaustion and a periodically regenerated word. -/
namespace Rule30.QueueVeto.Cargo
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)

def token (b : Bool) : Word := [false,false,false,b]
def block (b : Bool) : Word := [false,false,b,false]

def program : CTS.Program := ⟨4,by decide,fun i =>
  if i.val=0 then [false] else if i.val=1 then [true] else
  if i.val=2 then [] else token true⟩

def pack : Word → Word
  | [] => []
  | b::w => block b++pack w

def payload (w : Word) (b : Bool) := pack w++token b
def cell (b s : Bool) : Word := [!b,b,s,false]

def send : Word → Word
  | [] => []
  | b::w => cell b false++send w

def aux (w : Word) (b : Bool) := (payload w b).drop 2
def raw (w : Word) (b s t : Bool) :=
  cell false s++(cell false t++send (aux w b))
def size (n : Nat) := 4*n+4
def count (n : Nat) := 4*size n
def rank (n : Nat) := count n+size n
def first := CTS.initial program

variable (w : Word) (b s t : Bool)

theorem packed : (pack w).length=4*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [pack,List.length_append,ih,List.length_cons,Nat.mul_succ,
      show (block b).length=4 from rfl,Nat.add_comm]

theorem length : (payload w b).length=size w.length := by
  rw [payload,List.length_append,packed]
  rfl

theorem sent : (send w).length=4*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [send,List.length_append,ih,List.length_cons,Nat.mul_succ,
      show (cell b false).length=4 from rfl,Nat.add_comm]

theorem total : (raw w b s t).length=count w.length := by
  rw [raw,List.length_append,List.length_append,sent,aux,List.length_drop,length,
    count,size,show (cell false s).length=4 from rfl,show (cell false t).length=4 from rfl]
  omega

theorem two : payload w b=false::false::aux w b := by cases w <;> rfl

theorem issue (v : Word) :
    iterateSource CTS.next (first (cell b s++v)) 4=first (v++[b]) := by
  cases b <;> cases s <;>
    simp [iterateSource,first,CTS.initial,CTS.next,program,cell] <;> decide

theorem sweep (v : Word) :
    iterateSource CTS.next (first (send w++v)) (4*w.length)=first (v++w) := by
  induction w generalizing v with
  | nil => simp [send,iterateSource]
  | cons b w ih =>
    rw [send,List.append_assoc,List.length_cons,Nat.mul_succ,Nat.add_comm,
      plus,issue,List.append_assoc,ih,List.append_assoc];rfl

theorem generated :
    state program (raw w b s t) (count w.length)=first (payload w b) := by
  have h : count w.length=4+(4+4*(aux w b).length) := by
    rw [count,aux,List.length_drop,length,size]
    omega
  change iterateSource CTS.next (first (raw w b s t)) _=_
  rw [h,raw,plus,issue,List.append_assoc,plus,issue,List.append_assoc,
    sweep,two]
  rfl

theorem skip (v : Word) :
    iterateSource CTS.next (first (block b++v)) 4=first v := by
  cases b <;> simp [iterateSource,first,CTS.initial,CTS.next,program,block] <;> decide

theorem clear :
    iterateSource CTS.next (first (payload w b)) (4*w.length)=first (token b) := by
  unfold payload
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [pack,List.append_assoc,List.length_cons,Nat.mul_succ,Nat.add_comm,plus,skip,ih]

end Rule30.QueueVeto.Cargo
