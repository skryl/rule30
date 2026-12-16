import Rule30.QueueVetoCargoResult
import Rule30.CopperPadSource

/-! A variable number of genuine zero writes places a
fresh complementary pair in one of two phases. Each input
position contributes exactly once to the generated length. -/
namespace Rule30.QueueVeto.Parity
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)

def copies (n : Nat) : Word := List.replicate n false
def total : Word → Nat
  | [] => 0
  | a::w => a.toNat+total w
def pairs : Word → Word
  | [] => []
  | a::w => false::a::pairs w
def tail (w : Word) := (w.map (!·))++List.replicate (w.length+1) true
def code (b : Bool) : Word := [b,true,!b,false]
def token (b : Bool) : Word := [b,!b,false]
def input (w : Word) (b : Bool) := false::false::(pairs w++(code b++pairs (tail w)))
def count (n : Nat) := 6*n+8
def size (n : Nat) := 2*n+4
def cursor (w : Word) := count w.length+total w
def finish (n : Nat) := count n+size n
def padding (w : Word) := total (tail w)
def rest (w : Word) (b : Bool) := token b++copies (padding w)
def produced (w : Word) (b : Bool) := copies (total w)++rest w b
def current (w : Word) (b : Bool) := state program (input w b)
def odd (j : Nat) := decide (j%2=1)
def bit (w : Word) (b : Bool) := odd (total w) ^^ b

variable (w : Word) (b : Bool)

theorem bounded : total w≤w.length := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons b w ih => cases b <;> simp [total,Bool.toNat] <;> omega

theorem complemented : total w+total (w.map (!·))=w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [total,Bool.toNat] <;> omega

theorem joined (u : Word) : total (w++u)=total w+total u := by
  induction w with
  | nil => simp [total]
  | cons b w ih => simp [total,ih,Nat.add_assoc]

theorem ones (n : Nat) : total (List.replicate n true)=n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,total,ih,Bool.toNat_true,Nat.add_comm]

theorem filled : total w+padding w+3=size w.length := by
  rw [padding,tail,joined,ones,size]
  have := complemented w
  omega

theorem lengthPairs : (pairs w).length=2*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [pairs,ih];omega

theorem lengthInput : (input w b).length=count w.length := by
  simp only [input,List.length_cons,List.length_append,lengthPairs,tail,List.length_map,List.length_replicate,
    show (code b).length=4 from rfl,count]
  omega

theorem lengthRest : (rest w b).length=padding w+3 := by
  simp [rest,token,copies]

theorem lengthProduced : (produced w b).length=size w.length := by
  rw [produced,List.length_append,lengthRest,copies,List.length_replicate,←Nat.add_assoc,filled]

theorem issue (u : Word) :
    iterateSource CTS.next (first (false::b::u)) 2=first (u++copies b.toNat) := by
  cases b <;> simp [iterateSource,first,CTS.initial,CTS.next,program,copies,Bool.toNat]

theorem sweep (u : Word) :
    iterateSource CTS.next (first (pairs w++u)) (2*w.length)=first (u++copies (total w)) := by
  induction w generalizing u with
  | nil => simp [pairs,iterateSource,copies,total]
  | cons b w ih =>
    rw [pairs,List.cons_append,List.cons_append,List.length_cons,Nat.mul_succ,Nat.add_comm,
      plus,issue,List.append_assoc,ih,total]
    cases b <;> simp [copies,Bool.toNat,Nat.add_comm 1,List.replicate_succ]

theorem special (u : Word) :
    iterateSource CTS.next (first (code b++u)) 4=first (u++token b) := by
  cases b <;> simp [code,token,iterateSource,first,CTS.initial,CTS.next,program,List.append_assoc]

theorem generated : current w b (count w.length)=first (produced w b) := by
  have h : count w.length=2+(2*w.length+(4+2*(tail w).length)) := by
    simp [count,tail];omega
  change iterateSource CTS.next (first (input w b)) _=_
  rw [input,h,plus,issue,show copies false.toNat=[] from rfl,List.append_nil,plus,
    sweep,List.append_assoc,plus,special,List.append_assoc,sweep]
  simp [produced,rest,padding,List.append_assoc]

end Rule30.QueueVeto.Parity
