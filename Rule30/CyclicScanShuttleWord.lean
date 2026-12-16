import Rule30.CyclicScanShuttlePair

/-! A literal cyclic-tag system with appendants 01, 1 and 10. Each
three-letter block 110 appends 011, and conversely. The tape contains a
head, an arbitrary masked word and a last block. All are generated again
on each full pass. -/
namespace Rule30.CyclicScan.Shuttle.Queue
open ForwardLoom.Braid
open Twin (Bits Update)
open Routing.Op (LeftEq)
open CTS
set_option Elab.async false

def block (a : Bool) := [a,true,!a]
def program : CTS.Program :=
  ⟨3,by decide,fun i => if i.val=0 then [false,true] else if i.val=1 then [true] else [true,false]⟩
abbrev beginTape (v : List Bool) := CTS.initial program v
abbrev move (q : CTS.Config program) := iterateSource CTS.next q

theorem join (q : CTS.Config program) (u v : Nat) :
    move q (u+v)=move (move q u) v := by
  induction u generalizing q with
  | zero => rw [Nat.zero_add];rfl
  | succ u ih =>
    rw [Nat.succ_add]
    exact ih (CTS.next q)

theorem triple (a : Bool) (v : List Bool) :
    move (beginTape (block a++v)) 3=beginTape (v++block (!a)) := by
  cases a <;> simp [move,iterateSource,beginTape,CTS.initial,CTS.next,program,block,List.append_assoc]

def encode (xs : List Bool) := xs.flatMap block
def flipped (xs : List Bool) := xs.map (!·)
def segment (xs : List Bool) (i : Nat) :=
  encode (xs.drop i) ++ encode (flipped (xs.take i))

theorem sweep (v w : List Bool) :
    move (beginTape (encode v ++ w)) (3*v.length)=beginTape (w++encode (flipped v)) := by
  induction v generalizing w with
  | nil => simp [move,iterateSource,encode,flipped]
  | cons a v ih =>
    rw [List.length_cons,show 3*(v.length+1)=3+3*v.length by omega,join]
    simp only [encode,List.flatMap_cons,List.append_assoc,flipped,List.map_cons]
    rw [triple,List.append_assoc]
    have t := ih (w++block (!a))
    simpa only [encode,flipped,List.append_assoc] using t

theorem partialPass (xs : List Bool) {i : Nat} (h : i≤xs.length) :
    move (beginTape (encode xs)) (3*i)=beginTape (segment xs i) := by
  have p := sweep (xs.take i) (encode (xs.drop i))
  rw [List.length_take,Nat.min_eq_left h] at p
  have e : encode (xs.take i) ++ encode (xs.drop i)=encode xs := by
    rw [encode,encode,encode,←List.flatMap_append,List.take_append_drop]
  rwa [e] at p

def span (v : List Bool) := v.length+2
def tap (v : List Bool) (i : Nat) := v[i]?.getD false
def letters (v : List Bool) (z : Bits) := z.2::(v.map (fun c => c ^^ z.1) ++ [z.1])
def roll (z : Bits) : Bits := (!z.1,!z.2)
def word (v : List Bool) (z : Bits) := encode (letters v z)
def input (v : List Bool) (z : Bits) := beginTape (word v z)
def current (v : List Bool) (z : Bits) (i : Nat) := move (input v z) i

theorem size (v : List Bool) (z : Bits) : (letters v z).length=span v := by
  simp [letters,span]

theorem update (v : List Bool) (z : Bits) : flipped (letters v z)=letters v (roll z) := by
  have eq : (fun c : Bool => !(c ^^ z.1))=(fun c => c ^^ (!z.1)) := by
    funext c
    cases c <;> cases h : z.1 <;> rfl
  simp [letters,flipped,roll,List.map_map,Function.comp_def,eq]

theorem full (v : List Bool) (z : Bits) :
    move (input v z) (3*span v)=input v (roll z) := by
  have g := sweep (letters v z) []
  rwa [List.append_nil,List.nil_append,size,update] at g

def turns (z : Bits) : Nat → Bits
  | 0 => z
  | k+1 => roll (turns z k)

theorem passes (v : List Bool) (z : Bits) (k : Nat) :
    current v z (3*(span v*k))=input v (turns z k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [current,Nat.mul_succ,Nat.mul_add,join,←current,ih,full,turns]

theorem tape (v : List Bool) (z : Bits) (r : Nat) {i : Nat} (l : i≤span v) :
    current v z (3*(span v*r+i))=beginTape (segment (letters v (turns z r)) i) := by
  rw [current,Nat.mul_add,join,←current,passes]
  exact partialPass _ (by rwa [size])

end Rule30.CyclicScan.Shuttle.Queue
