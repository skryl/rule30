import Rule30.ComplexityJoinLowFront
import Rule30.ComplexityJoinLowRear
import Rule30.ComplexityJoinHighFront
import Rule30.ComplexityJoinHighRear
import Rule30.BobbinLogicTailPrimeFingerBoard

/-!
Two timed one-pin instructions. One merges on a zero input and the other
merges on a one. The alternate setting is always invertible.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan

namespace Field.Pair.Prime
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 2048
open Switch (load_append load_early load_late zero)

theorem independent_bit (u v : List Tile) (b : Bool) (s : Tape)
    (i a w : Nat) (hu : span u=a) (hv : a+34+span v=w) (l : i<w) :
    Switch.load (u ++ (Switch.bit (!b) ++ v)) s i =
    if i=a+7 then b else Switch.load (u ++ (Switch.bit (!false) ++ v)) zero i := by
  simp only [load_append]
  by_cases h : i<a
  · rw [if_neg (by omega)]
    exact load_early _ _ _ i (by omega)
  rw [load_late u _ i (by omega),load_late u _ i (by omega),hu]
  by_cases g : i-a<34
  · rw [Switch.single (!b) _ _ g,Switch.single (!false) (Switch.load v zero) _ g,Bool.not_not]
    by_cases k : i=a+7
    · rw [if_pos k,if_pos (by omega)]
    · rw [if_neg k,if_neg (by omega),if_neg (by omega)]
  rw [load_late (Switch.bit _) _ _ (by rw [Switch.span_bit];omega),
    load_late (Switch.bit _) _ _ (by rw [Switch.span_bit];omega),Switch.span_bit,
    Switch.span_bit,if_neg (by omega)]
  exact load_early _ _ _ _ (by omega)


namespace JoinLow

def left : List Finger.Part := [.old true, .set false, .x]
def right : List Finger.Part := [.z]
def middleWord (b : Bool) := switch b ++ right.flatMap Finger.word
def block (b : Bool) := left.flatMap Finger.word ++ middleWord b
def update (b : Bool) (i : Fin 5) : Fin 5 :=
  match i with
  | 0 => if b then 3 else 4
  | 1 => if b then 4 else 2
  | 2 => 0
  | 3 => 2
  | _ => 1

theorem turn (b : Bool) (i : Fin 5) :
    Trio.Panel (pattern i) (pattern (sendTo b i)) (tape (switch b)) 2264 (cost b i) := by
  have e := (entry i).follow (leave b i)
  have p : ∀b i,costHead i+costTail b i=cost b i := by decide +kernel
  have f : (fun s => tape front (tape (slots b) s))=tape (switch b) := by
    funext s
    exact (tape_append _ _ _).symm
  rw [p,f,←span_append,←show switch b=front++slots b from rfl,span_switch] at e
  exact e

theorem timing : ∀b i,
    Finger.delay left i + (cost b (Finger.apply left i) +
       Finger.delay right (sendTo b (Finger.apply left i))) = 433 ∧
    Finger.apply right (sendTo b (Finger.apply left i)) = update b i := by
  decide +kernel

theorem width (b : Bool) : span (block b)=7350 := by
  rw [block,middleWord,span_append,span_append,span_switch]
  rfl

theorem panel (b : Bool) (i : Fin 5) :
    Trio.Panel (pattern i) (pattern (update b i)) (tape (block b)) 7350 433 := by
  have e := (Finger.compose left i).follow
    ((turn b _).follow (Finger.compose right _))
  have k : tape (block b) = fun s => tape (left.flatMap Finger.word)
      (tape (switch b) (tape (right.flatMap Finger.word) s)) := by
    funext s
    rw [block,middleWord,tape_append,tape_append]
  have t := width b
  rw [block,middleWord,span_append,span_append,span_switch] at t
  rw [←k,t,(timing b i).1,(timing b i).2] at e
  exact e

def before := left.flatMap Finger.word ++ front
def after := rear ++ right.flatMap Finger.word

theorem independent (b : Bool) (s : Tape) (i : Nat) (l : i<7350) :
    Switch.load (block b) s i =
      if i=4485 then b else Switch.load (block false) Switch.zero i := by
  have h : ∀t,block t = before ++ (Switch.bit (!t) ++ after) := by
    intro t
    simp only [block,middleWord,switch,slots,bit,before,after,List.append_assoc]
  rw [h,h]
  exact independent_bit before after b s i 4478 7350 rfl rfl l

end JoinLow

namespace JoinHigh

def left : List Finger.Part := [.x, .z, .old true, .x, .x]
def right : List Finger.Part := [.set true, .x, .set true, .set false]
def middleWord (b : Bool) := switch b ++ right.flatMap Finger.word
def block (b : Bool) := left.flatMap Finger.word ++ middleWord b
def update (b : Bool) (i : Fin 5) : Fin 5 :=
  match i with
  | 0 => 4
  | 1 => if b then 3 else 2
  | 2 => if b then 3 else 0
  | 3 => if b then 0 else 3
  | _ => 1

theorem turn (b : Bool) (i : Fin 5) :
    Trio.Panel (pattern i) (pattern (sendTo b i)) (tape (switch b)) 1750 (cost b i) := by
  have e := (entry i).follow (leave b i)
  have p : ∀b i,costHead i+costTail b i=cost b i := by decide +kernel
  have f : (fun s => tape front (tape (slots b) s))=tape (switch b) := by
    funext s
    exact (tape_append _ _ _).symm
  rw [p,f,←span_append,←show switch b=front++slots b from rfl,span_switch] at e
  exact e

theorem timing : ∀b i,
    Finger.delay left i + (cost b (Finger.apply left i) +
       Finger.delay right (sendTo b (Finger.apply left i))) = 702 ∧
    Finger.apply right (sendTo b (Finger.apply left i)) = update b i := by
  decide +kernel

theorem width (b : Bool) : span (block b)=11914 := by
  rw [block,middleWord,span_append,span_append,span_switch]
  rfl

theorem panel (b : Bool) (i : Fin 5) :
    Trio.Panel (pattern i) (pattern (update b i)) (tape (block b)) 11914 702 := by
  have e := (Finger.compose left i).follow
    ((turn b _).follow (Finger.compose right _))
  have k : tape (block b) = fun s => tape (left.flatMap Finger.word)
      (tape (switch b) (tape (right.flatMap Finger.word) s)) := by
    funext s
    rw [block,middleWord,tape_append,tape_append]
  have t := width b
  rw [block,middleWord,span_append,span_append,span_switch] at t
  rw [←k,t,(timing b i).1,(timing b i).2] at e
  exact e

def before := left.flatMap Finger.word ++ front
def after := rear ++ right.flatMap Finger.word

theorem independent (b : Bool) (s : Tape) (i : Nat) (l : i<11914) :
    Switch.load (block b) s i =
      if i=5913 then b else Switch.load (block false) Switch.zero i := by
  have h : ∀t,block t = before ++ (Switch.bit (!t) ++ after) := by
    intro t
    simp only [block,middleWord,switch,slots,bit,before,after,List.append_assoc]
  rw [h,h]
  exact independent_bit before after b s i 5906 11914 rfl rfl l

end JoinHigh

end Field.Pair.Prime
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
