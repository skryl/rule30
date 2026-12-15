import Rule30.CompassBellReflectAlarm
import Rule30.CompassBellApertureSeparate

/-!
Walk a binary input once, using one constant-size block per bit.
In the first generation the opening emits D. A positive step emits
DUD. A negative step emits U. The closing block writes E. On the
second track each step adds one. The first track gets two for
each positive step. Neither field needs to be subtracted.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect

open Watched (alarm)
open Ring.Peak

def frame (x : Bool) : Bits := [false,x,false,true,x,false]
def front : Bits := [false,true,false,false,false,false]
def last : Bits := [false,false,false,false,false,true]
def blocks (xs : Bits) := xs.flatMap frame
def walk (xs : Bits) := front ++ (blocks xs ++ last)

theorem framed (xs : Bits) : Shape (blocks xs ++ last) := by
  induction xs with
  | nil => exact .last _ _ _ _
  | cons x xs ih => exact .more _ _ _ _ ih

theorem shape (xs : Bits) : Shape (walk xs) := .more _ _ _ _ (framed xs)

theorem additions (xs : Bits) (m n : Nat) :
    (extract (blocks xs ++ last)).foldl count (m,n) =
      (m+2*xs.count true,n+xs.length) := by
  induction xs generalizing m n with
  | nil => rfl
  | cons x xs ih =>
    have e : extract (blocks (x::xs) ++ last) =
        send x true x ++ extract (blocks xs ++ last) := rfl
    rw [e,List.foldl_append]
    cases x
    · rw [show (send false true false).foldl count (m,n)=(m,n+1) from rfl,ih]
      simp [Nat.add_right_comm]
      omega
    · rw [show (send true true true).foldl count (m,n)=(m+2,n+1) from rfl,ih]
      simp only [List.count_cons_self,List.length_cons,Prod.mk.injEq]
      omega


theorem totals (xs : Bits) :
    counts (walk xs)=(1+2*xs.count true,1+xs.length) := additions xs 1 1

theorem balance (slack : Nat → Nat) (xs : Bits) :
    alarm.eventually ((code slack).row (walk xs)) ↔ 2*xs.count true≠xs.length := by
  rw [←physical _ (shape xs),unequal (shape xs)]
  change (counts _).1≠(counts _).2 ↔ _
  rw [totals]
  simp

def left (m : Nat) := front ++ blocks (List.replicate m true)
def right (n : Nat) := blocks (List.replicate n false) ++ last

theorem separate (slack : Nat → Nat) (m n : Nat) :
    alarm.eventually ((code slack).row (left m++right n)) ↔ m≠n := by
  have e : left m++right n=walk (List.replicate m true++List.replicate n false) := by
    simp [left,right,walk,blocks]
  have none : (List.replicate n false).count true = 0 := by
    clear e
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ]; simp [ih]
  rw [e,balance,List.count_append,none,List.length_append]
  simp
  omega

theorem nonregular (slack : Nat → Nat)
    {L : Bits → Prop}
    (labels : ∀ m n, L (left m++right n) ↔
      alarm.eventually ((code slack).row (left m++right n))) :
    ¬Color.regular L := by
  rintro ⟨S,⟨states⟩,init,step,flag,ok⟩
  let pos (m : Nat) := (left m).foldl step init
  have test (m n : Nat) : flag ((right n).foldl step (pos m))=true ↔ m≠n := by
    rw [show (right n).foldl step (pos m)=(left m++right n).foldl step init
      by rw [List.foldl_append],ok,labels,separate slack]
  suffices states.size+1≤states.size by omega
  apply Triad.numbers (fun i => states.index (pos i)) _ _ (fun i _ => states.below _)
  intro i j _ _ eq
  have e := states.distinct _ _ eq
  apply Classical.byContradiction
  intro h
  have b := (test i j).mpr h
  rw [e] at b
  exact (test j j).mp b rfl

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect
