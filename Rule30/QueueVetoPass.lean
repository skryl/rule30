import Rule30.QueueVetoSource

/-! Five-slot blocks and a complete first sweep. -/
namespace Rule30.QueueVeto
open Rotor.Front.Pair.Compass
open Pulse (Word)
open CTS (initial next Config)
open Siren (after)
open Plan (Target)

def Pass (u v : Word) := ∀ w, Walk (Start (u++w)) u.length (Start (w++v))

theorem Pass.join {a b c d : Word} (h : Pass a b) (k : Pass c d) :
    Pass (a++c) (b++d) := by
  intro w
  have z := k (w++b)
  rw [←List.append_assoc] at z
  simpa only [List.length_append,List.append_assoc] using (h (c++w)).join z

theorem Pass.end {u v : Word} (h : Pass u v) :
    Walk (Start u) u.length (Start v) := by simpa using h []

def gap (n : Nat) := List.replicate (5*n) false
def tailBit (b : Bool) := row b false true
def firstBit (b : Bool) := row b true false
def pre := firstBit false++firstBit false++firstBit false
def tape (r s : Nat) (b : Bool) :=
  pre++gap r++firstBit (!b)++gap s++tailBit b

def batch (b : Bool) : Word := [false,false,false,!b,b]++live

theorem gaps (n : Nat) : Pass (gap n) [] := by
  induction n with
  | zero =>
    intro w
    simp [gap]
    exact ⟨rfl,by intro i h;omega⟩
  | succ n ih =>
    have a : gap (n+1)=row false false false++gap n := by
      rw [gap,gap,Nat.mul_succ];rfl
    rw [a]
    exact (show Pass (row false false false) [] from block false false false).join ih

theorem prepass : Pass pre [false,false,false] := by
  have h : Pass (firstBit false) [false] := block false true false
  exact (h.join h).join h

theorem sweep (r s : Nat) (b : Bool) : Pass (tape r s b) (batch b) := by
  have a : Pass (firstBit (!b)) (output (!b) true false) := block (!b) true false
  have d : Pass (tailBit b) (output b false true) := block b false true
  have f := (((prepass.join (gaps r)).join a).join (gaps s)).join d
  cases b <;> exact f

def size (r s : Nat) := 5*(r+s+5)

theorem length (r s : Nat) (b : Bool) : (tape r s b).length=size r s := by
  simp [tape,pre,firstBit,tailBit,gap,row,size];omega

theorem passes (r s : Nat) (b : Bool) :
    Walk (Start (tape r s b)) (size r s) (Start (batch b)) := by
  rw [←length r s b]
  exact (sweep r s b).end

end Rule30.QueueVeto
