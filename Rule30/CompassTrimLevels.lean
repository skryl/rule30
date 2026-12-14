import Rule30.CompassTrimLift

/-!
Levels of the two symbols cancel together. Equal levels reach
a silent fixed point. If the left level is lower, its first
unmatched zero rotates the next right block into the mark.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Trim

open Triad

def level (a : P) : Nat → Word
  | 0 => [a]
  | n+1 => lift (level a n)

def pair (n m : Nat) := level 0 n ++ level 1 m

theorem sizeLevel (a : P) (n : Nat) : (level a n).length=4^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [level,(liftFacts _).1,ih,Nat.pow_succ,Nat.mul_comm]

theorem present (n : Nat) : (1:P)∈level 1 n := by
  induction n with
  | zero => exact List.mem_cons_self
  | succ n ih =>
    rw [level,lift,List.mem_flatMap]
    exact ⟨1,ih,(width 1).2.2.1⟩

theorem legal (a : P) (ne : a≠2) (n : Nat) : Clear (level a n) := by
  cases n with
  | zero => exact one.mpr ⟨ne,blank⟩
  | succ n => exact (liftFacts _).2.2

theorem clean (n m : Nat) : Clear (pair n m) :=
  joined.mpr ⟨legal _ (by decide) _,legal _ (by decide) _⟩

theorem descend (n m : Nat) :
    Triad.step exampleCode (0,pair (n+1) (m+1))=(0,pair n m) := by
  have e : pair (n+1) (m+1)=lift (pair n m) := by
    simp only [pair,level,lift,List.flatMap_append]
  rw [e,lowers]

theorem unmatched (m : Nat) :
    (2:P)∈(Triad.step exampleCode (0,pair 0 (m+1))).2 := by
  change (2:P)∈out exampleCode 0 (0::lift (level 1 m))
  rw [out]
  apply List.mem_append_right
  change (2:P)∈out exampleCode 1 (lift (level 1 m))
  rw [(raises ..).2,List.mem_map]
  exact ⟨1,present _,rfl⟩

theorem alarm {n m : Nat} (v : n<m) : First exampleCode (0,pair n m) (n+1) := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => omega
    | succ m => exact ⟨clean _ _,unmatched m⟩
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [First,descend]
      exact ⟨clean _ _,ih (by omega)⟩

theorem idle (n : Nat) : ¬First exampleCode (1,[1]) n := by
  have e : Triad.step exampleCode (1,[1])=(1,[1]) := by decide
  induction n with
  | zero => rw [First];decide
  | succ n ih =>
    rw [First,e]
    exact fun f => ih f.2

theorem tied (n i : Nat) : ¬First exampleCode (0,pair n n) i := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => exact clean _ _
    | succ i =>
      have e : Triad.step exampleCode (0,pair 0 0)=(1,[1]) := by decide
      rw [First,e]
      exact fun f => idle _ f.2
  | succ n ih =>
    cases i with
    | zero => exact clean _ _
    | succ i =>
      rw [First,descend]
      exact fun f => ih _ f.2

end Rule30.Rotor.Front.Pair.Compass.Trim
