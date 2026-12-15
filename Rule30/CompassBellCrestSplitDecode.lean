import Rule30.CompassBellCrestSplitSeparate

/-!
Read only three offsets in each six-bit group. Offset zero
counts clock tokens, offset two counts positive symbols and
offset three ends the first run of positives. This is a parser
of the literal input bits, independent of all cyclic tag steps.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split
open Pulse (Word)

def groups : Word → List Nat
  | a::_::c::d::_::_::u =>
    if a then 0::groups u else if c then 2::groups u else if d then 3::groups u else groups u
  | _ => []

theorem tokenGroups (u : Word) :
    groups (C++u)=0::groups u ∧ groups (G++u)=groups u ∧
    groups (U++u)=2::groups u ∧ groups (D++u)=3::groups u ∧
    groups (P++u)=groups u := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem groupsC (k : Nat) (u : Word) : groups (copies C k++u)=List.replicate k 0++groups u := by
  induction k with
  | zero => rfl
  | succ k ih => rw [copies,List.append_assoc,(tokenGroups _).1,ih,List.replicate_succ];rfl

theorem groupsG (k : Nat) (u : Word) : groups (copies G k++u)=groups u := by
  induction k with
  | zero => rfl
  | succ k ih => rw [copies,List.append_assoc,(tokenGroups _).2.1,ih]

theorem groupsU (k : Nat) (u : Word) : groups (copies U k++u)=List.replicate k 2++groups u := by
  induction k with
  | zero => rfl
  | succ k ih => rw [copies,List.append_assoc,(tokenGroups _).2.2.1,ih,List.replicate_succ];rfl

theorem groupsD (k : Nat) (u : Word) : groups (copies D k++u)=List.replicate k 3++groups u := by
  induction k with
  | zero => rfl
  | succ k ih => rw [copies,List.append_assoc,(tokenGroups _).2.2.2.1,ih,List.replicate_succ];rfl

def front : List Nat → Nat
  | 0::u => front u
  | 2::u => front u+1
  | _ => 0

theorem frontC (k : Nat) (u : List Nat) : front (List.replicate k 0++u)=front u := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,List.cons_append,front,ih]

theorem frontU (k : Nat) (u : List Nat) : front (List.replicate k 2++u)=front u+k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,List.cons_append,front,ih];rfl

def depth (n : Nat) : Nat := if n≤1 then 0 else depth (n/3)+1
termination_by n
decreasing_by omega

theorem depthPow (h : Nat) : depth (3^h)=h := by
  induction h with
  | zero => rw [depth,if_pos (by decide)]
  | succ h ih =>
    have := Nat.pow_pos (show 0<3 by decide) (n:=h)
    rw [Nat.pow_succ,depth,if_neg (by omega),show 3^h*3/3=3^h by omega,ih]

def height (w : Word) := depth ((groups w).count 0)
def leftCount (w : Word) := front (groups w)
def rightCount (w : Word) := (groups w).count 2-leftCount w

theorem readSeed (a : Input) : groups a.seed=List.replicate (3^a.h) 0++
    (List.replicate a.m 2++(List.replicate a.n 3++(List.replicate a.n 2++List.replicate a.m 3))) := by
  simp only [Input.seed,tape,Input.data,unroll,List.append_assoc,groupsC,groupsU,groupsD,groupsG]
  have z : groups (body [true])=[] := rfl
  rw [z,List.append_nil]

theorem leftCorrect (a : Input) : leftCount a.seed=a.m := by
  rw [leftCount,readSeed,frontC,frontU]
  have q (k m : Nat) :
      front (List.replicate k 3++(List.replicate k 2++List.replicate m 3))=0 := by
    cases k <;> cases m <;> rfl
  rw [q,Nat.zero_add]

theorem rightCorrect (a : Input) : rightCount a.seed=a.n := by
  rw [rightCount,leftCorrect,readSeed]
  simp [List.count_replicate];omega

theorem heightCorrect (a : Input) : height a.seed=a.h := by
  rw [height,readSeed]
  simp [List.count_replicate,depthPow]

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split
