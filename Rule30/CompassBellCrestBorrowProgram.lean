import Rule30.CompassBellCrestBorrowInstall
import Rule30.CompassBellCrestBorrowSource
import Rule30.CompassBellCrestGridDecode

/-!
An effective finite program for each raw source tape. The
installer recovers the three unary counts and pairs only equal
binary places. No comparison, carry or tag pass is needed.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow
open HiddenTile
open Buffer (Command pass applyAll duration margin origin)
open Pulse (Word)

def group (h m n i : Nat) :=
  List.replicate (span h i-1) Buffer.pass++[digit (m/2^i) (n/2^i)]

def prefixOps (h m n : Nat) : Nat → List Command
  | 0 => []
  | i+1 => prefixOps h m n i++group h m n i

def compile (w : Word) :=
  let h := height w
  let m := leftCount w
  let n := rightCount w
  prefixOps h m n h++[digit (m/2^h) (n/2^h)]

def past (a : Input) := prefixOps a.h a.m a.n
def plan (a : Input) := past a a.h++[instruction a a.h]
def code := HistoryTag.attach (Buffer.code compile)
def board (a : Input) := code.row a.seed

variable {a : Input} {i j : Nat}

theorem parser (a : Input) : compile a.seed=plan a := by
  unfold compile;dsimp only;rw [Grid.heightCorrect,Grid.leftCorrect,Grid.rightCorrect]
  rfl

theorem recurrence (a : Input) (i : Nat) :
    past a (i+1)=past a i++(List.replicate (span a.h i-1) Buffer.pass++[instruction a i]) := rfl

theorem units (a : Input) (i : Nat) : (past a i).length=total a.h i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [recurrence,List.length_append,ih,List.length_append,List.length_replicate,total]
    have := spanPos a.h i
    simp;omega

theorem spanAll (a : Input) : (plan a).length=total a.h a.h+1 := by
  rw [plan,List.length_append,units];rfl

theorem execute (a : Input) (i : Nat) : applyAll false (past a i)=carry a i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [recurrence,Buffer.append,ih,Buffer.append,Buffer.unchanged]
    rfl

theorem decision (a : Input) : applyAll false (plan a)=decide a.hit := by
  rw [plan,Buffer.append,execute]
  exact terminalBit a

theorem cut (a : Input) (l : i≤j) : ∃ tail,past a j=past a i++tail := by
  induction j with
  | zero => exact ⟨[],by rw [show i=0 by omega,List.append_nil]⟩
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le l with u|rfl
    · obtain ⟨v,e⟩ := ih (by omega)
      rw [recurrence,e,List.append_assoc]
      exact ⟨_,rfl⟩
    exact ⟨[],by rw [List.append_nil]⟩

theorem split (a : Input) (l : i≤a.h) :
    ∃ rs,plan a=past a i++rs := by
  obtain ⟨w,e⟩ := cut a l
  rw [plan,e,List.append_assoc]
  exact ⟨_,rfl⟩

def length (h : Nat) := total h h+1

theorem installed (a : Input) :
    Buffer.State (board a) (margin (length a.h)) false (plan a) := by
  have p := Buffer.tagged compile a.seed
  rw [parser,spanAll] at p
  exact p

theorem generated {x : Row} (p : Buffer.State x (margin (length a.h)) false (plan a))
    (l : i≤a.h) :
    ∃ rs,plan a=past a i++rs ∧
      Buffer.State (run x (duration (total a.h i))) (margin (length a.h)) (carry a i) rs := by
  obtain ⟨rs,v⟩ := split a l
  rw [v] at p
  have t := Buffer.across _ p
  rw [units,execute] at t
  exact ⟨rs,v,t⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow
