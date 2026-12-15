import Rule30.TwoReachMarkerClock
import Rule30.TwoReachPairProgram

/-!
One twelve-label program with two entries. The early entry
finishes upon the first zero, with priority to X in a tie.
The late entry drains the other counter and finishes upon the
last zero. Exit 8 halts and exit 9 is a permanent reject loop.
-/
namespace Rule30.Two.Reach.Marker.Source
open Ray (State Table Label)
open Pair (atStart twice)

def table : Table 11 := fun q =>
  [Instr.decX 1 2, .decY 0 8, .decY 9 9, .decX 4 5,
   .decY 3 6, .decY 7 8, .decX 10 11, .decX 5 5,
   .halt, .decX 9 9, .decY 6 6, .decY 9 9][q.val]?.getD .halt

def entry (v : Bool) : Label 11 := if v then 3 else 0
def start (v : Bool) (x y : Nat) : State 11 := ⟨entry v,x,y⟩
def runPairs (s : State 11) (n : Nat) := atStart table s n

def pc (v : Bool) (x y n : Nat) : Label 11 :=
  if n≤min x y then entry v
  else if limit v x y<n then if verdict v x y then 8 else 9
  else if x≤y then 7 else 6

def expected (v : Bool) (x y n : Nat) : State 11 :=
  let k := min n (limit v x y+1)
  ⟨pc v x y n,x-k,y-k⟩

theorem jump (s : State 11) (n : Nat) :
    runPairs s (n+1)=runPairs (twice table s) n := by
  rw [runPairs,atStart,Nat.mul_succ]
  rfl

theorem accept (x n : Nat) : runPairs ⟨8,x,0⟩ n=⟨8,x,0⟩ := fixed (by rfl) _

theorem reject (y n : Nat) : runPairs ⟨9,0,y⟩ n=⟨9,0,y⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [jump];exact ih

theorem drainX (x n : Nat) :
    runPairs ⟨6,x,0⟩ n=if n≤x then ⟨6,x-n,0⟩ else ⟨9,0,0⟩ := by
  induction n generalizing x with
  | zero => rw [if_pos (by omega)];rfl
  | succ n ih =>
    rw [jump]
    cases x
    · rw [if_neg (by omega)];exact reject 0 n
    rename_i k
    change runPairs ⟨6,k,0⟩ n=_
    rw [ih]
    simp

theorem drainY (y n : Nat) :
    runPairs ⟨7,0,y⟩ n=if n≤y then ⟨7,0,y-n⟩ else ⟨8,0,0⟩ := by
  induction n generalizing y with
  | zero => rw [if_pos (by omega)];rfl
  | succ n ih =>
    rw [jump]
    cases y
    · rw [if_neg (by omega)];exact accept 0 n
    rename_i k
    change runPairs ⟨7,0,k⟩ n=_
    rw [ih]
    simp

theorem boundaryY (v : Bool) (y n : Nat) :
    runPairs (start v 0 y) (n+1)=expected v 0 y (n+1) := by
  cases v
  · rw [jump,show twice table (start false 0 y)=⟨9,0,y-1⟩ by cases y <;> rfl,reject]
    simp [expected,pc,limit,verdict]
  rw [jump,show twice table (start true 0 y)=twice table ⟨7,0,y⟩ by rfl,←jump,drainY]
  simp [expected,pc,limit,verdict]
  split <;> split <;> first | omega | congr 1 <;> omega

theorem boundaryX (v : Bool) (x n : Nat) :
    runPairs (start v (x+1) 0) (n+1)=expected v (x+1) 0 (n+1) := by
  cases v
  · rw [jump,show twice table (start false (x+1) 0)=⟨8,x,0⟩ by rfl,accept]
    simp [expected,pc,limit,verdict]
  rw [jump,show twice table (start true (x+1) 0)=twice table ⟨6,x+1,0⟩ by rfl,←jump,drainX]
  simp [expected,pc,limit,verdict]
  split <;> split <;> first | omega | congr 1 <;> omega

theorem skip (v : Bool) (x y n : Nat) :
    expected v (x+1) (y+1) (n+1)=expected v x y n := by
  have e : limit v (x+1) (y+1)=limit v x y+1 := by
    cases v <;> simp [limit] <;> omega
  have a : pc v (x+1) (y+1) (n+1)=pc v x y n := by
    simp only [pc,e,verdict,show min (x+1) (y+1)=min x y+1 by omega,
      Nat.succ_le_succ_iff,Nat.succ_lt_succ_iff]
  simp only [expected,e,a]
  congr 1 <;> omega

theorem exact_state (v : Bool) (x y n : Nat) :
    runPairs (start v x y) n=expected v x y n := by
  induction n generalizing x y with
  | zero =>
    rw [expected,pc,if_pos (Nat.zero_le _)]
    simp [runPairs,atStart,Pair.source,iterateSource,start]
  | succ n ih =>
    cases x with
    | zero => exact boundaryY v y n
    | succ x =>
      cases y with
      | zero => exact boundaryX v x n
      | succ y =>
        rw [jump,show twice table (start v (x+1) (y+1))=start v x y by cases v <;> rfl,ih,skip]

theorem accept_iff (s : State 11) : stopped table s ↔ s.pc=8 := by
  exact (show ∀ q : Label 11, table q=.halt ↔ q=8 by decide +kernel) _

theorem label (v : Bool) (x y n : Nat) :
    let q := (runPairs (start v x y) n).pc
    (q=8 ∨ q=9 ↔ ready v x y n=true) ∧
    (q=8 ↔ ready v x y n=true ∧ verdict v x y=true) := by
  have w : min x y≤limit v x y := by cases v <;> simp [limit] <;> omega
  rw [exact_state]
  dsimp only [expected,pc,ready]
  rw [decide_eq_true_eq]
  split
  · rw [iff_false_intro (show ¬limit v x y<n by omega)]
    cases v <;> simp [entry] <;> omega
  split
  · cases verdict v x y <;> simp_all
  split <;> simp_all <;> omega

theorem halt (v : Bool) (x y n : Nat) :
    stopped table (runPairs (start v x y) n) ↔ ready v x y n=true ∧ verdict v x y=true :=
  (accept_iff _).trans (label v x y n).2

end Rule30.Two.Reach.Marker.Source
