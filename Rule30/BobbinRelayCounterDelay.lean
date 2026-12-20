import Rule30.BobbinRelayCounterVerdict

/-!
One fixed four-instruction CM2 table with an unbounded delay. After
draining Y it tests X. A zero loops through labels 1,2,3 and a debit
exits at 4. In the bounded physical family at depth Y+2, a single
cell of the already running construction can suppress or create the
entire remaining alarm. The ordinary runs have no edits.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Counter.Delay
open Two
open Two.Paths (history)
open Two.Ray (State Table Label)
open HiddenTile.Holly.Home
set_option Elab.async false

def table : CM.Table := [.decY 0,.decX 4,.incX,.decX 1]
def cpu : Table 4 := CM.program table
def input (x y : Nat) : State 4 := ⟨0,x,y⟩
def test (x : Nat) : State 4 := ⟨1,x,0⟩
def seed (x y : Nat) := board cpu (input x y) (y+2)
def patch (x y : Nat) (b : Bool) := override (m:=4) (seed x y) 0 (y+2) b
def cut (y : Nat) := contact (m:=4) 0 (y+2)
def delay (y : Nat) := after (m:=4) 0 (y+2)+965

theorem walk (x y : Nat) :
    iterateSource (Two.step cpu) (input x y) (y+1)=test x := by
  induction y with
  | zero => rfl
  | succ y ih => exact ih

theorem same (x z y : Nat) : history cpu (input x y) (y+1)=history cpu (input z y) (y+1) := by
  induction y with
  | zero => rfl
  | succ y ih =>
    rw [history];conv => rhs;rw [history]
    rw [List.cons.injEq]
    exact ⟨rfl,ih⟩

theorem free (x y : Nat) : LastFree cpu (input x y) (y+1) := by
  rw [LastFree,transition,walk]
  cases x <;> trivial

theorem decision (x y : Nat) :
    (before cpu (input x y) (y+2)).bit=decide (0<x) := by
  rw [before,actual,walk]
  cases x with
  | zero => rfl
  | succ x => rw [decide_eq_true (by omega)];rfl

theorem testResult (x y : Nat) :
    stopped cpu (iterateSource (Two.step cpu) (input x y) (y+2)) ↔ 0<x := by
  rw [transition,walk]
  cases x with
  | zero => exact iff_of_false (by unfold stopped;decide) (by omega)
  | succ x => exact iff_of_true rfl (by omega)

theorem noExit (n : Nat) :
    ¬stopped cpu (iterateSource (Two.step cpu) (test 0) n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 => unfold stopped;decide
    | n+3 => exact ih n (by omega)

theorem runs (x y : Nat) : CM.Terminates table ⟨0,x,y⟩ ↔ 0<x := by
  rw [←CM.partialRun,←CM.correct]
  change Halts (Two.step cpu) (stopped cpu) (input x y) ↔ _
  constructor
  · rintro ⟨i,g⟩
    by_cases v : 0<x
    · exact v
    have e := (Paths.by_horizon cpu (input x y) (y+1+i)).mpr ⟨i,by omega,g⟩
    have u (s : State 4) (j : Nat) :
        iterateSource (Two.step cpu) s (j+i)=
          iterateSource (Two.step cpu) (iterateSource (Two.step cpu) s j) i := by
      induction j generalizing s with
      | zero => rw [Nat.zero_add];rfl
      | succ j ih => rw [Nat.succ_add,iterateSource,ih];rfl
    rw [u,walk,show x=0 by omega] at e
    exact False.elim (noExit i e)
  exact fun v => ⟨y+2,(testResult x y).mpr v⟩

theorem ordinary (x y : Nat) : detector.eventually (seed x y) ↔ 0<x :=
  (bounded cpu (input x y) (y+2)).trans (testResult x y)

theorem contactBit (x y : Nat) : run (seed x y) (cut y) 4653=decide (x=0) := by
  have g := physical cpu (input x y) (j:=y+2) (Nat.le_refl _)
  rw [decision] at g
  exact g.trans (by cases x <;> simp)

theorem unchanged (x y : Nat) : patch x y (decide (0<x))=run (seed x y) (cut y) := by
  rw [←decision x y]
  exact Counter.ordinary cpu (input x y) (Nat.le_refl _)

theorem changed (x y : Nat) (i : Int) :
    patch x y (!(decide (0<x))) i ≠ run (seed x y) (cut y) i ↔ i=4653 := by
  rw [←decision x y]
  exact oneSite cpu (input x y) (Nat.le_refl (y+2)) i

theorem effect (x y : Nat) (b : Bool) (u : Nat) :
    detector.fires (run (patch x y b) u) ↔ u=delay y ∧ b=true := by
  have r := verdict cpu (input x y) (input b.toNat y) rfl (same x b.toNat y) (free _ _) u
  rw [decision,testResult,show decide (0<b.toNat)=b by cases b <;> rfl,
    show 0<b.toNat ↔ b=true by cases b <;> decide] at r
  exact r

theorem later (y : Nat) : y<cut y := by
  have a (n : Nat) : n≤clock (m:=4) 0 n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.lt_of_le_of_lt ih (growing _ _)
  have e := a (y+2)
  unfold cut contact start period
  omega

end Rule30.ForwardLoom.Bobbin.Relay.Counter.Delay
