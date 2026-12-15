import Rule30.QuickStopFourInput

/-! One literal two-bit appendant. The external observer
uses the initial row to recover all its calibration data. -/
namespace Rule30.Quick.Stop.Free.Port.Loop
open Rotor.Front.Pair.Compass.Queue
open Fast (Clock)
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)

def program : CTS.Program where
  size := 2
  positive := by decide
  rules i := if i.val=0 then [] else [true,false]

def target : Plan.Target where
  prog := program
  mark := ⟨0,by decide⟩
  width := 2
  expands := by decide
  fits := by
    intro i
    change (if i.val=0 then [] else [true,false]).length≤2
    split <;> decide

def current (s : Tape) := Flare.Focus.Path.state program (tape s)
def stamp (s : Tape) (i : Nat) := 2*Four.elapsed program (tape s) i

variable (s : Tape)

theorem returns : walk (word s) 2>>>35=word s>>>35 := by
  cases s with
  | empty => decide
  | single a => cases a <;> decide
  | pair a b => cases a <;> cases b <;> decide
  | triple a b c => cases a <;> cases b <;> cases c <;> decide

def clock := Port.Queue.mount (ready s) (upper s) (by decide) 35 1 (Four.age 0 (tape s)) (returns s)
def reader (x : Row) := clock (decode x)

theorem loaded : (clock s).Loaded program := by
  have h : (List.ofFn fun i : Fin (Fast.raw program).length =>
      (walk (word s) 1).testBit (36+i.val))=Fast.raw program := by
    cases s with
    | empty => decide
    | single a => cases a <;> decide
    | pair a b => cases a <;> cases b <;> decide
    | triple a b c => cases a <;> cases b <;> cases c <;> decide
  apply Eq.trans _ h
  unfold Clock.table
  congr 1
  funext i
  rw [←(upper s).run 1 (36+i.val)]
  change frame (start s) 1 (84+1+↑i.val)=_
  exact congrArg (frame (start s) 1)
    (show (84:Int)+1+↑i.val=49+↑(36+i.val:Nat) by omega)

theorem read :
    let c := reader (start s)
    c.x=start s ∧ c.d=84 ∧ c.P=2 ∧ c.E=Four.age 0 (tape s) ∧
      ∀ n,c.table 2 (c.row n)=[true,false] := by
  simp only [reader,initial]
  exact ⟨rfl,rfl,rfl,rfl,(clock s).rawRead (loaded s)⟩

theorem raw (i : Nat) : Four.Report (clock s) [0,2] 0 i 0 ↔
    target.marked (current s i) :=
  (Four.markedStep (clock s) (p:=target) (loaded s) (Four.start _ (w:=tape s) rfl) i).symm

theorem first : (clock s).tap 0=82 := by
  apply (clock s).locate ((upper s).higher 33) 0
  rw [show (clock s).P=2 from rfl]
  cases s with
  | empty => decide
  | single a => cases a <;> decide
  | pair a b => cases a <;> cases b <;> decide
  | triple a b c => cases a <;> cases b <;> cases c <;> decide

theorem second : (clock s).tap 2=79 := by
  apply (clock s).locate ((upper s).higher 30) 2
  rw [show (clock s).P=2 from rfl]
  cases s with
  | empty => decide
  | single a => cases a <;> decide
  | pair a b => cases a <;> cases b <;> decide
  | triple a b c => cases a <;> cases b <;> cases c <;> decide

theorem last (a b c : Bool) :
    (clock (.triple a b c)).tap 4=49+↑(third a b) := by
  apply (clock _).locate ((upper _).higher (third a b)) 4
  rw [show (clock (.triple a b c)).P=2 from rfl]
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem right : Flare.Prefix.End (start s) 85 := by
  constructor
  · have v : start s 85=(word s).testBit 36 := upper s 36
    rw [v]
    cases s with
    | empty => decide
    | single a => cases a <;> decide
    | pair a b => cases a <;> cases b <;> decide
    | triple a b c => cases a <;> cases b <;> cases c <;> decide
  intro i hi
  rw [show i=49+↑(i-49).toNat by omega,upper s (i-49).toNat]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (size s).2
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem unique {s r : Tape} {t u : Nat}
    (h : run (start s) t=run (start r) u) : s=r ∧ t=u := by
  have f := Flare.Retry.Edge.later (right s) t
  rw [h] at f
  have e := f.unique (Flare.Retry.Edge.later (right r) u)
  have q : t=u := by omega
  subst u
  have w : walk (word s) t=walk (word r) t := by
    apply Nat.eq_of_testBit_eq
    intro i
    have l := (upper s).run t i
    rw [Ruler.frame,h] at l
    exact l.symm.trans ((upper r).run t i)
  have d := Flare.Retry.Anchor.Runway.walkUnique w
  have y : start s=start r := by rw [start,start,load,load,d]
  exact ⟨(initial s).symm.trans ((congrArg decode y).trans (initial r)),rfl⟩

end Rule30.Quick.Stop.Free.Port.Loop
