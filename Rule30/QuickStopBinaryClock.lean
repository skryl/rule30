import Rule30.QuickStopBinaryInput
import Rule30.QuickStopFourClock

/-! The same two-rule program. A unit of age now takes one tick.
The high cell itself carries the first bit of the appendant. -/
namespace Rule30.Quick.Stop.Free.Port.Pairs
open Rotor.Front.Pair.Compass.Queue
open Fast (Clock)
open Watched.Control.Motion.Vault.Ray (walk)

abbrev program := Loop.program
abbrev target := Loop.target
def current (s : Tape) := Flare.Focus.Path.state program (tape s)
def stamp (s : Tape) := Binary.elapsed program (tape s)

variable (s : Tape)

theorem returns : walk (word s) 1>>>36=word s>>>36 := by
  cases s with
  | empty => decide
  | four b c => cases b <;> cases c <;> decide
  | five b c d => cases b <;> cases c <;> cases d <;> decide

def clock := Port.Queue.mount (ready s) (upper s) (by decide) 36 0 (Binary.age 0 (tape s)) (returns s)
def reader (x : Row) := clock (decode x)

theorem loaded : Binary.Loaded (clock s) program := by
  have h : (List.ofFn fun i : Fin (Fast.raw program).length =>
      (word s).testBit (36+i.val))=Fast.raw program := by
    cases s with
    | empty => decide
    | four b c => cases b <;> cases c <;> decide
    | five b c d => cases b <;> cases c <;> cases d <;> decide
  apply Eq.trans _ h
  unfold Binary.table
  congr 1
  funext i
  rw [←upper s]
  exact congrArg (start s) (show (96:Int)+↑i.val=60+↑(36+i.val:Nat) by omega)

theorem read :
    let c := reader (start s)
    c.x=start s ∧ c.d=96 ∧ c.P=1 ∧ c.E=Binary.age 0 (tape s) ∧
      ∀ n,Binary.table c 2 (c.row n)=[true,false] := by
  simp only [reader,initial]
  exact ⟨rfl,rfl,rfl,rfl,Binary.read _ (loaded s)⟩

theorem raw (i : Nat) : Binary.Report (clock s) [0,2] 0 i 0 ↔
    target.marked (current s i) :=
  (Binary.markedStep (clock s) (p:=target) (loaded s) (Binary.start _ (w:=tape s) rfl) i).symm

def shift (k : Nat) := match k with
  | 0 => 33
  | 1 => 32
  | 2 => 30
  | 3 => 29
  | _ => 27

theorem taps (k : Nat) (l : k<5) :
    (clock s).tap (k+1)=60+↑(shift k) := by
  apply (clock s).locate ((upper s).higher (shift k)) _
  rw [show (clock s).P=1 from rfl]
  have h : ∀ j : Fin 5,
      walk (word s>>>shift j.val) (1*2^(j.val+1))=(word s>>>shift j.val) ^^^ 1 := by
    cases s with
    | empty => decide +kernel
    | four b c => cases b <;> cases c <;> decide +kernel
    | five b c d => cases b <;> cases c <;> cases d <;> decide +kernel
  exact h ⟨k,l⟩

theorem right : Flare.Prefix.End (start s) 96 := by
  constructor
  · have v : start s 96=(word s).testBit 36 := upper s 36
    rw [v]
    cases s with
    | empty => decide
    | four b c => cases b <;> cases c <;> decide
    | five b c d => cases b <;> cases c <;> cases d <;> decide
  intro i hi
  rw [show i=60+↑(i-60).toNat by omega,upper s (i-60).toNat]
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

end Rule30.Quick.Stop.Free.Port.Pairs
