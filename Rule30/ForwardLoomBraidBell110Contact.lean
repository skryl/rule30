import Rule30.ForwardLoomBraidBell110Series

/-! At tick 17 the actual cell at site −1 becomes the enable for
the receiver. Either choice of this one cell leaves the common
control half-line intact and permits indefinitely many more laps. -/
namespace Rule30.ForwardLoom.Braid.Bell110
open Pulse110 (Phase)
open Routing.Op (LeftEq)

def sender (x : Row) (k : Nat) := mid (atTurn x k)
def changed (x : Row) (k : Nat) (d : Bool) := finish (edit (sender x k) 8 d)
def wire (x : Row) (k : Nat) := run x (39*k+17) (site k-1)
def missing (x : Row) (k : Nat) :=
  run x (39*k+17) (site k-4)=false ∧ run x (39*k+39) (site k-13)=false

theorem senderAt (s : Phase) (e : Row) (k : Nat) :
    let x := sender (seed s e) k
    LeftEq x (receive.load deck) ∧ Ready x (stage (value s k)) ∧
      allowed (value s k) (x 8) := by
  obtain ⟨l,h⟩ := runAll s e k
  exact emit (y:=receive.load deck) (l.trans installed) h

theorem wireAt (x : Row) (k : Nat) : wire x k=sender x k 8 := by
  rw [wire,sender,mid,atTurn,view_run,view,view,←run_add]
  congr 1

theorem twoInputs (e : Row) (k : Nat) :
    let x := seed .high e
    let n := 4*k
    Ready (sender x n) .low ∧ wire x n=true ∧
    Ready (sender x (n+1)) .low ∧ wire x (n+1)=false := by
  obtain ⟨_,a,b⟩ := senderAt .high e (4*k)
  obtain ⟨_,c,d⟩ := senderAt .high e (4*k+1)
  rw [cycle] at a b
  rw [value,cycle] at c d
  dsimp only
  rw [wireAt,wireAt]
  exact ⟨a,b.1 rfl,c,d.2 rfl⟩

theorem changedRun (s : Phase) (e : Row) (k : Nat) (d : Bool) :
    let x := seed s e
    let z := changed x k d
    LeftEq z deck ∧ Ready z (Phase.advance d (stage (value s k))) := by
  obtain ⟨a,b,_⟩ := senderAt s e k
  have r := force a b d
  rw [Phase.correct] at r
  exact r

theorem afterChange (s : Phase) (e : Row) (k r : Nat) (d : Bool) :
    let z := atTurn (changed (seed s e) k d) r
    LeftEq z deck ∧ Ready z (value (Phase.advance d (stage (value s k))) r) := by
  obtain ⟨a,b⟩ := changedRun s e k d
  exact follow _ _ a b

theorem effect (s : Phase) (e : Row) (k : Nat) (h : stage (value s k)=.low) :
    let x := seed s e
    Pulse110.read (changed x k false)=Phase.middle.data ∧
    Pulse110.read (changed x k true)=Phase.rise.data := by
  have a := (changedRun s e k false).2
  have b := (changedRun s e k true).2
  rw [h] at a b
  exact ⟨Pulse110.Holds.readout a,Pulse110.Holds.readout b⟩

theorem breakIff (s : Phase) (e : Row) (k : Nat) :
    missing (seed s e) k ↔ value s k=.high := by
  have f := congrArg Pulse110.Data.b
    (Pulse110.Holds.readout (senderAt s e k).2.1)
  have g := congrArg Pulse110.Data.b (Pulse110.Holds.readout (runAll s e (k+1)).2)
  rw [again,value] at g
  dsimp only [Pulse110.read] at f g
  rw [sender,mid,atTurn,view_run,view,view,←run_add] at f
  rw [next,atTurn,view_run,view,view,←run_add] at g
  rw [show site k+(-9+5)=site k-4 by omega] at f
  rw [show site k+(-18+5)=site k-13 by omega] at g
  rw [missing,f,g]
  cases value s k <;> decide

end Rule30.ForwardLoom.Braid.Bell110
