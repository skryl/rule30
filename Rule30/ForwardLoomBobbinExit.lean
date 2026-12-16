import Rule30.ForwardLoomBobbinExitMarker
import Rule30.ForwardLoomBobbinExitWatch
import Rule30.ForwardLoomBobbinSuffixErase

/-! A two-bit counter with a scheduled exit on the actual five-rule
source. Only the first bit of a1 varies. Both alternatives use the
same suffix. At the fourth reading of the last round the data are a0
and the high bit at phase three determines the first decoder phase.
Each branch permits an arbitrary continuation after finite cleanup. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Counter.Exit
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

theorem entered (n : Nat) (u : Tape) (a : Bool) :
    turns (scan 0 (word n u a)) (rounds n)=⟨4,digits a++u⟩ := by
  obtain ⟨t,p,e⟩ := fourth n u a
  have g := scan.write 1 (cell 0 false (a,true))
  rw [cellLength] at g
  have f : (scan 1 (cell 0 false (a,true))).write=1 := g
  have k := Exact.unlock 1 ⟨4,u⟩
  rw [send] at k
  rw [←Fifo.exact,t,read,p,e,scan.append,f,k]
  rfl

theorem arrival (n : Nat) (u v : Tape) (a : Bool) :
    turns (scan 0 (word n (program u v) a)) (rounds n+5)=
      ⟨last a,rest a++(if a then v else u)⟩ := by
  rw [turns.add,entered,choose]

theorem continuations (x y : State) :
    ∃u : Tape, ∃i j : Nat, ∀n a,
      turns (scan 0 (word n u a)) (rounds n+5+(if a then j else i))=
        (if a then y else x) := by
  obtain ⟨i,_,s⟩ := Suffix.fixed (last false) (rest false)
  obtain ⟨j,_,t⟩ := Suffix.fixed (last true) (rest true)
  obtain ⟨v,l,_⟩ := s x
  obtain ⟨w,r,_⟩ := t y
  refine ⟨program v w,i,j,?_⟩
  intro n a
  rw [turns.add,arrival]
  cases a
  · exact l
  exact r

theorem exit (x y : Word) :
    ∃u : Tape, ∀n a,
      (∃t,line source (word n u a) t=[]) ↔ ∃t,line source (if a then y else x) t=[] := by
  obtain ⟨u,i,j,h⟩ := continuations (scan 0 x) (scan 0 y)
  refine ⟨u,?_⟩
  intro n a
  rw [halt,halt,Depth.drop _ (rounds n+5+(if a then j else i)),h]
  cases a <;> rfl

theorem haltOrCount (w : Ring.Bank) :
    ∃u : Tape, ∀n a, (∃t,line source (word n u a) t=[]) ↔ a=true := by
  obtain ⟨u,g⟩ := exit (Counter.seed w) []
  refine ⟨u,?_⟩
  intro n a
  rw [g]
  cases a
  · exact iff_of_false (fun ⟨k,e⟩ => live w k e) (by decide)
  exact iff_of_true ⟨0,rfl⟩ rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Counter.Exit
