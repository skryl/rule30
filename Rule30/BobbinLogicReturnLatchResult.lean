import Rule30.BobbinLogicReturnLatchCycle

/-! Two concrete controller tables. Each visits its own test label
again on every zero exit. Its positive exit retains both live counter
values until the halt label consumes them. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Latch
open Stack (Banks)
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false

def quit := Stack.finish ⟨0,[]⟩

def machine (first : Bool) : Bool → Two.Instr Bool
  | true => .halt
  | false => if first then .decX true false else .decY true false

def table (first : Bool) : Sample.Store Bool where
  frame := fun q => if q then ordinary quit else if first then left quit else right quit
  delay := fun q positive => if q then 49 else if positive then 46 else 1

theorem valid (first : Bool) : Sample.Valid (table first) (machine first) := by
  intro q
  cases q with
  | false =>
    cases first
    · exact right_check (a:=quit) (f:=table false) (q:=false) (r:=true) rfl rfl rfl rfl
    exact left_check (a:=quit) (f:=table true) (q:=false) (r:=true) rfl rfl rfl rfl
  | true =>
    rw [machine,Sample.ok,Sample.fast]
    intro x y
    rw [Sample.blank_eq]
    exact Stack.exit ⟨0,[]⟩ (Stack.count x) (Stack.count y)

theorem concrete (first : Bool) (x y : Nat) :
    (∃i,line source (Sample.install (table first) ⟨false,x,y⟩) i=[]) ↔
      (if first then x else y)≠0 := by
  have done (m n : Nat) : drains ((ordinary quit).load m n) :=
    ⟨50,by rw [ordinary_eq,quit,Stack.exit]⟩
  cases first
  · change (∃i,line source (literal (right quit) x y) i=[]) ↔ y≠0
    exact (right_halts quit x y).trans ⟨And.left,fun h => ⟨h,done ..⟩⟩
  change (∃i,line source (literal (left quit) x y) i=[]) ↔ x≠0
  exact (left_halts quit x y).trans ⟨And.left,fun h => ⟨h,done ..⟩⟩

variable {Q : Type}

/-- Arbitrary finite programs may use the released data, including the
decremented value. Only the continuation has a command budget. -/
theorem continueLeft (p : Q → Two.Instr Q) (q : Q) (x y k : Nat) :
    (∃i,line source (literal (left (Stack.program p k q)) x y) i=[]) ↔
      x≠0 ∧ Two.stopped p (iterateSource (Two.step p) ⟨q,x-1,y⟩ k) := by
  have f := Stack.bounded p ⟨q,x-1,y⟩ k
  rw [Fifo.halt,Stack.installed] at f
  rw [left_halts,←f]
  rfl

theorem continueRight (p : Q → Two.Instr Q) (q : Q) (x y k : Nat) :
    (∃i,line source (literal (right (Stack.program p k q)) x y) i=[]) ↔
      y≠0 ∧ Two.stopped p (iterateSource (Two.step p) ⟨q,x,y-1⟩ k) := by
  have f := Stack.bounded p ⟨q,x,y-1⟩ k
  rw [Fifo.halt,Stack.installed] at f
  rw [right_halts,←f]
  rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Latch
