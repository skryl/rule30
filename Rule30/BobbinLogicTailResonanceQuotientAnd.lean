import Rule30.BobbinLogicTailResonanceQuotientProgram

/-! A regression example for reentry. The first branch decides whether
to preserve or clear the next low digit before testing it. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance.Quotient.Clock.Conjunction
open HiddenTile.Ivy.Fifo (line)
open Subst
set_option Elab.async false

def result (b : Bool) : Tape := if b then [] else [0]
def table : Table Bool := fun stage b =>
  if stage then .finish (result b) else .advance (if b then 5 else 4) 0 true

def input (n : Nat) := load (compile table 2 false) n

theorem computation (n : Nat) (a b : Bool) :
    Trace table false (count (count n b) a) 2 (result (a && b)) := by
  apply Trace.more (m:=if a then 5 else 4) (d:=0) (j:=true) (count n b) rfl
  have h : 0+Rebase.scalar (if a then 5 else 4)*count n b=
      count ((if a then 6 else 5)*n+Ramp.label b) (a && b) := by
    cases a <;> cases b <;> simp [count,Rebase.scalar,Ramp.label] <;> omega
  rw [h]
  exact Trace.done _ (b:=a&&b) rfl

theorem reported (n : Nat) (a b : Bool) :
    let u := input (count (count n b) a)
    read u (stamp u 175)=⟨0,result (a && b)⟩ := by
  have k := binary (finite table) (computation n a b)
  have stay : turn ⟨0,result (a && b)⟩=⟨0,result (a && b)⟩ := by
    cases a <;> cases b <;> rfl
  exact k.trans stay

theorem halts (n : Nat) (a b : Bool) :
    (∃j,line source (input (count (count n b) a)) j=[]) ↔ (a && b)=true := by
  rw [input,exhaust (finite table) (computation n a b)]
  cases a && b with
  | true => exact iff_of_true ⟨0,rfl⟩ rfl
  | false =>
    have h (k : Nat) : turns ⟨0,result false⟩ k=⟨0,[0]⟩ := by
      induction k with
      | zero => rfl
      | succ k ih => rw [turns,ih];rfl
    refine iff_of_false ?_ (by decide)
    rintro ⟨k,z⟩
    rw [h] at z
    contradiction

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance.Quotient.Clock.Conjunction
