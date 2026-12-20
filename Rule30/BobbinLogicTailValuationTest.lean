import Rule30.BobbinLogicTailAffineProgram
import Rule30.BobbinLogicReturnValuationDriver

/-! Five asynchronous transition checks for the valuation program.
There is no requirement that either control word be copied literally
or that both modes have the same repeated unit. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Valuation.Test
open HiddenTile.Ivy.Fifo (line)
open Tail.AffineTest
open Tail.Trio (Site digit)
open Radix (Register)
set_option Elab.async false

variable {r : Phase → Register}

def Joins (r : Phase → Register) :=
  ∀s i,(s≠.scale ∨ i≠1) → Agree (Tail.AffineTest.before r s i) (after op next result r s i)

def Five (r : Phase → Register) :=
  ∀s i,(s≠.scale ∨ i≠1) → Certified (Tail.AffineTest.before r s i) (after op next result r s i)

theorem joins (h : Five r) : Joins r := fun s i l => agrees (h s i l)

theorem realizes (h : Joins r) : Realizes op next result r := by
  intro s i
  by_cases l : s≠.scale ∨ i≠1
  · exact h s i l
  have x : s=.scale := Classical.byContradiction (fun y => l (.inl y))
  have y : i=1 := Classical.byContradiction (fun z => l (.inr z))
  subst s i
  exact fun _ => ⟨0,0,rfl⟩

theorem uniform (h : Joins r) (t z : Nat) (b : Bool) :
    (∃u,line Bobbin.source (Radix.tape (r .scale) (count (size t z b))) u=[]) ↔ b=true :=
  verdict (realizes h) (executes t z b (Nat.le_refl _))

open Tail Tail.Trio

def register (c : Phase → Tape) (s : Phase) : Register := ⟨0,[],unit,c s⟩

theorem ordinary (c : Phase → Tape) (s : Phase) (n : Nat) :
    Radix.input (register c s) n=board (c s) n := rfl

theorem targetAt (c : Phase → Tape) (s : Phase) (i : Site) (n : Nat) :
    Radix.input (after op next result (register c) s i) n=
      board (target c s i) (Branch.eval (op s i) n) := by
  unfold after target
  cases op s i with
  | none => exact stopAt _ _
  | some o => rw [←Radix.regroup.exact,Nat.add_comm];rfl

theorem extendsRecurs {c : Phase → Tape} (h : Recurs c) : Joins (register c) := by
  intro s i l n
  obtain ⟨k,e⟩ := h s i l n
  refine ⟨k,0,?_⟩
  rw [←Tail.AffineTest.start,ordinary,targetAt]
  exact e

theorem standard {c : Phase → Tape} (h : Joins (register c)) (t z : Nat) (b : Bool) :
    (∃u,line Bobbin.source (Trio.tape (c .scale) (count (size t z b))) u=[]) ↔ b=true :=
  uniform h t z b

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Valuation.Test
