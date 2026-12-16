import Rule30.CopperCarillonLogic

/-! Tape-independent finite-state checks for one eight-command group. Only the fourth-offset decision can generate consecutive lamp indications. -/
namespace Rule30.Copper.Carillon
open DoubleRelay.Bobbin
open MovingReel
open CyclicScan hiding first
open HiddenTile.Ivy.Fifo (Word)
open Track.Latch (Emitter read Alarm)

set_option Elab.async false

open Token

def input (a b c d : Bool) : Nat → Bool
  | 0 => a
  | 2 => b
  | 4 => c
  | 8 => d
  | _ => false

def flow (r : Token) (a b c d : Bool) : Nat → Token
  | 0 => r
  | j+1 => act j (input a b c d j) (flow r a b c d j)

def after (r : Token) (a b : Bool) :=
  if a then first else if r=first ∧ b=true then second else clear
def issued (r : Token) (a c : Bool) := r=second ∧ a=false ∧ c=true

theorem finished (r : Token) (a b c d : Bool) : flow r a b c d 8=after r a b := by
  cases r <;> cases a <;> cases b <;> cases c <;> rfl

theorem pairOnly (r : Token) (a b c d : Bool) (i : Nat) (h : i<8) :
    flow r a b c d (i+1)=hot ∧ flow r a b c d (i+2)=hot ↔ i=4 ∧ issued r a c := by
  have z : ∀r a b c d,∀i : Fin 8,
      flow r a b c d (i.val+1)=hot ∧ flow r a b c d (i.val+2)=hot ↔
        i.val=4 ∧ issued r a c := by
    intro t x y z u
    cases t <;> cases x <;> cases y <;> cases z <;> cases u <;> unfold issued <;> decide
  exact z r a b c d ⟨i,h⟩

variable (s : Stream)
def previous (k : Nat) := store s (8*k)
def runGroup (k : Nat) := flow (previous s k) (s (8*k)) (s (8*k+2)) (s (8*k+4)) (s (8*k+8))

theorem rowAt (k i : Nat) (h : i≤9) : store s (8*k+i)=runGroup s k i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [←Nat.add_assoc,store,ih (by omega),runGroup,flow]
    have f : ∀r,act (8*k+i) (s (8*k+i)) r=
        act i (input (s (8*k)) (s (8*k+2)) (s (8*k+4)) (s (8*k+8)) i) r := by
      intro r
      rw [act,act,show (8*k+i)%8=i%8 by omega]
      have d : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by omega
      rcases d with h|h|h|h|h|h|h|h|h <;> subst i <;> rfl
    exact f _

theorem advance (k : Nat) : previous s (k+1)=after (previous s k) (s (8*k)) (s (8*k+2)) := by
  rw [previous,Nat.mul_succ,rowAt _ _ _ (by decide)]
  exact finished _ _ _ _ _

theorem double (k i : Nat) (h : i<8) :
    store s (8*k+i+1)=hot ∧ store s (8*k+i+2)=hot ↔
      i=4 ∧ issued (previous s k) (s (8*k)) (s (8*k+4)) := by
  rw [Nat.add_assoc,Nat.add_assoc,rowAt _ _ _ (by omega),rowAt _ _ _ (by omega)]
  exact pairOnly _ _ _ _ _ _ h

end Rule30.Copper.Carillon
