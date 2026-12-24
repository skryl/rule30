import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatCycle

/-! Induction on a sequence of commands. The old bit for every
new contact is literally the output left by the preceding one.
The physical visit windows are disjoint and ordered. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat
open Carrier (ray)

abbrev Program := Nat → Command

def signal (p : Program) (t : Nat) := pulse (p (t/span)) (t%span)

def plays (x : Row) (p : Program) (k : Nat) :=
  ∀t : Nat,t<span*k → port x t=signal p t

def result (p : Program) (q : Bool) : Nat → Bool
  | 0 => q
  | n+1 => apply (p n) (result p q n)

def board (x : Row) (n : Nat) := ray x (span*n)

def release (x : Row) (n : Nat) := ray x (span*n+32)

theorem positive : 0<span := by decide

theorem duration : span=2736864 := by decide

theorem release_eq (x : Row) (n : Nat) : release x n=ray (board x n) 32 := Carrier.add _ _ _

theorem again (x : Row) (n : Nat) : board x (n+1)=ray (board x n) span := by
  rw [board,board,Nat.mul_succ,Carrier.add]

theorem readSignal (p : Program) (n t : Nat) (l : t<span) :
    signal p (span*n+t)=pulse (p n) t := by
  rw [signal,Nat.mul_add_mod,Nat.mod_eq_of_lt l,Nat.add_comm,
    Nat.add_mul_div_left _ _ positive,Nat.div_eq_of_lt l,Nat.zero_add]

theorem cyclic {p : Program} {k : Nat} (h : ∀n : Nat,p (n+k)=p n) (t : Nat) :
    signal p (t+span*k)=signal p t := by
  rw [signal,signal,Nat.add_mul_div_left _ _ positive,Nat.add_mul_mod_self_left,h]

variable {x : Row} {p : Program} {q : Bool} {k n : Nat}

theorem receiving (s : plays x p k) (l : n<k) : receives (board x n) (p n) := by
  intro u a
  have v := Nat.mul_le_mul_left span l
  rw [Nat.mul_succ] at v
  have b : span*n+u<span*k := by omega
  rw [board,port,←Carrier.add]
  exact (s _ b).trans (readSignal p n u a)

theorem enters (a : loaded x q) (s : plays x p k) (l : n≤k) :
    loaded (board x n) (result p q n) := by
  induction n with
  | zero =>
    have e : board x 0=x := by funext i;simp [board,ray,Rule30.run]
    rwa [e,result]
  | succ n ih =>
    rw [again,result]
    exact repeatable (ih (by omega)) (receiving s l)

structure Visit (x : Row) (p : Program) (q : Bool) (n : Nat) : Prop where
  old : board x n 58287=result p q n
  new : release x n 58287=result p q (n+1)
  dwell : Valid (release x n) (result p q (n+1)) 0
  retained : board x (n+1) 58287=release x n 58287
  ready : loaded (board x (n+1)) (result p q (n+1))

theorem visit (a : loaded x q) (s : plays x p k) (l : n<k) : Visit x p q n := by
  have b := enters a s (Nat.le_of_lt l)
  have c := receiving s l
  have d : release x n 58287=result p q (n+1) := by
    rw [release_eq,result]
    exact read (reload b c)
  have f := enters a s l
  refine ⟨read b,d,?_,(read f).trans d.symm,f⟩
  rw [release_eq,result]
  exact window b c

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat
