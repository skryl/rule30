import Rule30.CollisionPolynomialAlarm
import Rule30.DoubleRelayBobbinTrackTwo

/-! A fixed eight-phase program from the two-counter compiler.
It consumes one unit of each counter per round. On imbalance the
program never halts and one counter grows forever. The physical
detector receives the factors, not a host test of balance. -/
namespace Rule30.Collision.Polynomial.Track
open DoubleRelay.Bobbin.Track
open Cutoff
open HiddenTile.Ivy.Fifo (Word)

def table : Fin 5 → Two.Instr (Fin 5)
  | 0 => .decX 1 2
  | 1 => .decY 0 3
  | 2 => .decY 3 4
  | 3 => .incX 3
  | _ => .halt

abbrev State := Two.Config (Fin 5)
def start (m n : Nat) : State := ⟨0,m,n⟩
def stopped (s : State) := Halts (Two.step table) (Two.stopped table) s
def exhausted (s : State) :=
  Halts CTS.next CTS.halted (CTS.initial (Binary.source table) (Binary.input table s))

theorem shift (s : State) (h : ¬Two.stopped table s) :
    stopped s ↔ stopped (Two.step table s) := by
  constructor
  · rintro ⟨k,d⟩
    cases k with
    | zero => exact (h d).elim
    | succ k => exact ⟨k,d⟩
  rintro ⟨k,d⟩
  exact ⟨k+1,d⟩

theorem growing (m n k : Nat) :
    iterateSource (Two.step table) ⟨3,m,n⟩ k=⟨3,m+k,n⟩ := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    change iterateSource (Two.step table) ⟨3,m+1,n⟩ k=_
    rw [ih,show m+1+k=m+(k+1) by omega]

theorem live (m n : Nat) : ¬stopped ⟨3,m,n⟩ := by
  rintro ⟨k,h⟩
  rw [growing] at h
  exact (by decide : ¬table 3=.halt) h

theorem balance (m n : Nat) : stopped (start m n) ↔ m=n := by
  induction m generalizing n with
  | zero =>
    rw [shift _ (by exact (by decide : ¬table 0=.halt))]
    change stopped ⟨2,0,n⟩ ↔ _
    rw [shift _ (by exact (by decide : ¬table 2=.halt))]
    cases n with
    | zero => exact iff_of_true ⟨0,rfl⟩ rfl
    | succ n => exact iff_of_false (live 0 n) (by omega)
  | succ m ih =>
    rw [shift _ (by exact (by decide : ¬table 0=.halt))]
    change stopped ⟨1,m,n⟩ ↔ _
    rw [shift _ (by exact (by decide : ¬table 1=.halt))]
    cases n with
    | zero => exact iff_of_false (live m 0) (by omega)
    | succ n => exact (ih n).trans (by omega)

theorem tag (m n : Nat) : exhausted (start m n) ↔ m=n :=
  (Binary.correct table _).trans (balance m n)

def signs (neg : Bool) (w : Word) : Poly := w.map fun b => ⟨neg,[b]⟩
def material (u v : Word) := signs false u ++ signs true v
def row (u v : Word) := input (material u v)
def counters (u v : Word) := start (u.count true) (v.count true)

theorem signs_value (neg : Bool) (w : Word) :
    value (signs neg w)=if neg then -(w.count true : Int) else (w.count true : Int) := by
  induction w with
  | nil => simp [signs,value]
  | cons a w ih =>
    rw [show signs neg (a::w)=⟨neg,[a]⟩::signs neg w by rfl,cons,ih]
    cases neg <;> cases a <;> simp [Term.value,score,List.count_cons] <;> omega

theorem zero (u v : Word) : value (material u v)=0 ↔ exhausted (counters u v) := by
  rw [material,add,signs_value,signs_value,counters,tag]
  simp only [Bool.false_eq_true,if_false,if_true]
  omega

theorem exact (u v : Word) (t : Nat) :
    detector.fires (run (row u v) t) ↔
      t=ring (material u v) ∧ exhausted (counters u v) := by
  rw [row,Polynomial.exact,zero]

theorem stationary (u v : Word) :
    detector.eventually (row u v) ↔ exhausted (counters u v) := by
  rw [row,Polynomial.stationary,zero]

theorem separates (m n : Nat) :
    detector.eventually (row (List.replicate m true) (List.replicate n true)) ↔ m=n := by
  rw [stationary,counters,tag]
  simp

end Rule30.Collision.Polynomial.Track
