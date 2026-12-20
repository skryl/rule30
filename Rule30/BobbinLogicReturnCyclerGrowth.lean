import Rule30.BobbinLogicReturnCyclerBud
import Rule30.BobbinLogicEnergyResult

/-! A single shared setup feeds the regenerated locations. During a
pass five locations become six. The next pass can start directly on
that output whenever the number of locations is divisible by five.
The number of supplied passes is finite. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Bud
open Action (act below rep)
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 10000

def frame (i : Digit) := 0 :: (path 5 i).dropLast

theorem closes (i : Digit) (k : Nat) :
    0::rep (path 5 i) k = rep (frame i) k ++ [0] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Action.rep.back,Action.rep.back,←List.cons_append,ih,List.append_assoc,List.append_assoc]
    rfl

theorem lengths (i : Digit) (k : Nat) :
    (rep (frame i) k).length=105*k ∧ (rep (path 5 i) k).length=105*k := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [rep,rep,List.length_append,List.length_append,ih.1,ih.2,
      show (frame i).length=105 from rfl,show (path 5 i).length=105 from rfl]
    constructor <;> omega

theorem passes (i : Digit) (k n : Nat) :
    Sends (rep (path 5 i) k) (rep unit (5^k*n))
      (rep (path 5 i) k) (rep unit (6^k*n)) := by
  induction k generalizing n with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [rep,Nat.pow_succ',Nat.pow_succ, Nat.mul_assoc 5,Nat.mul_assoc _ 6]
    have h := six i (5^k*n)
    rw [Nat.mul_left_comm 6 (5^k) n] at h
    exact h.thenRun (ih _)

def board (v : Tape) (n : Nat) : State := ⟨0,v++rep unit n⟩

theorem run {i : Digit} {k : Nat} {v w : Tape}
    (h : Sends (rep (frame i) k) v (rep (path 5 i) k) w) (n : Nat) :
    turns (board v (5^k*n)) (105*k)=board w (6^k*n) := by
  have g := h.join (passes i k n)
  have e := Scale.closes (a:=v++rep unit (5^k*n)) (p:=0) (q:=0) (i:=rep (frame i) k)
    (by rw [g.1,closes])
  rw [(lengths i k).1,g.2] at e
  exact e

def setup (i : Digit) (k : Nat) (w : Tape) :=
  Drift.convert (rep (frame i) k) (rep (path 5 i) k) w

theorem supplied (i : Digit) (k : Nat) (w : Tape) :
    Sends (rep (frame i) k) (setup i k w) (rep (path 5 i) k) w :=
  Drift.realizes _ _ _ ((lengths i k).1.trans (lengths i k).2.symm)

def input (i : Digit) (k n : Nat) (w : Tape) :=
  Energy.literal 0 (setup i k w ++ rep unit (5^k*n))

theorem binary (i : Digit) (k n : Nat) (w : Tape) :
    let x := input i k n w
    Fifo.read x (stamp x (105*k))=board w (6^k*n) := by
  dsimp only
  rw [Fifo.exact,input,Energy.install]
  exact run (supplied i k w) n

theorem checkpoint (i : Digit) (j l n : Nat) (w : Tape) :
    let x := input i (j+l) n w
    ∃v, Sends (rep (frame i) l) v (rep (path 5 i) l) w ∧
      Fifo.read x (stamp x (105*j))=board v (6^j*(5^l*n)) := by
  dsimp only
  obtain ⟨a,b⟩ := supplied i (j+l) w
  rw [Action.rep.add,Action.rep.add,Action.extend] at a
  rw [Action.rep.add,Action.below.append] at b
  have d := congrArg (List.take (105*j)) a
  rw [←(lengths i j).2] at d
  have len : (act (setup i (j+l) w) (rep (frame i) j)).length=(rep (path 5 i) j).length := by
    rw [Action.length,(lengths i j).1,(lengths i j).2]
  rw [List.take_left,←len,List.take_left] at d
  rw [d,List.append_cancel_left_eq] at a
  refine ⟨_,⟨a,b⟩,?_⟩
  rw [Fifo.exact,input,Energy.install,Nat.pow_add,Nat.mul_assoc]
  exact run (i:=i) (k:=j) ⟨d,rfl⟩ (5^l*n)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Bud
