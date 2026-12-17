import Rule30.BobbinLogicDigitsHeader

/-! One fixed template per finite source program and command budget.
The input supplies only its two unary registers. An actual successor
template is generated at each command. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Quinary
open HiddenTile.Ivy.Fifo (Word line table tick)
open Drift (Sends flat)
set_option Elab.async false

def endWord (d : Digit) : Tape := if d = 3 then [] else [0]

def verdict : Form := select (fun p => Drift.deposit 74 (endWord p))

def job (p : CTS.Program) (t : Nat) : Nat → Form
  | 0 => .join header verdict
  | k+1 => .join header (lift (table p t) (job p (t+1) k))

def state (p : CTS.Program) (w : Word) (t k : Nat) :=
  State.mk 4 (eval (line p w t) (job p t k))

theorem image_at (p : CTS.Program) (w : Word) (t k : Nat) :
    ∃ u, state p w t k = ⟨4,image (line p w t) u⟩ := by
  cases k with
  | zero => exact ⟨eval _ verdict,rfl⟩
  | succ k => exact ⟨eval _ (lift (table p t) (job p (t+1) k)),rfl⟩

theorem cycle {w : Word} {f : Form} {v : Tape}
    (h : Sends (flat 110) (eval w f) (flat 110) v) :
    turns ⟨4,eval w (.join header f)⟩ 110 = ⟨4,v⟩ := by
  have a : Sends (flat 110) (eval w (.join header f)) (flat 110) v := (clear w).join h
  rw [Spool.held a.1,←Drift.flat,a.2]

theorem step (p : CTS.Program) (w : Word) (t k : Nat) :
    turns (state p w t (k+1)) 110 = state p w (t+1) k := by
  rw [state,job,state,tick]
  exact cycle (lift_ok ..)

theorem many (p : CTS.Program) (w : Word) (t j k : Nat) :
    turns (state p w t (j+k)) (110*j) = state p w (t+j) k := by
  induction j generalizing t with
  | zero => rw [Nat.zero_add,Nat.mul_zero,Nat.add_zero]; rfl
  | succ j ih =>
    rw [Nat.succ_add,Nat.mul_succ,Nat.add_comm (110*j),turns.add,step,ih,
      show t+1+j = t+(j+1) by omega]

theorem finish (p : CTS.Program) (w : Word) (t : Nat) :
    turns (state p w t 0) 110 = ⟨4,if line p w t = [] then [] else [0]⟩ := by
  have h := (select_ok (line p w t) (fun d => Drift.deposit 74 (endWord d))).thenRun
    (Drift.deposit_ok _ _)
  have a : Sends (flat 110) (eval (line p w t) verdict) (flat 110)
      (endWord (phase (first (line p w t)))) := h
  simp only [endWord,empty] at a
  exact cycle a

end Rule30.ForwardLoom.Bobbin.Fifo.Quinary
