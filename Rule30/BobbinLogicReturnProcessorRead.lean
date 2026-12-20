import Rule30.BobbinLogicReturnProcessorDelay

/-! A nondestructive read of one packet. The first eight coordinates
select independent words. The final two deliver literal digits and
leave their incoming phases unchanged. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Query.Processor
open Drift (Sends)
open Frame
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000

def head (b : Bool) : Tape :=
  if b then [1,4,0,1,4,0,1,0] else [1,0,4,0,0,0,1,0]

def selector : Bool → Digit → Tape
  | false, ⟨0,_⟩ => [1,0,3,3,4,4,2,1,1,1,0,0,0,1,0,0,3,1,2,2,1,1,1,0,0,2,0,4,3,1,1,0,0,0,4,0,4,0,0,3,1,1]
  | false, ⟨1,_⟩ => [4,2,0,2,2,2,0,0,3,3,3,4,3,4,0,2,4,4,2,2,0,3,1,4,0,2,0,0,1,1,1,1]
  | false, ⟨2,_⟩ => [4,3,3,4,3,1,0,2,2,2,2,1,2,2,4,1,1,0,1,0,4,3,2,4,2,1,1,0,0,0,1,1,1,0,0,4,0,3,1,1]
  | false, ⟨3,_⟩ => [1,0,3,3,1,1,0,2,0,1,0,4,2,0,0,1,4,3,1,0,3,4,2,4,4,4,4,2,1,1,0,0,0,4,0,0,4,0,0,3,1,1]
  | false, _ => [1,0,1,3,4,3,3,4,3,1,0,0,0,4,4,4,4,0,0,0,2,4,0,0,2,4,4,4,4,2,1,1,0,0,0,4,4,0,0,3,1,1]
  | true, ⟨0,_⟩ => [1,0,4,1,1,1,1,3,4,3,1,4,4,2,4,3,3,1,1,1,0,0,0,3,3,2,4,1,2,4,3,0,0,3,1,4,3,4,2,4,4,0,3,1,1]
  | true, ⟨1,_⟩ => [1,0,3,3,1,1,3,4,4,1,0,1,1,2,2,2,4,1,0,1,1,4,1,0,3,0,0,0,0,4,2,1,2,1,0,0,0,1,0,0,0,4,0,3,1,1]
  | true, ⟨2,_⟩ => [4,2,2,0,1,4,1,0,0,4,0,0,1,3,4,3,1,1,1,2,1,0,3,3,2,4,4,4,0,4,2,1,1,0,0,0,4,0,0,4,0,0,3,1,1]
  | true, ⟨3,_⟩ => [4,2,2,0,3,3,1,3,4,3,1,1,0,4,1,4,4,2,2,0,3,0,0,0,3,4,2,2,4,3,4,3,3,1,0,0,0,4,0,0,4,0,0,3,1,1]
  | true, _ => [4,2,0,2,2,3,3,1,1,1,1,2,4,3,1,1,2,1,4,2,4,2,2,4,1,1,1,0,2,0,0,4,3,1,1,0,0,0,4,0,4,0,0,3,1,1]

def final : Digit → Tape
  | ⟨0,_⟩ => [2]
  | ⟨1,_⟩ => [3,1,3,3,3,3]
  | ⟨2,_⟩ => [1]
  | ⟨3,_⟩ => [3,3,1,0,1,1,1,1,3,3,3]
  | _ => [3,3,1,1,0,1,1,1,3,3,3]

def cell (a : Bool) (d : Digit) := (final d).flatMap (selector a)

def readout (f : Bool → Tape) :=
  (f false).flatMap (cell false) ++ (f true).flatMap (cell true)

theorem first (a b : Bool) (d : Digit) :
    Sends (head b) (selector a d) (head b) (if a=b then [d] else []) := by
  apply Reel.sound
  cases a <;> cases b <;> decide +revert +kernel

theorem last (d : Digit) : Sends [4,0] (final d) [4,0] [d] := by
  apply Reel.sound
  decide +revert +kernel

theorem packet (a b : Bool) (u : Tape) :
    Sends (head b) (u.flatMap (selector a)) (head b) (if a=b then u else []) := by
  induction u with
  | nil => rw [ite_self]; exact Sends.empty _
  | cons d u ih =>
    have h := (first a b d).join ih
    by_cases g : a=b <;> simpa [g] using h

theorem cell_size (a : Bool) (d : Digit) : 1≤(cell a d).length ∧ (cell a d).length≤506 := by
  cases a <;> decide +revert +kernel

theorem one_cell (a b : Bool) (d : Digit) :
    Emits [wait b] (cell a d) [wait b] (if a=b then [d] else []) := by
  apply once
  · rw [show phases (wait b)=head b++[4,0] by cases b <;> rfl]
    have h := packet a b (final d)
    split at h
    · rename_i g
      rw [if_pos g]
      exact h.thenRun (last d)
    rename_i g
    rw [if_neg g]
    exact h.thenRun (Sends.empty _)
  split
  · exact (cell_size a d).1
  exact Nat.zero_le _

theorem many (a b : Bool) (u : Tape) :
    Emits [wait b] (u.flatMap (cell a)) [wait b] (if a=b then u else []) := by
  induction u with
  | nil => rw [ite_self]; exact idle _
  | cons d u ih =>
    have h := (one_cell a b d).join ih
    by_cases g : a=b <;> simpa [g] using h

theorem choose (b : Bool) (f : Bool → Tape) :
    Emits [wait b] (readout f) [wait b] (f b) := by
  have h := (many false b (f false)).join (many true b (f true))
  cases b <;> simpa [readout] using h

theorem readout_size (f : Bool → Tape) :
    (readout f).length≤506*((f false).length+(f true).length) := by
  have g (a : Bool) (u : Tape) : (u.flatMap (cell a)).length ≤ 506*u.length := by
    induction u with
    | nil => exact Nat.le_refl _
    | cons d u ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      have := (cell_size a d).2
      omega
  rw [readout,List.length_append,Nat.mul_add]
  exact Nat.add_le_add (g _ _) (g _ _)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Query.Processor
