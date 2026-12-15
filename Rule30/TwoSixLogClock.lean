import Rule30.TwoSixLogProgram

/-!
The instruction trace is a subsequence of the ordinary orbit.
No record is replaced. At each checkpoint the finite log contains
the original record followed by every result through this step.
-/
namespace Rule30.Two.Six.Log
open Ray (Table)
open Ray.Field (Board)
open Ruler (frame)

def elapsed (s : Board) := ((dispatch s).width-s.width)/2

def time (s : Board) : Nat → Nat
  | 0 => 0
  | n+1 => time s n+elapsed (iterateSource dispatch s n)

def history {m : Nat} (p : Table m) (z : Entry m) : Nat → List Nat
  | 0 => raw z
  | n+1 => history p z n ++ raw (iterateSource (Finite.step p) z (n+1))

variable {m : Nat} {p : Table m} {s : Board} {z : Entry m}

theorem next_step {α : Type} (f : α → α) (a : α) (n : Nat) :
    iterateSource f a (n+1)=f (iterateSource f a n) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => exact ih _

theorem Loaded.elapsed (h : Loaded s p z) :
    0<Log.elapsed s ∧ Log.dispatch s=s.after (Log.elapsed s) := by
  obtain ⟨t,l,g⟩ := h.positive
  rw [Log.elapsed,g]
  simp only [Board.after,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by decide : 0<2)]
  exact ⟨l,trivial⟩

theorem Loaded.later (h : Loaded s p z) (n : Nat) : time s n<time s (n+1) := by
  rw [time]
  exact Nat.lt_add_of_pos_right (h.trajectory n).elapsed.1

theorem Loaded.physical (h : Loaded s p z) (n : Nat) :
    iterateSource Log.dispatch s n=s.after (time s n) := by
  induction n with
  | zero => exact (after_zero s).symm
  | succ n ih =>
    rw [next_step,(h.trajectory n).elapsed.2,time,←after_add,ih]

theorem initial_payload (p : Table m) (z : Entry m) (a : valid z) :
    payload (setup (table p) (raw z)) (Ray.ROM.length m)=raw z := by
  rw [←header_length p]
  exact (written (table p) (nonempty z) a.raw).read

theorem trace (p : Table m) (z : Entry m) (a : valid z) (n : Nat) :
    let s := setup (table p) (raw z)
    payload (iterateSource dispatch s n) (Ray.ROM.length m)=history p z n := by
  dsimp only
  induction n with
  | zero => exact initial_payload p z a
  | succ n ih =>
    have f := ((origin p z a).trajectory n).sent.result.read
    rw [next_step,f,ih,history,next_step]

theorem orbit (p : Table m) (c : Ray.State m) (n : Nat) :
    let s := install p c
    time s n<time s (n+1) ∧
      (iterateSource dispatch s n).row=frame s.row (time s n) ∧
      payload (s.after (time s n)) (Ray.ROM.length m)=history p (Finite.initial c) n := by
  have h := initial p c
  exact ⟨h.later _,by rw [h.physical];rfl,
    by rw [←h.physical];exact trace p _ (valid.initial c) _⟩

end Rule30.Two.Six.Log
