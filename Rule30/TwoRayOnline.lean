import Rule30.TwoRayHunt

/-!
The reference and trial schedules with online address discovery.
At any moment the gap from a reference to its trial is positive.
A mismatch increments this gap by one half-period. All of the
data-dependent comparisons use the current physical row.
-/
namespace Rule30.Two.Ray.Hunt
open Arithmetic
open Transit.Post (ray)
open Stream (wire trial fromSlot)

variable {m : Nat} {p : Table m} {c : State m} {t : Nat}

def offset (t : Nat) (w : Tape) (i : Nat) :=
  candidate t w i-source t i

theorem offset_eq (t : Nat) (w : Tape) (i : Nat) : offset t w i=1+sync (t+1) w i := by
  unfold offset candidate
  omega

theorem offset_start (t : Nat) (w : Tape) : offset t w 0=1 := by
  rw [offset_eq];rfl

theorem offset_step (t : Nat) (w : Tape) (i : Nat) :
    offset t w (i+1)=offset t w i+
      (if raw (bank (candidate t w i)) i=w i then 0 else 2^i) := by
  have e := Stream.trial_succ t w i
  rw [same_trial _ _ _ _ (Nat.le_refl _),offset_eq,offset_eq]
  simp only [Stream.matchBit,beq_iff_eq] at e
  unfold trial at *
  rw [Stream.ref_succ] at e
  split <;> rename_i a <;> simp only [a,if_true,if_false] at e <;> omega

theorem input (u : Stream.Control m) (t : Nat) (x : Bool) (i : Nat) :
    let j := index m x (i+1)
    Stream.emit u t x (i+1)=(Stream.emit u t x i &&
      raw (bank (source t j)) (index m x (fromSlot u.op x i))) := by
  dsimp only
  rw [Stream.emit,same _ _ _ (Stream.nearby _ _ _)]

theorem match_prefix (t : Nat) (w : Tape) (i : Nat) :
    Agree i (raw (bank (candidate t w i))) w := by
  intro j l
  rw [same_trial t w i j (by omega)]
  exact Stream.locked t w i j l

/-- The new instruction starts at a trial after the last bit has
been matched. Search and refresh delays are included. -/
def advance (p : Table m) (t : Nat) :=
  candidate t (wire p t) (Stream.length p t)

theorem progress (p : Table m) (t : Nat) : t+14<advance p t := by
  obtain ⟨a,b,c,_⟩ := times t (wire p t) (Stream.length p t)
  exact Nat.lt_trans a (Nat.lt_trans b c)

theorem step_at (h : Holds p c t) : Holds p (step p c) (advance p t) := by
  rw [advance,Stream.wired h,Stream.length_eq h]
  exact match_prefix _ _ _

theorem follows (h : Holds p c t) (n : Nat) :
    Holds p (iterateSource (step p) c n) (iterateSource (advance p) t n) := by
  induction n generalizing c t with
  | zero => exact h
  | succ n ih => exact ih (step_at h)

def time (p : Table m) (c : State m) := iterateSource (advance p) (boot p c)

theorem trajectory (p : Table m) (c : State m) (n : Nat) :
    Holds p (iterateSource (step p) c n) (time p c n) := follows (init p c) n

theorem correct (p : Table m) (c : State m) :
    Halts (step p) (stopped p) c ↔ ∃ n, bank (time p c n) (ray 6)=true :=
  exists_congr fun n => (trajectory p c n).halt.symm

end Rule30.Two.Ray.Hunt
