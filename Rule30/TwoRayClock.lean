import Rule30.TwoRayStream

/-!
Two clocks per instruction, starting one tick apart. For bit i
advance the first by 16·2^i ticks. Advance the other by 16·2^i
on agreement and 17·2^i on disagreement. Each trial reads only
the present candidate cell. Every stage ends with the advertised
prefix, and each read is strictly later than the previous one.
-/
namespace Rule30.Two.Ray.Stream
open Arithmetic
open Transit.Post (ray)
variable {m : Nat}

def trial (t : Nat) (w : Tape) (i : Nat) :=
  ref t i+1+sync (t+1) w i

def matchBit (t : Nat) (w : Tape) (i : Nat) :=
  raw (bank (trial t w i)) i == w i

theorem start_clocks (t : Nat) (w : Tape) :
    ref t 0=t+16 ∧ trial t w 0=t+17 := ⟨rfl,rfl⟩

theorem ref_succ (t i : Nat) : ref t (i+1)=ref t i+16*2^i := by
  rw [ref,ref,Nat.pow_succ];omega

theorem chronology (t : Nat) (w : Tape) (i : Nat) :
    t+14<ref t i ∧ ref t i<trial t w i ∧ trial t w i+2^i<ref t (i+1) := by
  have := (lock (t+1) w i).1
  unfold trial ref
  rw [Nat.pow_succ];omega

theorem at_trial (t : Nat) (w : Tape) (i j : Nat) (l : j≤i) :
    raw (bank (trial t w i)) j=raw (bank (t+1+sync (t+1) w i)) j := by
  rw [show trial t w i=ref (t+1+sync (t+1) w i) i by unfold trial ref;omega]
  exact echo _ _ _ (by omega)

theorem locked (t : Nat) (w : Tape) (i : Nat) :
    Agree i (raw (bank (trial t w i))) w := by
  intro j l
  rw [at_trial t w i j (by omega)]
  exact (lock (t+1) w i).2 j l

/-- No future search or stored delay is needed for the next trial.
The two possible gaps depend only on the level and one match bit. -/
theorem trial_succ (t : Nat) (w : Tape) (i : Nat) :
    trial t w (i+1)=trial t w i+(if matchBit t w i then 16 else 17)*2^i := by
  rw [matchBit,at_trial _ _ _ _ (Nat.le_refl _)]
  simp only [beq_iff_eq]
  have step : sync (t+1) w (i+1)=if raw (bank (t+1+sync (t+1) w i)) i = w i
      then sync (t+1) w i else sync (t+1) w i+2^i := by
    simp only [sync,Transit.Front.find,Transit.Front.sample,Nat.pow_zero,Nat.one_mul,
      Nat.zero_add,raw,bank]
  rw [trial,trial,step,ref_succ]
  split <;> omega

theorem correction (t : Nat) (w : Tape) (i : Nat) :
    let a := trial t w i
    let d := if matchBit t w i then 0 else 2^i
    Agree (i+1) (raw (bank (a+d))) w := by
  have e : trial t w (i+1)=
      ref (trial t w i+(if matchBit t w i then 0 else 2^i)) i := by
    rw [trial_succ,ref]
    split <;> omega
  dsimp only
  intro j l
  have g := locked t w (i+1) j l
  rw [e,echo _ _ _ (by omega)] at g
  exact g

def advance (p : Table m) (t : Nat) :=
  trial t (wire p t) (length p t)

theorem positive (p : Table m) (t : Nat) : t+14<advance p t := by
  have h := chronology t (wire p t) (length p t)
  exact Nat.lt_trans h.1 h.2.1

variable {p : Table m} {t : Nat} {c : State m}

theorem step_at (h : Holds p c t) : Holds p (step p c) (advance p t) := by
  rw [advance,wired h,length_eq h]
  exact locked _ _ _

theorem budget (h : Holds p c t) : advance p t≤t+17*2^size (step p c) := by
  rw [advance,length_eq h,trial,ref]
  have := (lock (t+1) (wire p t) (size (step p c))).1
  omega

theorem trace (h : Holds p c t) (n : Nat) :
    Holds p (iterateSource (step p) c n) (iterateSource (advance p) t n) := by
  induction n generalizing c t with
  | zero => exact h
  | succ n ih => exact ih (step_at h)

def time (p : Table m) (c : State m) := iterateSource (advance p) (boot p c)

theorem trajectory (p : Table m) (c : State m) (n : Nat) :
    Holds p (iterateSource (step p) c n) (time p c n) := trace (init p c) n

theorem correct (p : Table m) (c : State m) :
    Halts (step p) (stopped p) c ↔ ∃ n, bank (time p c n) (ray 6)=true :=
  exists_congr fun n => (trajectory p c n).halt.symm

end Rule30.Two.Ray.Stream
