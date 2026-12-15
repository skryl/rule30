import Rule30.WatchHeadSieveQueue

/-! The pulse pairs at ticks 16 and 18 are common to all three
ordinary installations. The generated one also rejects a second
pair before its first qualified signal at tick 3036. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve.Driven

def waits : Tape → Nat
  | .blank => 98
  | .zero => 47
  | .one => 151

def lag : Tape → Nat
  | .zero => 32
  | _ => 12

def dark : Tape → Bool
  | .one => false
  | _ => true

def input (k : Tape) := charge (tape k)
def arrival (k : Tape) := landing (input k) (waits k)
def endpoint (b : Bool) (d z : Nat) := armed (expose z) d && ((expose z).testBit 32==b)

set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 8000000

private theorem check (k : Tape) :
    inspect (endpoint (dark k) (lag k)) (waits k) (input k)=true := by
  cases k <;> decide +kernel

theorem certified (k : Tape) :
    prior (input k) (waits k) ∧ armed (arrival k) (lag k)=true ∧
      (arrival k).testBit 32=dark k := by
  obtain ⟨h,p⟩ := inspected (check k)
  rw [endpoint,Bool.and_eq_true,beq_iff_eq] at p
  exact ⟨h,p⟩

theorem completeInput (k : Tape) : complete (input k) := by
  obtain ⟨q,p,_⟩ := certified k
  apply complete.before q _ (by cases k <;> decide) p
  cases k <;> decide +kernel

theorem early (k : Tape) :
    raw.fires (run (start (tape k)) 16) ∧ raw.fires (run (start (tape k)) 18) := by
  have e := rawAt (enabled _) (certified k).1 0 (by cases k <;> decide)
  have v : gate (input k)=true := by cases k <;> decide +kernel
  exact ⟨(e 16 (by decide)).mpr ⟨v,.inl rfl⟩,(e 18 (by decide)).mpr ⟨v,.inr rfl⟩⟩

theorem later :
    raw.fires (run (start [true]) 2756) ∧ raw.fires (run (start [true]) 2758) := by
  have e := rawAt (enabled _) (certified .one).1 137 (by decide)
  have v : gate (iterateSource advance (input .one) 137)=true := by decide +kernel
  exact ⟨(e 16 (by decide)).mpr ⟨v,.inl rfl⟩,(e 18 (by decide)).mpr ⟨v,.inr rfl⟩⟩

def port (k : Tape) := run (start (tape k)) (20*waits k+4)

theorem pin (k : Tape) : port k 33=dark k := by
  rw [port,start,(exposed (enabled _) (certified k).1).1]
  exact (Watched.Control.right _ _ 32).trans (certified k).2.2

theorem changePin (k : Tape) (b : Bool) :
    guarded.eventually (trial (port k) 33 b) ↔ b=false := by
  rw [port,start,(exposed (enabled _) (certified k).1).1]
  exact selection (certified k).2.1 b

theorem outcome (k : Tape) :
    if dark k then ¬guarded.eventually (start (tape k))
    else Report (start (tape k)) (20*waits k+4+lag k) := by
  have v := pass (enabled _) (certified k).1 (certified k).2.1
  rw [show (landing (charge (tape k)) (waits k)).testBit 32=dark k from (certified k).2.2] at v
  exact v

theorem first : Report (start [true]) 3036 := outcome .one

theorem exact (w : Pulse.Word) (h : w.length≤1) :
    guarded.eventually (encode.row w) ↔ FirstMark.marked w := by
  rw [mounted]
  match w with
  | [] =>
    rw [show FirstMark.marked [] ↔ False by
      exact (FirstMark.classification .blank).trans (by decide)]
    exact iff_false_intro (outcome .blank)
  | [false] =>
    rw [show FirstMark.marked [false] ↔ False by
      exact (FirstMark.classification .z).trans (by decide)]
    exact iff_false_intro (outcome .zero)
  | [true] =>
    exact ⟨fun _ => ⟨1,FirstMark.made.2⟩,fun _ => ⟨_,first.1⟩⟩
  | _::_::_ => simp at h

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve.Driven
