import Rule30.TrackBrakePreload

/-! Checked 84-tick transitions in the travelling frame. The stored bit
at offset 3 feeds the alternating output positions 31 and 39. -/
namespace Rule30.TrackBrake

set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

def clock (k : Nat) := 51+84*k
def phase (k : Nat) := decide (k%2=1)
def release (h : Nat) := clock (2*h+1)

def state (b p : Bool) : Nat :=
  if b then if p then 0xfa4f4b967b else 0x66ef4b967b else 0

def off (p : Bool) : Nat := if p then 0x2e7e17e2f1e713 else 0x126f7442f1e713

def hit (b : Bool) := (state b true <<< 16) ||| 1

def read (x : Row) := (x 3,x 31,x 39)

def record (b p : Bool) := (b,b && !p,b && p)

theorem launch (b : Bool) : iterate b.toNat 51 % 2^40=state b false := by
  decide +revert +kernel

theorem live (b p : Bool) : iterate (state b p) 84 % 2^40=state b (!p) := by
  decide +revert +kernel

theorem kill (b : Bool) : iterate (hit b) 84 % 2^56=off false := by
  decide +revert +kernel

theorem silent (p : Bool) : iterate (off p) 84 % 2^56=off (!p) := by
  decide +revert +kernel

theorem parity (k : Nat) : phase (k+1)= !phase k := by
  rw [phase,phase]
  by_cases h : k%2=0
  · rw [h,show (k+1)%2=1 by omega];rfl
  rw [show k%2=1 by omega,show (k+1)%2=0 by omega];rfl

theorem running (b : Bool) (k : Nat) :
    Holds (view (digit b.toNat) (clock k)) 40 (state b (phase k)) := by
  induction k with
  | zero =>
    have h : Holds (digit b.toNat) 40 b.toNat := fun _ _ => rfl
    rw [show phase 0=false by rfl,← launch b]
    exact h.after 51
  | succ k ih =>
    rw [show clock (k+1)=clock k+84 by unfold clock;omega,again,parity,←live]
    exact ih.after 84

variable {x : Row} {b p : Bool}

theorem lit (e : Holds x 40 (state b p)) : read x=record b p := by
  have a := e 3 (by decide)
  have c := e 31 (by decide)
  have d := e 39 (by decide)
  rw [read,a,c,d]
  cases b <;> cases p <;> rfl

theorem dark (e : Holds x 56 (off p)) :
    (x 19,x 47,x 55)=record false p := by
  rw [e 19 (by decide),e 47 (by decide),e 55 (by decide)]
  cases p <;> rfl

theorem running_read (b : Bool) (T k : Nat) (l : clock k≤T) :
    read (view (lane b T) (clock k))=record b (phase k) := by
  have z := lit (running b k)
  unfold read at z ⊢
  rw [untouched b T _ _ l (by decide),untouched b T _ 31 l (by decide),
    untouched b T _ 39 l (by decide),z]

end Rule30.TrackBrake
