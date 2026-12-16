import Rule30.DrumEastDrive

/-! One bit at physical site 209 selects the phase of an eastern
oscillator. Its effect survives an arbitrary number of waits using
a common preset west and no assumptions beyond site 215. -/
namespace Rule30.DrumEast.Connect
open DrumMirror.Rail (Held copies check Bounds code)
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

def start (b : Bool) := if b then cell 1 ^^^ (1 <<< 221) else cell 1
def stored (b : Bool) := cell (if b then 1 else 0)
def writePlan (b : Bool) : Bounds :=
  if b then [(231,"13333"),(231,"33313"),(231,"33331"),(230,"33313"),(228,"33331")]
  else [(230,"33331"),(232,"13333"),(233,"33313"),(233,"3113311"),(232,"33313")]

def holdPlan (b : Bool) : Bounds :=
  if b then [(230,"33331"),(232,"13333"),(233,"33313"),(233,"3113311"),(232,"33313")]
  else [(231,"33133"),(230,"33313"),(233,"33331"),(232,"33331"),(230,"13333")]

theorem initial : ∀ b, (start b).testBit 221=b := by decide +kernel

theorem separate (i : Nat) (h : i≠221) :
    (start false).testBit i=(start true).testBit i := by
  change (cell 1).testBit i=(cell 1 ^^^ (1 <<< 221)).testBit i
  rw [Nat.testBit_xor,Nat.one_shiftLeft,Nat.testBit_two_pow]
  simp [h,Ne.symm h]

theorem written : ∀ b, check 228 (stored b) clock (writePlan b) 228 (start b)=true := by
  decide +kernel

theorem held : ∀ b, check 228 (stored (!b)) clock (holdPlan b) 228 (stored b)=true := by
  decide +kernel

theorem blind : ∀ b, Packet.agree 221 (stored b) (start false)=true := by decide +kernel

variable {x : Row} {ys : List Nat} {b : Bool}

theorem waits (n : Nat) (h : Held x (copies clock n++ys) 228 (stored b)) :
    Held (frame x (5*n)) ys 228 (stored (xor b (decide (n%2=1)))) := by
  induction n generalizing x b with
  | zero =>
    simp only [Nat.mul_zero,frame_zero,copies,List.nil_append] at *
    simpa using h
  | succ n ih =>
    rw [copies,List.append_assoc] at h
    have e := h.pass protectedClock (held b)
    rw [show clock.length=5 by rfl] at e
    have a := ih e
    rw [Nat.mul_succ,Nat.add_comm (5*n),frame_add]
    rcases (by omega : n%2=0 ∨ n%2=1) with t|t
    · simpa [t,show (n+1)%2=1 by omega] using a
    simpa [t,show (n+1)%2=0 by omega] using a

def delay (m : Nat) := clock++copies clock (2+6*m)
def blocks (m : Nat) := 5+10*m
def entry (m : Nat) := blocks m+15

theorem ready (m : Nat) (h : Held x (delay m++ys) 228 (start b)) :
    Held (frame x (3*blocks m)) ys 228 (stored b) := by
  rw [delay,List.append_assoc] at h
  have e := h.pass protectedClock (written b)
  have a := waits (2+6*m) e
  rw [show clock.length=5 by rfl,← frame_add,
      show 5+5*(2+6*m)=3*blocks m by unfold blocks;omega] at a
  simpa [show (2+6*m)%2=0 by omega] using a

end Rule30.DrumEast.Connect
