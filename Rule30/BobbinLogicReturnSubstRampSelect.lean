import Rule30.BobbinLogicReturnSubstRampClock

/-! The elapsed number of triples of phase four selects an arbitrary
output word. The same input, made entirely of residues zero and two,
works for all elapsed times congruent to zero or one modulo five.
Ten checked packets emit one letter on one branch and erase on the
other. Neither the input nor the final four phases depend on the age. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Subst.Ramp
open Drift (Sends)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

def finish : Tape := [4,1,1,0]
def history (k : Nat) := path k 0 ++ finish
def label (b : Bool) := if b then 1 else 0

def unpack (p : Digit) : Tape → Word
  | [] => List.replicate ((5-p.val)%5) true
  | d::w => List.replicate ((d.val+4-p.val)%5) true ++ false::unpack d w

def profile : Bool → Digit → Tape
  | false, ⟨0,_⟩ => [2,3,2,4,3,2,1,0,1,2,1,1,3,3,3,1,1,3,2,3,2,1,3,2,2,2,3,0,1,3]
  | false, ⟨1,_⟩ => [3,1,3,3,2,2,3,3,3,3,1,1,2,1,0,2,2,0,0,0,0,1,3,2,2,2,3,0,1,3,2,3,2,4,3,2,3,0,2,3,1,1,3,3,3,1,0,0,1,3,2,2,0,2,3,1,0,0,1,0,3,1,3,2,3,1,1,3,3,1,0,3,3,3,3,2,3,0,3,2]
  | false, ⟨2,_⟩ => [2,3,2,1,3,2,1,1,1,3,2,3,2,1,3,2,3,0,1,3,1,0,0,1,3,0,3,3,3,3,1,1,0,0,3,3,3,1,3,3,0,0,0,1,2,2,3,0,2,3,1,0,0,1,0,0,0,0,1,0,1,0,0,1,0,3,1,3,2,3,1,1,3,3,1,0,3,3,3,3,2,3,0,3,2]
  | false, ⟨3,_⟩ => [2,3,0,2,2,2,3,0,1,0,2,1,1,1,3,0,3,0,3,3,2,1,1,1,3,0,3,2,2,3,1,1,3,2,3,3,1,1,2,3,0,3,0,3,2,2,3,0,2,3,2,3,2,2,3,1,0,0,1,0,3,1,3,2,3,1,1,3,3,1,0,3,3,3,3,2,3,0,3,2]
  | false, _ => [2,3,2,4,0,1,3,2,1,1,1,4,0,3,3,4,3,3,4,3,1,1,4,1,0,0,0,0,1,2,2,3,0,2,3,1,1,3,3,3,1,1,3,4,2,2,0,3,3,3,4,3,3,3,1,0,3,3,3,3,2,3,0,3,2]
  | true, ⟨0,_⟩ => [2,3,2,1,3,2,1,3,2,3,1,0,0,3,3,0,0,3,1,0,0,0,3,3,3,2,3,0,2,3,2,3,2,2,3,1,0,0,1,0,3,1,3,2,3,1,1,3,3,1,0,3,3,3,3,2,3,0,3,2]
  | true, ⟨1,_⟩ => [2,3,0,2,3,2,3,3,0,1,0,3,2,1,3,0,0,0,3,1,0,1,2,1,0,0,0,0,1,3,0,3,0,3,2,2,1,3,2,0,0,3,3,3,1,0,3,3,3,3,2,3,0,3,2]
  | true, ⟨2,_⟩ => [1,1,3,3,3,2,3,0,1,3,2,3,0,3,1,0,0,0,1,2,2,3,0,2,3,1,0,0,1,0,0,0,0,1,0,1,0,0,1,0,3,1,3,2,3,1,1,3,3,1,0,3,3,3,3,2,3,0,3,2]
  | true, ⟨3,_⟩ => [2,3,2,3,2,2,3,3,3,3,4,0,4,3,3,2,3,0,3,2,2,3,3,1,0,0,0,0,1,2,2,3,0,2,3,1,1,3,3,3,1,1,3,4,2,2,0,3,3,3,4,3,3,3,1,0,3,3,3,3,2,3,0,3,2]
  | true, _ => [2,3,2,1,3,2,3,0,2,3,0,1,3,2,3,0,0,3,1,0,0,0,0,1,2,2,3,0,2,3,1,0,0,1,0,0,0,0,1,0,1,0,0,1,0,3,1,3,2,3,1,1,3,3,1,0,3,3,3,3,2,3,0,3,2]

def packet (b : Bool) (d : Digit) := unpack 0 (profile b d)

theorem duration_history (k : Nat) : (history k).length=3*k+9 := by
  rw [history,List.length_append,duration]
  rfl

theorem neutral (i b : Bool) (d : Digit) : accumulated (label b) 0 (packet i d)=0 := by
  cases b <;> cases i <;> decide +revert +kernel

theorem emits (i b : Bool) (d : Digit) :
    Reel.check finish (readout (label b) 0 (packet i d)) finish
      (if i=b then [d] else [])=true := by
  cases b <;> cases i <;> decide +revert +kernel

variable {k : Nat} {b : Bool}

theorem one (e : k%5=label b) (i : Bool) (d : Digit) :
    Sends (history k) (binary (packet i d)) (history k) (if i=b then [d] else []) :=
  certify (e.trans (show label b=label b%5 by cases b <;> rfl)) _ (neutral i b d) (emits i b d)

theorem sendWord (e : k%5=label b) (i : Bool) (w : Tape) :
    Sends (history k) (binary (w.flatMap (packet i))) (history k) (if i=b then w else []) := by
  induction w with
  | nil => simpa using Sends.empty (history k)
  | cons d w ih =>
    rw [List.flatMap_cons,binary,expand,List.flatMap_append]
    have y := (one e i d).join ih
    by_cases r : i=b
    · simpa [binary,expand,r] using y
    simpa [binary,expand,r] using y

def bank (f : Bool → Tape) :=
  (f false).flatMap (packet false) ++ (f true).flatMap (packet true)

/-- The output can be any two finite high words. Only the elapsed
time chooses the branch. All entering phases are preserved. -/
theorem choose (e : k%5=label b) (f : Bool → Tape) :
    Sends (history k) (binary (bank f)) (history k) (f b) := by
  rw [binary,bank,expand,List.flatMap_append]
  have y := (sendWord e false (f false)).join (sendWord e true (f true))
  cases b <;> simpa [binary,expand] using y

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Subst.Ramp
