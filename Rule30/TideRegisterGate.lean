import Rule30.TideRegisterAlarm

/-! Four identical pulses at one fixed site. Any combination
of the three early pulses stores a bit. The final, unconditional
probe gives a mark exactly if a pulse was previously supplied. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Watch.Register
open Fast (Top Clock)
open Binary (age parse Move State)
open Focus.Path (live state)
open Ruler (frame)
open Pulse (Word)

open Rule30.Penta.Match.Tide renaming Lane → TapeLane, Drives → Driven
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable {x y : Row} {n t u k d : Nat} {b : Bool}
open Rule30.TideKernel.Watch (tone mode tick wide decode lowWide admitWide nextWide sameWide
  readWide writeWide quietHigh retrieve erase readback)
open Center.Reverse renaming word → wrd
variable {p : Plan}

def query (a b c probe : Bool) : Plan := fun n =>
  if (n=392 ∧ a) ∨ (n=414 ∧ b) ∨ (n=436 ∧ c) ∨ (n=451 ∧ probe)
  then some 27 else none

def trace (a b c probe : Bool) := sensor (row true) (query a b c probe)

def whenRead (a b c : Bool) :=
  if a then (if b then 552 else if c then 640 else 596)
  else if c then 552 else if b then 618 else 0

theorem remoteQuery (a b c probe : Bool) : outside (query a b c probe) := by
  intro n i e
  unfold query at e
  split at e
  · cases e;decide
  contradiction

theorem stored (a b c : Bool) : Safe (query a b c false) := by
  intro n i e
  unfold query at e
  split at e
  · rename_i q
    cases e
    rcases q with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨_,v⟩ <;> first | contradiction | decide
  contradiction

theorem silent (a b c : Bool) : ∀t,trace a b c false t=tone t :=
  still (stored a b c)

/-- With no stored pulse the probe is invisible forever. -/
theorem empty : ∀t,trace false false false true t=tone t := by
  apply locked (d:=467) (remoteQuery _ _ _ _)
  · unfold good;decide +kernel
  · decide +kernel
  intro n i l e
  unfold query at e
  split at e
  · omega
  contradiction

set_option maxHeartbeats 25000000 in
theorem positive (a b c : Bool) (g : (a || b || c)=true) :
    First (trace a b c true) (whenRead a b c) := by
  apply detected (remoteQuery _ _ _ _)
  unfold result good
  cases a <;> cases b <;> cases c <;> first | contradiction | decide +kernel

theorem gate (a b c probe : Bool) :
    heard (trace a b c probe) ↔ (probe && (a || b || c))=true := by
  cases probe
  · exact iff_of_false (silence (silent a b c)) (by simp)
  by_cases g : (a || b || c)=true
  · exact iff_of_true ⟨_,(positive _ _ _ g).1⟩ g
  have q : a=false ∧ b=false ∧ c=false := by
    cases a <;> cases b <;> cases c <;> first | decide | contradiction
  rcases q with ⟨rfl,rfl,rfl⟩
  exact iff_of_false (silence empty) (by decide)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Watch.Register
