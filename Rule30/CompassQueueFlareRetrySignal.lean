import Rule30.CompassQueueFlareRetryPulse

/-! The first and second trials drive the same stationary detector.
The lower field is the unmodified period-143 plate. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry
open Rounds (waits due testFlip)
open Prefix (alarm)

def index (a b : Bool) := if a then (if b then 16 else 15) else 402
def time (n : Nat) (a b : Bool) := 11*index a b+11+flightTime n

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4500000 in
theorem late : waits due 402 (fuel false true)=true := by decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4500000 in
theorem changed : waits (testFlip 9 2 804 337) 71 (fuel false true)=true := by
  decide +kernel

variable (n : Nat) (a b : Bool)

theorem accepted (p : a || b) : waits due (index a b) (fuel a b)=true := by
  cases a
  · cases b
    · contradiction
    exact late
  cases b <;> decide +kernel

theorem pressure (p : a || b) : firstLow (board n a b) (site n) (index a b) :=
  Rounds.releaseAt (ready n a b) (top n a b) (accepted a b p)

theorem positive (p : a || b) : first (board n a b) (time n a b) :=
  Rounds.alarm (ready n a b) (top n a b) (accepted a b p)

theorem negative : ¬rings (board n false false) :=
  Rounds.silent (ready n false false) (top n false false) (by decide +kernel)

theorem verdict : alarm.eventually (board n a b) ↔ (a || b)=true := by
  rw [Prefix.hears]
  constructor
  · intro h
    cases a <;> cases b <;> first | rfl | exact False.elim (negative n h)
  exact fun h => (positive n a b h).rings

def pin := site n+804
def edit := Copy.flip (run (board n false true) 790) (pin n)

set_option maxRecDepth 5000 in
theorem delayed : first (edit n) (3738+26*n) := by
  rw [show 3738+26*n=2+(11*337+11+flightTime n) by unfold flightTime;omega]
  have q := Rounds.afterFlip (m:=71) (i:=9) (r:=2) (e:=804) (k:=337)
    (ready n false true) (top n false true) changed (by decide) (by decide)
  rw [show 11*71+9=790 by decide] at q
  exact q

theorem earlier : first (board n true false) (194+26*n) ∧
    first (board n true true) (205+26*n) := by
  constructor
  · rw [show 194+26*n=time n true false by dsimp [time,index,flightTime];omega]
    exact positive n true false rfl
  rw [show 205+26*n=time n true true by dsimp [time,index,flightTime];omega]
  exact positive n true true rfl

theorem later : first (board n false true) (4451+26*n) := by
  rw [show 4451+26*n=time n false true by dsimp [time,index,flightTime];omega]
  exact positive n false true rfl

theorem interventions :
    let x := Copy.flip (board n true true) (site n+32)
    first x (4451+26*n) ∧
    first (run x 790) (3661+26*n) ∧
    first (Copy.flip (run x 790) (pin n)) (3738+26*n) := by
  dsimp only
  rw [retry]
  refine ⟨later n,⟨?_,?_⟩,delayed n⟩
  · rw [←run_add,show 790+(3661+26*n)=4451+26*n by omega];exact (later n).1
  intro j l
  rw [←run_add]
  exact (later n).2 _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry
