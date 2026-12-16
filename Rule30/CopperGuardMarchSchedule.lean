import Rule30.CopperGuardMarchContact

/-!
Every station must be quiet before contact. Pick the nearest
guaranteed-clean station whose first alarm would be no earlier
than the empty command of the short input. All coordinates and
dates here depend on n alone, including for the infinite branch.
-/
namespace Rule30.Copper.GuardMarch
open Rotor.Front.Pair.Compass
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal (Lower)
open Pulse (Word)

def remaining (n : Nat) := 384*age (finish n) []-384*age (count n) (produced n false)
def links (n : Nat) := max (tick n+1) ((remaining n+56)/129)
def station (n : Nat) := port n-41*↑(links n)
def due (n : Nat) := tick n+(72+129*links n)
def origin (n : Nat) := pin n-station n
def start (n : Nat) (b : Bool) := Copper.place (seed n b) (station n)

variable (n : Nat)

theorem drainedAge : age 0 (input n false)+stamp n false (finish n)=age (finish n) [] := by
  have h := (Queue.Binary.reaches (c:=sender n false) rfl (active n)).2.1
  change age 0 (input n false)+stamp n false (finish n)=
    age (finish n) (current n false (finish n)).tape at h
  rw [show (current n false (finish n)).tape=[] from empty n] at h
  exact h

theorem positive : delay n<stamp n false (finish n) := by
  rw [←sync n false]
  exact Queue.Binary.earlier (loaded n false) rfl (active n) (by unfold finish;omega)

theorem total : tick n+remaining n=time n false (finish n) := by
  rw [remaining,←drainedAge,←launch n false,tick,time]
  have := positive n
  omega

theorem reserved : tick n<links n := by unfold links;omega

theorem timely : time n false (finish n)≤due n := by
  rw [←total,due,links]
  omega

theorem short {i : Nat} (a : i≤finish n) : time n false i≤due n := by
  refine Nat.le_trans ?_ (timely n)
  apply Nat.mul_le_mul_left
  rcases Nat.eq_or_lt_of_le a with rfl|e
  · exact Nat.le_refl _
  exact Nat.le_of_lt (Queue.Binary.earlier (loaded n false) rfl (active n) e)

theorem source : origin n=31+41*↑(links n) := by unfold origin pin station;omega

theorem capture (b : Bool) : run (start n b) (tick n) (origin n)=b := by
  rw [start,Copper.translate,origin,show station n+(pin n-station n)=pin n by omega,
    (mounted ..).2]

theorem translated (b : Bool) (t : Nat) (i : Int) :
    run (start n b) t (i-station n)=run (seed n b) t i := by
  rw [start,Copper.translate,show station n+(i-station n)=i by omega]

end Rule30.Copper.GuardMarch
