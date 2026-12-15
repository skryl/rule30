import Rule30.CompassBellCrestRibbon
import Rule30.CompassBellCrestEarlyRun
import Rule30.CompassQueueFlarePortTrace

/-!
An adjacent five-cell trigger occurs on the very row compared with
the marked source. This uses a second comparison cadence. The first
trigger precedes the four-cell alarm by exactly 29 ticks.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Ribbon
open Pulse (Word)
open Queue.Flare
open Queue.Flare.Relay (target program atStep oneMore)
open Relay (Before FirstMark earlier alarmTime)

def trigger := Early.sign 9
def clock (j : Nat) := 286*(j/3)+11*(j%3)
def snapshot (w : Word) (j : Nat) := run (code.row w) (clock j)

theorem port (w : Word) : Queue.Flare.Port.Rest (code.row w) (site 0) := by
  rw [encoded]
  apply Queue.Flare.Port.restOfBase
  intro j l
  have h := selected w 0 (Nat.zero_le _) (fun _ l => by omega)
  change j<(9:Int)+9 at l
  change board w j=bit (56+(j-(9+9)))
  have a : Relay.anchor 0=9 := by decide
  rw [h _ (by omega),Relay.field,a,if_neg (by omega),if_neg (by omega)]
  exact same (by omega)

theorem launch (w : Word) (t : Nat) :
    Early.First (code.row w) 9 t ↔
      ∃ j, FirstMark w j ∧ t=clock j := by
  rw [show (9:Int)=site 0 by decide,Early.timing (port w).ready,exact]
  constructor
  · rintro ⟨j,m,g⟩
    have q := markAt m.2
    exact ⟨j,m,by unfold alarmTime flightTime at g;unfold clock;omega⟩
  rintro ⟨j,m,rfl⟩
  have q := markAt m.2
  exact ⟨j,m,by unfold alarmTime flightTime clock;omega⟩

theorem advance (j : Nat) :
    clock j+11≤clock (j+1) ∧ clock (j+1)≤clock j+264 := by
  unfold clock;omega

theorem strict {j k : Nat} (l : j<k) : clock j<clock k := by
  unfold clock;omega

variable {w : Word} {j : Nat}

theorem uninterrupted (e : Safe w) : ¬trigger.eventually (code.row w) := by
  rw [trigger,show (9:Int)=site 0 by decide,Early.gate (port w).ready]
  rintro ⟨t,g⟩
  exact dark e ⟨t,(Relay.literal _).mpr g⟩

theorem premature (e : Before w j) (t : Nat) (l : t<clock j) :
    ¬trigger.fires (run (code.row w) t) := by
  rcases all w with ⟨h,_⟩|⟨i,m,_⟩
  · exact fun g => uninterrupted h ⟨_,g⟩
  have q := earlier e m
  have a := (launch w _).mpr ⟨_,m,rfl⟩
  rcases Nat.lt_or_eq_of_le q with d|d
  · exact a.2 _ (Nat.lt_trans l (strict d))
  rw [d] at l
  exact a.2 _ l

theorem marked (e : Before w j) :
    trigger.fires (snapshot w j) ↔ target.marked (atStep w j) := by
  rcases all w with ⟨h,_⟩|⟨i,m,_⟩
  · exact iff_of_false (fun g => uninterrupted h ⟨_,g⟩) (h _)
  have q := earlier e m
  rcases Nat.lt_or_eq_of_le q with d|d
  · exact iff_of_false (premature (fun k u => (m.1 k u).2) _ (strict d)) (m.1 _ d).2
  rw [d]
  exact iff_of_true ((launch w _).mpr ⟨_,m,rfl⟩).1 m.2

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Ribbon
