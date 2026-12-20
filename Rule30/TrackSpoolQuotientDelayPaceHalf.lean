import Rule30.TrackSpoolQuotientDelayPaceSignal
import Rule30.LampStopOctaveHalf

/-!
An ordinary Rule 30 orbit computes a weighted number, extracts its
low bit into one raw site and carries the quotient as a new pulse.
Both the bank and the 164 receiver cells are fixed before the run.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Pace.Halve
open LampStop.Octave.Half
open Ruler (frame)

def value (v : Code) := bound v-sum v
def time (v : Code) := 146+68*(age v+value v/2)
def site (j : Int) (v : Code) := j-156+↑(time v)
def board (x : Row) (j : Int) (v : Code) := signal (place j x) j v

theorem date (v : Code) : LampStop.Octave.Half.time (2*age v+value v)=time v := by
  unfold LampStop.Octave.Half.time time
  omega

theorem quotient (x : Row) (j : Int) (v : Code) :
    Front (board x j v) (j-164) (time v) (parity (value v)) := by
  have h := issue (y:=x) (left _ _ _) (arrives (place j x) j v)
  change Front _ _ (LampStop.Octave.Half.time (2*age v+value v)) (parity (2*age v+value v)) at h
  rw [date,parity,show (2*age v+value v)%2=value v%2 by omega] at h
  exact h

theorem read (x : Row) (j : Int) (v : Code) :
    run (board x j v) (time v) (site j v)=parity (value v) := by
  rw [site,show j-156=j-164+8 by omega]
  exact LampStop.Octave.Half.raw (quotient x j v)

theorem first (x : Row) (j : Int) (v : Code) :
    let y := board x j v
    (∀t,t<time v → Border68 (frame y t) (j-164) t) ∧
      ¬Border68 (frame y (time v)) (j-164) (time v) := by
  have h := quotient x j v
  refine ⟨h.1,?_⟩
  rw [←date] at h ⊢
  exact departed h

theorem exterior (x : Row) (j : Int) (v : Code) :
    (∀i,i<j-164 → board x j v i=x i) ∧
    ∀i,top j v+2521≤i → board x j v i=false := by
  refine ⟨?_,right _ _ _⟩
  intro i l
  rw [board,left _ _ _ _ (by omega),LampStop.Octave.Half.west _ _ _ l]

theorem data (x : Row) (j : Int) (u v : Code) (k : Nat) (b : Bool) :
    let z := board x j (u++(k,b)::v)
    let i := top j (u++(k,b)::v)-↑(width u)
    let t := 1854+cost u
    frame z (t+905) (i-1210)=b ∧ frame z (t+1854) (i-2472)=(!b) ∧
    frame z (t+3247) (i-4341)=b := by
  obtain ⟨e,f⟩ := mounted (place j x) j (u++(k,b)::v)
  rw [pack,List.append_assoc,List.cons_append] at f
  exact display e f

end Rule30.TrackSpool.Quotient.Delay.Pace.Halve
