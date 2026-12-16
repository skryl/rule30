import Rule30.DoubleRelayBobbinTrackPostReaderReceipt

/-! The public Dovetail timetable can play the role of the orbit. Two adjacent receipt dates, the stage number and the current input length recover the whole queue. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Reader
open Rotor.Front.Pair.Compass.Queue hiding pause
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Ivy hiding gap
open ForwardLoom.Spur
open Walker (Hands)
set_option Elab.async false
set_option maxHeartbeats 1600000

namespace Jobs

def arrival (n : Nat) := (service.stamp n).receipt
def prior (n : Nat) := arrival (n-1)
def horizon (n earlier : Nat) := if n=0 then 0 else earlier+39949+68144*(n-1)
def slot (n earlier m : Nat) := horizon n earlier+1000+m+n
def quantum (n earlier m : Nat) :=
  m+(data Penta.Pulse.source).length+29+(3*Penta.Pulse.tick (slot n earlier m)+1)
def inspect (n earlier R m : Nat) := Leak.decode (quantum n earlier m) R
def log (n : Nat) := inspect n (prior n) (arrival n) (payload (visit n)).length

theorem limit (n : Nat) : horizon n (prior n)=(service.tile n).stop := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [horizon,if_neg (by omega),prior,Nat.add_sub_cancel,service.stop]
    have e : (service.stamp n).copies=n := rfl
    unfold arrival Resume.Record.stop Resume.Record.landing Resume.Record.range
    rw [e];omega

theorem shape (n : Nat) :
    quantum n (prior n) (payload (visit n)).length =
    exponent Penta.Pulse.source (payload (visit n))+(3*(service.stamp n).rank+1) := by
  have q : slot n (prior n) (payload (visit n)).length=service.index n := by
    rw [slot,limit];rfl
  have e : Penta.Pulse.tick (service.index n)=(service.stamp n).rank := rfl
  rw [quantum,q,e,exponent,power,TrackOrigin.tag,List.length_cons,List.length_append]
  omega

theorem fromTimes (n : Nat) :
    log n=Fifo.line Penta.Pulse.source (payload (visit n)) (service.stamp n).rank := by
  rw [log,inspect,shape]
  exact Leak.restore service (visit n) (service.tile n) n _ rfl

theorem bitFromTimes (a : Job) (k : Nat) :
    (log (trial a k)).headD false=observed a k := by
  rw [fromTimes,occursTrial,raw];rfl
where
  occursTrial : visit (trial a k)=a := occurs a k

theorem calendar (a : Job) (cut : Nat) :
    (∃k,cut≤k ∧ (log (trial a k)).headD false=true) ↔ accepts a := by
  constructor
  · rintro ⟨k,_,v⟩
    exact sound a k ((bitFromTimes a k).symm.trans v)
  intro h
  obtain ⟨k,g⟩ := eventual a h
  exact ⟨k+cut,by omega,(bitFromTimes a _).trans (g _ (by omega))⟩

end Jobs

end Rule30.DoubleRelay.Bobbin.Track.Post.Reader
