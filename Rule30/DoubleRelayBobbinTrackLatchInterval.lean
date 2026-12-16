import Rule30.DoubleRelayBobbinTrackLatchMissing
import Rule30.CompassQueueFastTape

/-! From unlabelled Queue.launch times recover a Queue.bounded prefix of the
queue at the earlier Queue.launch. Neither command indices nor the number
of missed timestamps are inputs to the comparison. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Interval
open HiddenTile.Ivy.Fifo (Word line)
open ForwardLoom.Spur.Walker (follows)
open Rotor.Front.Pair.Compass
open TrackClock (starts)
set_option Elab.async false

def oddPart (t : Nat) := t/2^(Missing.valuation t)
def Match (t : Nat) (u : Word) := (oddPart t+Queue.body u+1)%2^60=0

variable {p : CTS.Program} {w : Word} {k t : Nat}

theorem normalized (a n : Nat) (o : n%2=1) : oddPart (2^a*n)=n := by
  rw [oddPart,Missing.odd a n o,Nat.mul_div_cancel_left _ (Nat.two_pow_pos a)]

theorem difference (live : ∀i,line p w i≠[]) (k t : Nat) :
    starts p w t-starts p w k =
      (Queue.panel p).P*(Queue.launch (3*t) (line p w t)-Queue.launch (3*k) (line p w k)) := by
  rw [starts,starts,←Nat.mul_sub,←(follows p w t (live t)).1,
    ←(follows p w k (live k)).1,Nat.add_sub_add_left]

theorem gap (live : ∀i,line p w i≠[]) (l : k<t) (e : Nat) :
    oddPart (2^e*(starts p w t-starts p w k))+Queue.body (line p w k)+1=
      2^(3*(t-k))*(Queue.body (line p w t)+1) := by
  obtain ⟨m,h⟩ := Missing.launch p w k t l live
  have a := difference live k t
  rw [Queue.formula,Queue.formula,Missing.power,
    show 3*t=3*k+3*(t-k) by omega,Nat.pow_add,Nat.mul_assoc,←Nat.mul_sub,←Nat.mul_assoc,
    ←Nat.pow_add] at a
  have b := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (h.symm.trans a)
  rw [h,←Nat.mul_assoc,←Nat.pow_add,normalized _ _ (by split <;> omega)]
  rw [b,Nat.add_assoc]
  apply Nat.sub_add_cancel
  apply Nat.le_of_lt
  apply Nat.lt_of_sub_pos
  rw [←b]
  split <;> omega

theorem decoded (live : ∀i,line p w i≠[]) (l : k+20≤t) (e : Nat) {v : Word}
    (s : v.length<20) :
    Match (2^e*(starts p w t-starts p w k)) v ↔ line p w k=v := by
  have g := gap live (show k<t by omega) e
  have d : (oddPart (2^e*(starts p w t-starts p w k))+Queue.body (line p w k)+1)%2^60=0 := by
    rw [g]
    exact Nat.mod_eq_zero_of_dvd
      (Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (by omega)) _)
  constructor
  · intro h
    unfold Match at h
    have f : Queue.body (line p w k)%2^60=Queue.body v%2^60 := by omega
    have a : 2^(3*v.length+3) ∣ 2^60 := Nat.pow_dvd_pow _ (by omega)
    apply Queue.Fast.tape
    rw [←Nat.mod_mod_of_dvd _ a,f,Nat.mod_mod_of_dvd _ a,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Queue.bounded v)
        (Nat.pow_le_pow_right (by decide) (by omega)))]
  intro h
  rw [Match,←h]
  exact d

end Rule30.DoubleRelay.Bobbin.Track.Latch.Interval
