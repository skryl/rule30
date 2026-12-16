import Rule30.DoubleRelayBobbinTrackLatchEmitter
import Rule30.TrackClockWindow

/-! Use only successive intervals from the moving Queue command clock.
The accepted residues recover every pulse of the terminal three-high
signature. A nonhalting execution never supplies a qualifying triple. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Clock
open HiddenTile.Ivy.Fifo (Word line config)
open Rotor.Front.Pair.Compass
open TrackClock (accepts hit gap strobes starts marked)
set_option Elab.async false

def trace (P v : Word) (launch : Bool) :=
  if launch then starts (table P) (Weave.input v) else strobes (table P) (Weave.input v)

theorem rising (P v : Word) (launch : Bool) (j : Nat) :
    trace P v launch j<trace P v launch (j+1) := by
  cases launch
  · exact TrackClock.increases _ _ _
  exact TrackClock.startsLater _ _ _

theorem equivalent (P v : Word) (launch : Bool) (j : Nat) :
    hit (trace P v launch) j ↔ hit (strobes (table P) (Weave.input v)) j := by
  cases launch
  · rfl
  exact TrackClock.sameHit _ _ _

variable {P v : Word} {H : Prop} {j : Nat}

theorem terminal (launch : Bool) (h : iterateSource CTS.next (initial P v) j=seed P) :
    hit (trace P v launch) j := by
  rw [equivalent,hit]
  obtain ⟨a,b,d⟩ := sample P h
  refine ⟨TrackClock.qualifies ⟨a,?_⟩,TrackClock.qualifies ⟨b,?_⟩,TrackClock.qualifies ⟨d,?_⟩⟩
  · change accepts (1+Queue.body ((table P).rules (iterateSource CTS.next (initial P v) j).phase))
    rw [h]
    change accepts (1+Queue.body [false,false,true,false,false,false,false,false,false,false,false,false])
    unfold accepts
    decide
  · change accepts (1+Queue.body ((table P).rules (iterateSource CTS.next (initial P v) (j+10)).phase))
    have d := Weave.middleAt (machine P).compile (false,[false])
    rw [show 8*(false,[false]).2.length=8 from rfl] at d
    rw [Code.plus,h,seed,show (10:Nat)=8+2 by decide,Code.plus,d,
      (Timing.cut _ _ (by exact (by decide : 2<12))).1]
    change accepts (1+Queue.body [true,false,false,false,false,false,false,false])
    unfold accepts
    decide
  change accepts (1+Queue.body ((table P).rules (iterateSource CTS.next (initial P v) (j+20)).phase))
  rw [Code.plus,h,seed,half]
  change accepts (1+Queue.body [false,false,false,false,false,false,true,false,false,false,false,false])
  unfold accepts
  decide

theorem genuine (h : Emitter P v H) {launch : Bool} (e : hit (trace P v launch) j) :
    Triple (initial P v) j := by
  rw [equivalent] at e
  have a (i : Nat) : line (table P) (Weave.input v) i≠[] := h.ongoing _
  exact ⟨TrackClock.realHigh (a j) e.1,TrackClock.realHigh (a _) e.2.1,TrackClock.realHigh (a _) e.2.2⟩

theorem sound (h : Emitter P v H) {launch : Bool} (e : hit (trace P v launch) j) : H :=
  h.explicit.mp ⟨_,genuine h e⟩

theorem cadence (h : Emitter P v H) (launch : Bool)
    (s : iterateSource CTS.next (initial P v) j=seed P) (k : Nat) :
    hit (trace P v launch) (j+k) ↔ k%40=0 := by
  constructor
  · intro e
    have u := Triple.later s (Nat.le_add_right j k) (genuine h e)
    rw [Nat.add_sub_cancel_left,triple_iff] at u
    exact u
  intro z
  obtain ⟨n,rfl⟩ := Nat.dvd_of_mod_eq_zero z
  exact terminal launch (by rw [Code.plus,s,cycle])

theorem permanent (h : Emitter P v H) :
    (∃j,∀launch k,hit (trace P v launch) (j+k) ↔ k%40=0) ↔ H := by
  constructor
  · rintro ⟨j,u⟩
    exact sound h ((u false 0).mpr rfl)
  intro e
  obtain ⟨j,q⟩ := h.stable e
  exact ⟨j,fun launch => cadence h launch (q 0).1⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch.Clock
