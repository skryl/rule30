import Rule30.TrackChimeVaneSpins

namespace Rule30.TrackChime.Vane
open Rule30.TagRelay Rule30.TagRelay.Apex
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home.Sixteen (Nibble Ready code span)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
open Rule30.Packet (Has evolve)
set_option Elab.async false
set_option maxHeartbeats 2500000
open Rule30.Plan.Packed (join)

/-! On this input family command 16 already determines the terminal
behavior. The physical latch reads the corresponding literal digit. It
does not transport a command from the later external observer. -/
open Rule30.DoubleRelay.Bobbin.Track
open Rule30.DoubleRelay.Bobbin.Track.Latch (Emitter)
open Rule30.DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
open Beacon.Long (test count)

theorem source (m : Nat) (b : Bool) : Emitter P (w m b) (b=false) :=
  emitted _ _

theorem extent (m : Nat) (b : Bool) :
    (Latch.initial P (w m b)).tape.length=8*length (m*3+7) := by
  change (Weave.input (w m b)).length=_
  rw [Weave.length,w,input,show m*3+6+1=m*3+7 by omega,size (by have := long m;omega)]

theorem late {m j : Nat} {b : Bool} (z : Triple (Latch.initial P (w m b)) j) :
    8*length (m*3+7)≤j+10 := by
  by_cases l : j<(Latch.initial P (w m b)).tape.length
  · rw [←extent m b]
    exact (Triple.cross (Triple.first _) z.1 z.2.1 l).2
  rw [extent m b] at l
  omega

theorem early (m : Nat) (b : Bool) :
    High (Latch.initial P (w m b)) 16 ↔ b=false := by
  have l : 16<(Latch.initial P (w m b)).tape.length := by
    rw [extent]
    have := long m
    omega
  rw [High,(Timing.cut _ _ l).2]
  change (Weave.input (w m b))[16]?=some true ↔ b=false
  cases b
  · exact iff_of_true rfl rfl
  change (some false:Option Bool)=some true ↔ true=false
  decide

theorem actually (m : Nat) (b : Bool) :
    Octet.sample (board m b).x=(!b) :=
  sample (y:=chamber control) ⟨(ready m b).base.trans released,(ready m b).word⟩
    (admitted _ _)

theorem sameValue (m : Nat) (b : Bool) :
    Octet.sample (board m b).x=(board m b).bit 16 := by
  apply Bool.eq_iff_iff.mpr
  rw [actually,(board m b).read (source m b),TrackTriplet.valid (source m b),
    TrackTriplet.high,early]
  cases b <;> decide

theorem precise (m : Nat) (b dense : Bool) (t : Nat) :
    test count dense (board m b).x t ↔
      (∃j,Triple (Latch.initial P (w m b)) j) ∧ ∃k,t=2097152*(k+1)+16671 := by
  rw [(source m b).explicit]
  exact alarm (ready m b) (admitted m b) dense t

theorem physical (m : Nat) (b dense : Bool) :
    (∃t,test count dense (board m b).x t) ↔
      ∃j,Triple (Latch.initial P (w m b)) j := by
  constructor
  · rintro ⟨t,h⟩
    exact ((precise _ _ _ _).mp h).1
  intro z
  exact ⟨2113823,(precise ..).mpr ⟨z,0,rfl⟩⟩

theorem external (m : Nat) (b dense : Bool) (lag : Nat) :
    (∃t,test count dense (board m b).x t) ↔ Trio.locked ((board m b).received lag) := by
  rw [physical,(board m b).detect (source m b),(source m b).explicit]

end Rule30.TrackChime.Vane
