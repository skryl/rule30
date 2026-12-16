import Rule30.QueueVetoChorusSource

/-! The fixed five-appendant interpreter. The row depends on the
chosen slot. A real generated positive bit in such a row drives
the Vane latch indefinitely. One row serving every slot is open. -/
namespace Rule30.QueueVeto.Chorus
open Rotor.Front.Pair.Compass.Queue.Flare
open HiddenTile.Ivy.Fifo (Word line)
open TrackChime
open DoubleRelay.Bobbin.Track (Quiet.Beam)
open TagRelay TagRelay.Apex
open HiddenTile.Fir (view)
open HiddenTile.Holly.Home.Sixteen (Ready)
open Quick.Seven.Library.Steer.Back (forward predecessor repair restore)
open Beacon.Long (test count)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 1700000
open Penta.Pulse (timing input)
open Penta.Chorus (flag)
open DoubleRelay.Bobbin.Universal (initial)

variable (p : Two.CM.Table) (s : Two.CM.State) (j r : Nat)

def station := row (input p s) (Penta.Pulse.tick j) r false timing.P
def whenDue := due (Penta.Pulse.tick j) r timing.P
def whenRaw := appointment (input p s) (Penta.Pulse.tick j) r false timing.P
def whereRaw := junction (input p s) (Penta.Pulse.tick j) r false timing.P
def diagnostic := DoubleRelay.Bobbin.Track.Quiet.Beam.veto (station p s j r)
  (whenRaw p s j r) (whereRaw p s j r)

theorem measured :
    run (station p s j r) (whenRaw p s j r) (whereRaw p s j r)=true ↔ flag p s j :=
  (live (input p s) (Penta.Pulse.tick j) r false timing.P).captured

theorem detection (dense : Bool) : reports (station p s j r) dense ↔ flag p s j :=
  tapeCorrect (input p s) (Penta.Pulse.tick j) r false timing.P dense

theorem reversed (dense : Bool) : reports (diagnostic p s j r) dense ↔ ¬flag p s j :=
  tapeVeto (input p s) (Penta.Pulse.tick j) r false timing.P dense

theorem held (dense : Bool) (i : Nat) :
    test count dense (station p s j r) (whenDue j r+i+lag) ↔
      flag p s j ∧ ∃k,i=2097152*k :=
  tapeHeld (input p s) (Penta.Pulse.tick j) r false timing.P dense i

theorem changedTrace (dense : Bool) (i : Nat) :
    test count dense (diagnostic p s j r) (whenDue j r-whenRaw p s j r+i+lag) ↔
      ¬flag p s j ∧ ∃k,i=2097152*k :=
  (live (input p s) (Penta.Pulse.tick j) r false timing.P).reversed dense i

theorem together (q : Two.CM.Table) (v : Two.CM.State) (u : Nat) (l : u<whenDue j r)
    (i : Int) (h : i≤281) :
    run (station p s j r) u i=run (station q v j r) u i :=
  commonSource _ _ _ _ _ _ _ _ l _ h

theorem genuine (dense : Bool) (z : reports (station p s j r) dense) :
    (input p s).length≤Penta.Pulse.tick j :=
  Penta.Chorus.full timing Penta.Pulse.wide
    (initial (Two.CM.program p) (Two.CM.start p s)) j r
    ((Penta.Chorus.detects p s j r).mpr ((detection p s j r dense).mp z))

theorem uncut (dense : Bool) (z : reports (station p s j r) dense) :
    station p s j r=panel Penta.Pulse.source Penta.Pulse.source (input p s)
      (Penta.Pulse.tick j) r false (Penta.Chorus.time j r) := by
  rw [station,row,Penta.Chorus.installation,
    List.take_of_length_le (Nat.le_succ_of_le (genuine p s j r dense z))]
  rfl

variable (rounds : Nat → Nat)

theorem fixed (dense : Bool) :
    (∃j,reports (station p s j (rounds j)) dense) ↔ Two.CM.Terminates p s := by
  simp only [detection]
  exact Penta.Pulse.terminates p s

theorem permanent (dense : Bool) :
    (∃i,∀j,i≤j → reports (station p s j (rounds j)) dense) ↔ Two.CM.Terminates p s := by
  simp only [detection]
  exact Penta.Pulse.permanent p s

theorem cofinal (dense : Bool) (service : Nat → Prop)
    (available : ∀i,∃j,i≤j ∧ service j) (cut : Nat) :
    (∃j,cut≤j ∧ service j ∧ reports (station p s j (rounds j)) dense) ↔
      Two.CM.Terminates p s := by
  simp only [detection]
  exact Penta.Pulse.retry p s service available cut

theorem silent (dense : Bool) (h : ¬Two.CM.Terminates p s) (t : Nat) :
    ¬matchAt (station p s j r) dense t := by
  intro a
  exact h ((Penta.Pulse.terminates p s).mp ⟨j,(detection p s j r dense).mp ⟨t,a⟩⟩)

end Rule30.QueueVeto.Chorus
