import Rule30.QueueVetoFuseTrackTrial

/-! Every earlier voltage of the installed clock agrees with
the same reference at its own true moving tap. -/
namespace Rule30.QueueVeto.FuseTrack
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Flare (Base same inspect interior)
open Queue.Flare.Mill (slide slideRun)
open Queue.Fast (Clock)
open Queue.Binary (age body)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
open TrackSignal
open Quick.Seven.Library.Steer.Back (repair restore)
set_option maxRecDepth 8192
set_option Elab.async false

namespace Trial
variable (a : Trial) {u j : Nat}

theorem offset (h : j≤a.j) : a.pin≤a.ref.tap (j+1)-a.shift := by
  have z : a.ref.tap (a.j+1)≤a.ref.tap (j+1) := by
    rcases Nat.lt_or_eq_of_le h with e|rfl
    · exact Int.le_of_lt (a.ref.decreasing (by omega))
    omega
  change a.pin≤a.ref.tap (j+1)-(a.ref.tap (a.j+1)-a.pin)
  omega

theorem tapAt (h : j≤a.j) :
    a.clock.tap (j+1)=a.ref.tap (j+1)-a.shift := by
  let d := a.ref.tap (j+1)-a.shift
  have y : Rightmost (a.clock.row (2^(j+1))) a.clock.x d := by
    have z := a.ref.front a.epoch (j+1)
    have k : a.pin≤d := a.offset h
    constructor
    · change frame a.seed (a.ref.P*2^(j+1)) d≠a.seed d
      rw [a.rows _ _ k,a.first _ k,show d+a.shift=a.ref.tap (j+1) by unfold d;omega]
      exact z.1
    intro i l
    change frame a.seed (a.ref.P*2^(j+1)) i=a.seed i
    rw [a.rows _ _ (by omega),a.first _ (by omega)]
    exact z.2 _ (by unfold d at l;omega)
  exact (a.clock.change (j+1)).unique y

def probeTick (j u : Nat) := a.clock.P*(u+2^j)
def probeSite (j u : Nat) := a.clock.tap (j+1)+↑(a.probeTick j u)

theorem authentic (h : j≤a.j) (l : Route a.P a.clock j u) :
    run a.seed (a.probeTick j u) (a.probeSite j u)=
      (atRank a.P a.w j).tape.headD true := by
  have e : a.clock.E=age 0 (Weave.input a.w) := rfl
  obtain ⟨f,rfl⟩ := (route a.loaded e _ _).mp l
  let n := Queue.Binary.elapsed (table a.P) (Weave.input a.w) j
  have w : a.epoch+n=age j (atRank a.P a.w j).tape :=
    (Queue.Binary.reaches e f).2.1
  change frame a.seed (a.ref.P*(n+2^j)) (a.clock.tap (j+1))=_
  rw [a.tapAt h,a.rows _ _ (a.offset h),Int.sub_add_cancel,←Nat.add_assoc,w,Clock.add]
  exact Beacon.voltage a.P j _

theorem sooner (g : a.Genuine) (h : j<a.j) (l : Route a.P a.clock j u) :
    a.probeTick j u<a.ticks := by
  have e : a.clock.E=age 0 (Weave.input a.w) := rfl
  obtain ⟨p,z⟩ := a.certified.mp g
  have f := (route a.loaded e j u).mp l
  have v : u<a.u := by
    rw [z,f.2]
    exact Queue.Binary.earlier a.loaded e p h
  exact Nat.mul_lt_mul_of_pos_left
    (Nat.add_lt_add_of_lt_of_le v (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt h)))
    a.clock.positive

end Trial
end Rule30.QueueVeto.FuseTrack
