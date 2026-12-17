import Rule30.TrackLyricWestProbeReporter

/-! On each genuine capture the line reports at one tick exactly
when that command has empty input. The clock and phase counters of
the Queue do not enter the auxiliary lattice's local transitions. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Stretch (high)
set_option Elab.async false
set_option maxHeartbeats 1650000
set_option maxRecDepth 1500

variable {p : CTS.Program} {w : Word} {k t j d H r : Nat} {v : List Pair}

theorem doubled (q : 0<j) : (2*j).log2=j.log2+1 := by
  have a := (Nat.le_log2 (Nat.ne_of_gt q)).mp (Nat.le_refl _)
  have b : j<2^(j.log2+1) := Nat.lt_log2_self
  apply logarithm
  · rw [Nat.pow_succ];omega
  omega

theorem matchGap (g : 0<tail H) :
    (2*lead H).log2%3=(2*tail H).log2%3 ↔ positiveBit H=true := by
  have a : 0<lead H := Nat.two_pow_pos _
  have b : 2^H.log2≤H := by
    have y : 0<H := by unfold tail at g;omega
    exact (Nat.le_log2 (Nat.ne_of_gt y)).mp (Nat.le_refl _)
  have u : tail H<H := by unfold lead at a;unfold tail lead;omega
  have f : (tail H).log2<H.log2+1 :=
    (Nat.log2_lt (Nat.ne_of_gt g)).mpr (Nat.lt_trans u Nat.lt_log2_self)
  rw [doubled a,doubled g,positiveBit,distance,decide_eq_true_eq,lead,Nat.log2_two_pow]
  omega

theorem exactSignal (l : v.length=3*2^d) (b : lead (high v)=2*2^d)
    (z : 0<tail (high v)) (t : Nat) :
    signal v t=true ↔ t=v.length+2*(v.length-1) ∧ positiveBit (high v)=true := by
  have y : 2*2^d<high v := by unfold tail at z;omega
  have q := report (f:=view v) l y (show high v=top (record (view v) (v.length-1)) (v.length-1) by rfl) t
  rw [signal,q,←b,←tail,matchGap z]

theorem bits (o : opening p w k t) (a : 0<k) (l : large p w k) :
    let v := observed p w k t
    lead (high v)=2*2^(depth p w.length k) ∧ 0<tail (high v) := by
  have u := (measurement o a l).1
  rw [span] at u
  obtain ⟨_,y,_⟩ := coordinate p w k a l (actual o a l)
  exact ⟨by omega,by omega⟩

theorem trueVisit (o : opening p w k t) (a : 0<k) (l : large p w k) (r : Nat) :
    let v := observed p w k t
    signal v r=true ↔ r=v.length+2*(v.length-1) ∧ line p w k=[] := by
  obtain ⟨m,u⟩ := bits o a l
  dsimp only
  rw [exactSignal (length ..) m u,(measurement o a l).2.2]

end Rule30.TrackLyric.West.Probe.Sync.Relay
