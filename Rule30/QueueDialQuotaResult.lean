import Rule30.QueueDialQuotaSensor

/-! Each finite quota gives a passive fixed-site detector for compiled Track inputs with no false positives. Halting admits some finite quota. No single quota is asserted to cover all executions. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Quota
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (Base)
open Flare.Focus.Path (live)
open Flare.Mill (trace double splice slide slideRun)
open Flare.Mill.Socket (Hit Quiet)
open Binary (age parse Move elapsed)
open Watched.Control.Motion.Duet (Map State second compute)
open Watched.Control.Motion.Duet renaming first → primary
open Watched.Control.Motion.Duet.Sync (ticks)
open Copper.GuardDuet (plate core span)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track.Timing (ten warning)
open HiddenTile.Ivy.Fifo (line takeOne tick)
local notation "program" => TrackSignal.table
set_option maxRecDepth 12000
set_option maxHeartbeats 90000


variable (P w : Word) (h : Nat)

theorem precise (a : Track.Approaches P w) (g : 0<P.length) :
    alarm (row P (Weave.input w) h) ↔
      ∃j,j≤h+30 ∧ Track.Ends (Track.boundary P w) j := by
  rw [localAlarm,exhausts _ _ _ a g]

theorem after (a : Track.Approaches P w) (g : 0<P.length)
    (r : alarm (row P (Weave.input w) h)) :
    let x := Weave.input w
    let q := board P x h
    let t := due P x h (cycles P x h)
    Hit (trace (row P x h) 2) t ∧
      ∃j,Track.Ends (Track.boundary P w) j ∧ q.visit j<143*cycles P x h ∧ 143*cycles P x h<t := by
  intro x q t
  obtain ⟨j,l,e⟩ := (precise P w h a g).mp r
  refine ⟨hit P x h ((localAlarm P x h).mp r),j,e,?_,?_⟩
  · have b : HiddenTile.Ivy.Fifo.line (program P) x j=[] := (e _).mpr (Nat.le_refl _)
    have z : 0<pace P x := Nat.two_pow_pos _
    have c := Nat.pow_le_pow_right (by decide : 0<2) l
    have d : 0<cycles P x h :=
      Nat.mul_pos z (Nat.mul_pos (by decide) (Nat.two_pow_pos _))
    suffices q.visit j≤cycles P x h by omega
    change pace P x*(age j (HiddenTile.Ivy.Fifo.line (program P) x j)-age 0 x)≤_
    rw [b,age,show Binary.body []=0 from rfl,cycles]
    apply Nat.mul_le_mul_left
    omega
  unfold t due opening Lead.due;omega

theorem complete (a : Track.Approaches P w) (g : 0<P.length) :
    (∃d,alarm (row P (Weave.input w) d)) ↔ Weave.Stops (Track.machine P).compile (false,w) := by
  simp only [localAlarm]
  exact Quota.exact P w a g

theorem increasing (d : Nat) (l : h≤d) : alarm (row P w h) → alarm (row P w d) := by
  rw [localAlarm,localAlarm]
  exact monotone P w h d l

theorem silent (a : Track.Approaches P w) (g : 0<P.length)
    (e : ¬Weave.Stops (Track.machine P).compile (false,w)) :
    Quiet (trace (row P (Weave.input w) h) 2) :=
  quiet _ _ _ (fun v => e ((Quota.exact P w a g).mp ⟨h,v⟩))

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem compiled :
    (∃d,alarm (row (Track.Binary.payload p) (Track.Binary.input p s) d)) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (complete _ _ (Track.Binary.approaches p s) ((Weave.Counter.Small.symbols n).program_pos _)).trans
    (Track.Binary.correct p s)

theorem fixed :
    (∃d,alarm (row Track.Fixed.P (Track.Fixed.input p s) d)) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (complete _ _ (Track.Fixed.approaches p s) (List.length_pos_iff.mpr Track.Fixed.nonempty)).trans
    (Track.Fixed.correct p s)

theorem twin :
    (∃d,alarm (row Track.Twin.Fixed.P (Track.Twin.Fixed.seed p s) d)) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (complete _ _ (Track.Twin.approaches Universal.program (Universal.initial p s))
    (List.length_pos_iff.mpr Track.Twin.Fixed.nonempty)).trans (Track.Twin.Fixed.correct p s)

theorem script :
    (∃d,alarm (row Script.payload (Script.input p s) d)) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (complete _ _ (TrackSignal.Beacon.scriptApproaches p s)
    (Script.alphabet.program_pos _)).trans (Script.fixed p s)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Quota
