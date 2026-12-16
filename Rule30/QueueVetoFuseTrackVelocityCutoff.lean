import Rule30.QueueVetoFuseTrackVelocityWarning

/-! A route that needs the intact western half near one of these
taps after a ten-cell visit grants an effective finite deadline.
No bound on the receiver delay or the echo number is assumed. -/
namespace Rule30.QueueVeto.FuseTrack.Velocity
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Flare (Base same bit)
open Queue.Fast (Clock)
open Queue.Binary (age body)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
open TrackSignal
set_option maxRecDepth 8192
set_option Elab.async false

variable {P w : Word} {c : Clock} {e : Encoding} {b : Int}

def delivered (P w : Word) (c : Clock) (b : Int) :=
  ∃ j n i t g r,Route P c j n ∧ (atRank P w j).tape=Track.Timing.ten ∧
    c.P*n≤t ∧ 0<r ∧ r≤513 ∧ r*2^i≤2^j*1026 ∧ Close r t g b ∧ Near c i t g

def deadline (c : Clock) (a b : Int) := rank c a b 513+30

theorem byDeadline (u : c.x=e.row w) (a : c.E=age 0 (Weave.input w))
    (g : Queue.Binary.Loaded c (table P)) (f : Track.Approaches P w) (p : 0<P.length)
    (v : delivered P w c b) :
    CTS.halted (atRank P w (deadline c (e.start w) b)) := by
  obtain ⟨j,n,i,t,s,r,l,h,y,_,q,d,close,near⟩ := v
  obtain ⟨m,rfl⟩ := (route g a j n).mp l
  have start : c.E+_=age j Track.Timing.ten := h ▸ (Queue.Binary.reaches a m).2.1
  have z := rankBound u (launched (i:=i) (r:=r) start y (by rw [Track.Timing.ten_body];exact d))
    near close q
  have w0 := (Beacon.observed P w j).mpr ⟨m,h⟩
  rcases (Beacon.two f p j).mp w0 with k|k
  · exact (k (deadline c (e.start w) b)).mpr (by unfold deadline;omega)
  exact (k (deadline c (e.start w) b)).mpr (by unfold deadline;omega)

theorem finite (u : c.x=e.row w) (a : c.E=age 0 (Weave.input w))
    (g : Queue.Binary.Loaded c (table P)) (f : Track.Approaches P w) (p : 0<P.length)
    (s : Weave.Stops (Track.machine P).compile (false,w) → delivered P w c b) :
    Weave.Stops (Track.machine P).compile (false,w) ↔
      CTS.halted (atRank P w (deadline c (e.start w) b)) :=
  ⟨fun h => byDeadline u a g f p (s h),fun h => ⟨_,h⟩⟩

end Rule30.QueueVeto.FuseTrack.Velocity
