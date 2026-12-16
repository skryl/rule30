import Rule30.QueueVetoFuseTrackBoundarySlide
import Rule30.TrackWestClear

/-! If every halting computation delivered one actual warning
through this exact interface, a bounded simulation would suffice.
Even choosing an arbitrarily late echo cannot remove that bound. -/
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
namespace Boundary
open Queue.Flare (bit)

variable {P w : Word} {c : Clock} {e : Encoding} {j n k δ : Nat}

theorem phased {v : Word} (g : c.E+n=age j v) :
    2^(j+1)∣c.E+(n+West.delay j k) := by
  refine ⟨body v+3+2*k,?_⟩
  rw [←Nat.add_assoc,g,West.delay,←Nat.add_assoc,
    Nat.pow_succ 2 (j+1),Nat.mul_add (2^(j+1)) (body v+3),
    Nat.mul_assoc (2^(j+1)) 2 k,age,Nat.pow_succ,Nat.mul_assoc (2^j) 2 (body v+3),
    show 2*(body v+3)=2*body v+5+1 by omega,Nat.mul_succ (2^j) (2*body v+5)]

def encounter (c : Clock) (j n k δ : Nat) :=
  let t := c.P*(n+West.delay j k)+δ
  Face (run c.x t) (c.tap (j+1)+↑t)

theorem limit {v : Word} (u : c.x=e.row w) (a : c.E+n=age j v)
    (r : 2*δ≤j) (h : encounter c j n k δ) :
    ↑j≤ceilingAt c (e.start w) :=
  unknown u (phased (k:=k) a) r h

def delivered (P w : Word) (c : Clock) :=
  ∃ j n k δ, Route P c j n ∧ (atRank P w j).tape=Track.Timing.ten ∧
    2*δ≤j ∧ encounter c j n k δ

def deadline (c : Clock) (start : Int) := (ceilingAt c start).toNat+30

theorem bounded (u : c.x=e.row w) (a : c.E=age 0 (Weave.input w))
    (g : Queue.Binary.Loaded c (table P)) (f : Track.Approaches P w) (b : 0<P.length)
    (v : delivered P w c) :
    CTS.halted (atRank P w (deadline c (e.start w))) := by
  obtain ⟨j,n,k,δ,l,h,r,t⟩ := v
  obtain ⟨m,rfl⟩ := (route g a j n).mp l
  have z := limit u (Queue.Binary.reaches a m).2.1 r t
  have q := (Beacon.observed P w j).mpr ⟨m,h⟩
  rcases (Beacon.two f b j).mp q with y | y
  · exact (y (deadline c (e.start w))).mpr (by unfold deadline;omega)
  exact (y (deadline c (e.start w))).mpr (by unfold deadline;omega)

theorem finite (u : c.x=e.row w) (a : c.E=age 0 (Weave.input w))
    (g : Queue.Binary.Loaded c (table P)) (f : Track.Approaches P w) (b : 0<P.length)
    (s : Weave.Stops (Track.machine P).compile (false,w) → delivered P w c) :
    Weave.Stops (Track.machine P).compile (false,w) ↔
      CTS.halted (atRank P w (deadline c (e.start w))) :=
  ⟨fun h => bounded u a g f b (s h),fun h => ⟨_,h⟩⟩

end Boundary
end Rule30.QueueVeto.FuseTrack
