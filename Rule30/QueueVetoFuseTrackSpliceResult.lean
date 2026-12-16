import Rule30.QueueVetoFuseTrackSpliceBlocked

/-! All western phases at the primary raw warning and its
synchronized copies. The physical conclusion assumes no receiver
program and makes no demand on a particular guard. -/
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
namespace Splice
open Queue.Flare (bit)


variable {P w : Word} {c : Clock} {e : Encoding} {j n k δ : Nat}

theorem warning (a : c.E+n=age j Track.Timing.ten) (k : Nat) :
    c.E+(n+West.delay j k)=2^(j+1)*(2*(513+k)+1) := by
  rw [Phase.absolute a,Track.Timing.ten_body]
  congr 1;omega

theorem echo (u : c.x=e.row w) (a : c.E+n=age j Track.Timing.ten)
    (d : 13∣k ∨ 13∣c.P) (g : Front c j (n+West.delay j k) δ) (r : 2*δ≤j) :
    ↑j≤ceiling c (e.start w) := by
  apply bounded u (warning a k) _ g r
  rcases d with v|v
  · rw [warning a k]
    apply Nat.dvd_mul_left_of_dvd
    apply Nat.dvd_mul_left_of_dvd
    omega
  exact Nat.dvd_mul_right_of_dvd v _

theorem primary (u : c.x=e.row w) (a : c.E+n=age j Track.Timing.ten)
    (g : Front c j (n+2^j) δ) (r : 2*δ≤j) :
    ↑j≤ceiling c (e.start w) := by
  apply echo u a (k:=0) (.inl (by decide)) _ r
  simpa [West.delay] using g

def delivered (P w : Word) (c : Clock) :=
  ∃ j n k δ, Route P c j n ∧ (atRank P w j).tape=Track.Timing.ten ∧
    (13∣k ∨ 13∣c.P) ∧ 2*δ≤j ∧ Front c j (n+West.delay j k) δ

def deadline (c : Clock) (start : Int) := (ceiling c start).toNat+30

theorem byDeadline (u : c.x=e.row w) (a : c.E=age 0 (Weave.input w))
    (g : Queue.Binary.Loaded c (table P)) (f : Track.Approaches P w) (b : 0<P.length)
    (v : delivered P w c) :
    CTS.halted (atRank P w (deadline c (e.start w))) := by
  obtain ⟨j,n,k,δ,l,h,d,r,t⟩ := v
  obtain ⟨m,rfl⟩ := (route g a j n).mp l
  have z := echo u (h ▸ (Queue.Binary.reaches a m).2.1) d t r
  have q := (Beacon.observed P w j).mpr ⟨m,h⟩
  rcases (Beacon.two f b j).mp q with y | y
  · exact (y (deadline c (e.start w))).mpr (by unfold deadline;omega)
  exact (y (deadline c (e.start w))).mpr (by unfold deadline;omega)

theorem finite (u : c.x=e.row w) (a : c.E=age 0 (Weave.input w))
    (g : Queue.Binary.Loaded c (table P)) (f : Track.Approaches P w) (b : 0<P.length)
    (s : Weave.Stops (Track.machine P).compile (false,w) → delivered P w c) :
    Weave.Stops (Track.machine P).compile (false,w) ↔
      CTS.halted (atRank P w (deadline c (e.start w))) :=
  ⟨fun h => byDeadline u a g f b (s h),fun h => ⟨_,h⟩⟩

end Splice
end Rule30.QueueVeto.FuseTrack
