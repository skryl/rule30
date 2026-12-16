import Rule30.DoubleRelayBobbinTrackRetryTickMotion

/-! Every possible date selected by the first bit samples the
same second phase on an unedited ray. Both phases agree until
the decision ray, where they must disagree. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Tick
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Rail (unit)
set_option Elab.async false

variable (p : CTS.Program) (w : Word)
local notation "Q" => Queue.panel p
local notation "D" => Queue.Diagonal.date p
local notation "X" => Encoding.row (Queue.code p) w
local notation "R" => ray (run X)
local notation "F" => Rail.record p X

theorem observe (k t : Nat) : R k t=Ruler.frame X t (-↑k) := by
  rw [ray,Ruler.frame,show (↑t:Int)-↑k= -↑k+↑t by omega]

theorem repeated {k i d : Nat} (l : k≤D i) (a : unit p (i+1)∣d) (t : Nat) :
    R k (t+d)=R k t := by
  obtain ⟨m,rfl⟩ := a
  rw [observe,observe,Nat.add_comm,Ruler.add]
  apply Ruler.same (a:=-↑k) _ _ _ (Int.le_refl _)
  intro z b
  rw [Queue.encoded,Queue.install,Queue.Panel.deck,unit,Nat.mul_assoc,(Q).offset]
  have u := Queue.Diagonal.position p i
  have v := (Q).decreasing (show i<i+1 by omega)
  exact (Q).periodic _ _ _ _ (by omega)

variable {p} {s : Round} {k : Nat}

theorem head (h : Fits p s.m s.u) (l : k≤D s.u.rank) :
    x p (run X) k s=R k (phase p s.u) :=
  repeated p w l (Nat.dvd_mul_right_of_dvd (period h) _) _

theorem tail (h : Fits p s.m s.u) (l : k≤D s.u.rank) (b : Bool) :
    R k (late p s.m s.u b)=R k (phase p s.u+unit p s.u.rank) :=
  repeated p w l (Nat.dvd_mul_right_of_dvd (period h) _) _

theorem early_value (h : Fits p s.m s.u) (e : k=D s.u.rank) :
    x p (run X) k s=Rail.raw p F s.u.rank 0 (Rail.Seek.phase p s.u.value s.u.channel) := by
  subst k
  rw [head w h (Nat.le_refl _),observe,Queue.Diagonal.position,phase,Rail.reduce,
    Rail.exposed p w (Nat.zero_le _)]

theorem same_phase (h : Fits p s.m s.u) (l : k<D s.u.rank) (b : Bool) :
    x p (run X) k s=R k (late p s.m s.u b) := by
  rw [head w h (Nat.le_of_lt l),tail w h (Nat.le_of_lt l),observe,observe]
  have u := Queue.Diagonal.position p s.u.rank
  exact ((Rail.Seek.discrepancy p w s.u.rank (phase p s.u)).2 (-↑k) (by omega)).symm

theorem opposite (h : Fits p s.m s.u) (e : k=D s.u.rank) (b : Bool) :
    x p (run X) k s≠R k (late p s.m s.u b) := by
  subst k
  rw [head w h (Nat.le_refl _),tail w h (Nat.le_refl _),observe,observe,Queue.Diagonal.position]
  exact Ne.symm (Rail.Seek.discrepancy p w s.u.rank (phase p s.u)).1

theorem matched (h : Fits p s.m s.u) (l : k≤D s.u.rank) :
    output p (run X) k s=Rail.Seek.step p F k s.u := by
  rw [output,Rail.Seek.Hold.accept,Rail.Seek.step,Rail.Seek.seen]
  rcases Nat.eq_or_lt_of_le l with a|a
  · have y : x p (run X) k s≠y p (run X) k s := opposite w h a _
    rw [if_neg y,early_value w h a,a,Rail.Seek.found]
  have y : x p (run X) k s=y p (run X) k s := same_phase w h a _
  rw [if_pos y,Rail.Seek.searching p w a]

end Rule30.DoubleRelay.Bobbin.Track.Retry.Tick
