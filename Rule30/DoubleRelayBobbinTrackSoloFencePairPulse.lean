import Rule30.DoubleRelayBobbinTrackSoloFencePairSource
import Rule30.DoubleRelayBobbinTrackSoloFencePulse

/-! A fixed site and a two-tick window on the Penta Pulse interpretation of every two-counter machine program. The west is still generated separately for each job. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Spur (heads)
open Post
set_option Elab.async false

namespace Pair.Pulse
open Post.Reader
open Post.Reader.Jobs (payload service)
open Fence.Pulse (unit)
set_option maxHeartbeats 1800000

variable (a : Post.Reader.Jobs.Job)

def seed := Pair.row (unit a 0)

theorem literal (i : Int) (h : 11<i) :
    seed a i=Post.Reader.east Penta.Pulse.source (payload a) 38 i :=
  (Pair.preserved (unit a 0) i (by change 11-(↑(0:Nat):Int)<i; omega)).symm

theorem delayed (s cut : Nat) :
    (∃t,s≤t ∧ cut≤t ∧ Pair.alarm (Pair.row (unit a s)) t) ↔ Two.CM.Terminates a.1 a.2 :=
  Pair.cofinal (unit a s) (Jobs.accepts a) (Jobs.reports a) (Jobs.permanent a) cut

theorem fixed (cut : Nat) :
    (∃t≥cut,Pair.alarm (seed a) t) ↔ Two.CM.Terminates a.1 a.2 := by
  simpa only [seed,Nat.zero_le,true_and] using delayed a 0 cut

theorem raw (cut : Nat) :
    (∃t≥cut,run (seed a) t 11=false ∧ run (seed a) (t+1) 11=false) ↔
      Two.CM.Terminates a.1 a.2 :=
  fixed a cut

theorem origin (t : Nat) :
    Pair.alarm (seed a) t ↔ ∃n,t+1=Pair.receipt (unit a 0) n ∧
      (HiddenTile.Ivy.Fifo.line Penta.Pulse.source (payload a)
        (Penta.Pulse.tick (Pair.index (unit a 0) n))).head?=some true := by
  rw [seed,Pair.exact (unit a 0) (by exact Nat.zero_le _)]
  exact exists_congr (fun n => and_congr_right fun _ => Jobs.meaning a _)

theorem gate (n : Nat) (b : Bool) :
    let u := unit a 0
    Pair.alarm (Wire.set (run (seed a) (Pair.tick u n)) (11+↑(Pair.hops u n)) b)
      (Pair.hops u n-1) ↔ b=true :=
  Pair.toggle (unit a 0) n b

theorem prior (n : Nat) (b : Bool) {j : Nat} (l : j<Pair.hops (unit a 0) n-1) :
    let u := unit a 0
    ¬Pair.alarm (Wire.set (run (seed a) (Pair.tick u n)) (11+↑(Pair.hops u n)) b) j :=
  Pair.earliest (unit a 0) n b l

end Pair.Pulse

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence
