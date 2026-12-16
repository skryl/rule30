import Rule30.QueueDialTempoPort

/-! A path uses just the physical clocks, the list of rule lengths and the finite band read at each command. It is uniquely determined from the installed row. The physical receiver does not perform this verification. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tempo
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare.Focus.Path (live)
open Binary (age parse Move elapsed)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track (machine thin)
open DoubleRelay.Bobbin.Track.Timing (ten warning)
open QueueVeto.FuseTrack (Trial Ready)
open TrackSignal (atRank)
local notation "program" => TrackSignal.table
local notation "tapeAt" => HiddenTile.Ivy.Fifo.line
local notation "input" => Weave.input
set_option maxRecDepth 4200
set_option maxHeartbeats 180000
open Duplex (Good P block rank)


def Route (c : Clock) (s : List Nat) : Nat → Nat → Prop
  | 0,t => t=0
  | j+1,t => ∃u d,Route c s j u ∧ Advances c s (c.row u) d ∧ t=u+d

theorem route {p : CTS.Program} {c : Clock} {w : Word}
    (g : Binary.Loaded c p) (e : c.E=age 0 w) (j t : Nat) :
    Route c (shape p) j t ↔ live p w j ∧ t=timing p w j := by
  induction j generalizing t with
  | zero =>
    rw [Route,init]
    exact ⟨fun h => ⟨fun _ l => (Nat.not_lt_zero _ l).elim,h⟩,And.right⟩
  | succ j ih =>
    rw [Route]
    constructor
    · rintro ⟨u,d,h,v,rfl⟩
      obtain ⟨a,rfl⟩ := (ih u).mp h
      have l : live p w (j+1) := by
        intro i b
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ b) with rfl|p
        · exact fun f => terminal e a f _ v
        exact a i p
      obtain ⟨r,_,z,b⟩ := move g e l
      rw [(z _).mp v]
      exact ⟨l,b⟩
    rintro ⟨l,rfl⟩
    obtain ⟨r,_,z,b⟩ := move g e l
    exact ⟨_,r,(ih _).mpr ⟨fun i a => l i (by omega),rfl⟩,(z r).mpr rfl,b.symm⟩

theorem launched {m : Nat} {a b : Bool} {w : Word} (g : Good m a b w) :
    Route (board w).clock (shape (program Duplex.P)) (Duplex.rank w) (board w).u := by
  apply (route (p:=program Duplex.P) (w:=input w) (board w).loaded rfl ..).mpr
  exact ⟨current g,authentic g⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tempo
