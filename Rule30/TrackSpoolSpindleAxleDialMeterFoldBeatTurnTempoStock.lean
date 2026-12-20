import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnTempoDecision
import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnCause

/-!
Synchronize a general signed source with the alternating clock.
No preimage is needed. The same eastern cells that support the
earlier observation supply the terminal packet.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Tempo
open Zero (Pending)
set_option maxHeartbeats 1650000
set_option maxRecDepth 5800

def fit (z : Row) (j : Int) (T : Nat) (s : Pulse.State) :=
  patch (Stock.core z j T) s
def home (z : Row) (j : Int) (T : Nat) := view z (-(Stock.shift j T))
def coupled (z : Row) (T : Nat) (u : ListOf) (s : Pulse.State) :=
  fit (Stock.mounted z T u) (Stock.port T u.length) (Stock.start T u.length) s
def restore (z : Row) (T l : Nat) := home z (Stock.port T l) (Stock.start T l)

structure Link (q z : Row) (e : Int) (T : Nat) (u : ListOf) (b : Bool) (s : Pulse.State) : Prop where
  keeps : Agree (restore q T u.length) z 0
  west : ∀i,i<4 → q i=false
  east : Rule30.Pulse.Blank q (Stock.endAt e (Stock.port T u.length) (Stock.start T u.length))
  loaded : Loaded q s (Stock.polls T u.length+(Meter.count u b).toNat) (Meter.value u b)

variable {z : Row} {j e : Int} {s : Pulse.State} {T L : Nat} {u : ListOf} {b : Bool}

theorem beyond (z : Row) (j : Int) (T : Nat) (s : Pulse.State) :
    Agree (home (fit z j T s) j T) (Stock.extend z j (Stock.align T))
      (Stock.edge j (Stock.align T)-24) := by
  intro i l
  rw [home,view,fit,east _ _ _ (by unfold Stock.shift;omega),Stock.core,view,
    Int.add_neg_cancel_left]

theorem linked (h : Rule30.Pulse.Blank z e) (l : 0≤e) (p : Bank.Boot z T L b)
    (d : 0≤Meter.count u b) (s : Pulse.State) :
    Link (coupled z T u s) z e T u b s := by
  have g : Dial.port T<0 := (Bank.distances T 0).2.2
  have r := Stock.left T u.length
  have m : Stock.port T u.length≤e := by omega
  have q := Stock.clear h l T u
  obtain ⟨a,t⟩ := across p 128 u d
  refine ⟨?_,fun _ f=>if_pos f,?_,ready (Stock.sync (Zero.pending t) a) s⟩
  · intro i a'
    rw [restore,coupled,beyond _ _ _ _ _ (by unfold Stock.edge;omega),
        Stock.extend,if_neg (by omega),Stock.mounted,Meter.mount,if_neg (by omega)]
  intro i o
  have f := Stock.bound m (Stock.start T u.length)
  rw [coupled,fit,east _ _ _ (by omega)]
  exact Stock.blank q m _ i o

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Tempo
