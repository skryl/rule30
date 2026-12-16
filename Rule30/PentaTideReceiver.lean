import Rule30.PentaTideTape

/-! On this restricted unbounded family the entire input is copied
literally. The common receiver computes an alarm without source
visits, precomputed answers or data-dependent appointments. -/
namespace Rule30.Penta.Tide
open Rotor.Front.Pair.Compass.Queue.Flare
open Tidepool (Word header raw nor)
open ForwardLoom.Bobbin.Fifo (scan)
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false

variable (P : Tape) (a b c : Bool) (w : Word) (k n : Nat)

def device (v : Word) := Tidepool.install 41 (raw v)

theorem common (v z : Word) (i : Int) (l : i<1603) :
    device v i=device z i :=
  Tidepool.common 41 _ _ i (show i<Tidepool.start 41 by
    rw [show Tidepool.start 41=1603 by decide];exact l)

theorem literal (v : Word) (i : Nat) :
    device v (1603+↑i)=v.getD i false := by
  rw [device,show 1603=Tidepool.start 41 by decide,Tidepool.literal _ _ _ (by omega),
    raw,if_neg (by omega),show (i:Int).toNat=i by omega]

theorem acts :
    run (device (tape a b c w)) 41 1601=nor a b c := by
  rw [device,show 1601=Pin.place 41 by decide,
    Tidepool.stationary _ Tidepool.open41 _ (by decide)]
  exact Tidepool.evaluate ..

theorem halts (h : Tail w) :
    Column.detects (device (tape a b c w)) ↔ ∃t,line (Binary.source P) (tape a b c w) t=[] :=
  (Tidepool.alarm a b c w).trans (empty P a b c w h).symm

theorem message (h : Tail w) (j : Nat) :
    run (device (tape a b c w)) 3240 2=true ↔
    (line (Binary.source P) (tape a b c w)
      (Binary.stamp P (tape a b c w) (j+1))).head?=some true := by
  rw [leading P a b c w h,device,tape,show 3240=Pin.due 41 by decide,Tidepool.level]
  cases a <;> cases b <;> cases c <;> decide

theorem trigger (h : Tail w) :
    Column.Heartbeat.breaks (device (tape a b c w)) k ↔
    (∃t,line (Binary.source P) (tape a b c w) t=[]) ∧ 3240=k := by
  rw [←halts P a b c w h,device,Tidepool.detects _ Tidepool.open41,
    Tidepool.heard _ Tidepool.open41,show Pin.due 41=3240 by decide]

theorem permanent (h : Tail w) (g : ¬∃t,line (Binary.source P) (tape a b c w) t=[]) :
    run (device (tape a b c w)) k 2=Column.Heartbeat.high 0 k := by
  rw [←halts P a b c w h,device,Tidepool.detects _ Tidepool.open41] at g
  exact Tidepool.forever Tidepool.open41 (Bool.eq_false_iff.mpr g) k

theorem changed :
    Column.detects (DoubleRelay.Bobbin.Track.Quiet.Beam.veto
      (device (tape a b c w)) 41 1601) ↔ ¬Column.detects (device (tape a b c w)) := by
  rw [device,show 1601=Pin.place 41 by decide,Tidepool.changed _ Tidepool.open41,
    Tidepool.detects _ Tidepool.open41]
  simp

end Rule30.Penta.Tide
