import Rule30.QueueVetoBothTransfer

/-! The complete site-2 movie includes every tick before and
between the two possible edits. No observation starts late. -/
namespace Rule30.QueueVeto.Both
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Penta.Match.Tide (Lane Drives)
open DoubleRelay.Bobbin.Track.Quiet.Beam (veto)
open Pin.Passage (Verdict)
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def movie (x : Row) (i j : Bool) (t : Nat) :=
  if t<512 then run x t 2
  else if t<1280 then run (touch x 512 (↑A+shift) i) (t-512) 2
  else run (second x i j) (t-1280) 2

theorem unedited (x : Row) : movie x false false=fun t => run x t 2 := by
  funext t
  rw [movie]
  split
  · rfl
  split
  · rw [touch,if_neg (by decide),←run_add,Nat.add_sub_of_le (by omega)]
  rw [second,pastA,touch,touch,if_neg (by decide),if_neg (by decide),
    ←run_add,←run_add,←run_add,show 512+(5+(763+(t-1280)))=t by omega]

theorem measured (z : Row) (i j : Bool) :
    movie (Tidepool.install date z) i j=
      fun t => run (witnessRow (Tidepool.install date z) i j) t 2 := by
  have g := Pin.cover (Tidepool.input z) date 6
  rw [←Tidepool.constructed z opening] at g
  have h : Pin.Port (run (witnessRow (Tidepool.install date z) i j) date) (Pin.place date) := by
    rw [spliceEnd]
    exact (linked z i j).port
  have e (u : Nat) (l : u<1280) :
      run (Tidepool.install date z) u 2=run (witnessRow (Tidepool.install date z) i j) u 2 := by
    have z : u≤date := by unfold date;omega
    rw [(Pin.ready date).exterior g z _ (by decide),
        (Pin.ready date).exterior h z _ (by decide)]
  funext t
  rw [movie]
  split
  · exact e _ (by omega)
  split
  · rw [←e _ (by omega),untouched _ _ _ _ _ (by unfold A shift Pin.shift Pin.place date;omega),
      Nat.add_sub_of_le (by omega)]
  rw [←spliceB,←run_add,Nat.add_sub_of_le (by omega)]

theorem verdict (z : Row) (i j : Bool) :
    Verdict (movie (Tidepool.install date z) i j) (final (Tidepool.input z) 0 i j 6) (Pin.due date) := by
  have h : Pin.Port (run (witnessRow (Tidepool.install date z) i j) date) (Pin.place date) := by
    rw [spliceEnd]
    exact (linked z i j).port
  have g := Pin.Passage.record h (Pin.ready date)
  rw [spliceEnd,(linked z i j).endBit] at g
  rw [measured]
  exact g

end Rule30.QueueVeto.Both
