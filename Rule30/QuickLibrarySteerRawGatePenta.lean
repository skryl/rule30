import Rule30.QuickLibrarySteerRawGatePool
import Rule30.PentaSwitchAlarm

namespace Rule30.Quick.Seven.Library.Steer.RawGate
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 9000
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare (bit)
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Pin (Port Fits place)
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Pin.Passage (Verdict)
open Rule30.Rotor.Front.Pair.Compass.Queue
open Rule30.DoubleRelay.Bobbin.Track.Quiet.Dock (west)

/-! A generated Penta report enters the register. For any
fixed program the two mode and source choices have one western
preparation. Both of the earlier generated contacts remain visible. -/

def sender (p b : Bool) (v : List Cmd) := pool 7090 v (Penta.Switch.payload p b)

theorem slot : Flare.Tidepool.Opens 7090 := by unfold Flare.Tidepool.Opens;decide +kernel

theorem westFixed (p b q c : Bool) (v : List Cmd) (i : Int)
    (h : i<start 7090 v.length+2) : sender p b v i=sender q c v i :=
  common _ _ _ slot _ _ h

theorem preserved (p b : Bool) (v : List Cmd) (u : Nat) (i : Int)
    (h : 6-↑(7090:Nat)+↑u≤i) :
    run (sender p b v) u (i+(start 7090 v.length-6))=
      run (Penta.Switch.row p b) u (i+(227190-6)) := by
  have e := Flare.Tidepool.preserved (Penta.Switch.payload p b) slot u i (by omega)
  rw [show Flare.Pin.shift 7090 6=227190-6 by decide +kernel] at e
  exact (source _ _ _ _ _ _ h).trans e.symm

theorem generated (p b : Bool) (v : List Cmd) :
    let j := start 7090 v.length
    run (sender p b v) 187 (j+204)=b ∧
    run (sender p b v) 1323 (j+1334)=Penta.Switch.output p b := by
  have m := (Penta.Switch.firstHead p b false).2
  have n := (Penta.Switch.secondHead p b false).2
  rw [Penta.Switch.ordinary,Bool.xor_false] at m n
  dsimp only
  rw [show start 7090 v.length+204=210+(start 7090 v.length-6) by omega,
    show start 7090 v.length+1334=1340+(start 7090 v.length-6) by omega,
    preserved _ _ _ _ _ (by decide),preserved _ _ _ _ _ (by decide)]
  exact ⟨m,n⟩

theorem signal (p b : Bool) :
    Flare.Tidepool.sample (Penta.Switch.payload p b) 7090=(!Penta.Switch.output p b) := by
  have g := Penta.Switch.reaches p b false false
  rw [Penta.Switch.single,Penta.Switch.ordinary,Bool.xor_false,Bool.xor_false] at g
  rw [←Flare.Tidepool.stationary _ slot 7090 (by decide),
    show place 7090=227190 by decide +kernel]
  exact g

theorem armed (p b : Bool) (v : List Cmd) :
    Board (run (sender p b v) 7090) (start 7090 v.length) v (!Penta.Switch.output p b) := by
  rw [←signal]
  exact beginAt (Flare.Tidepool.input (Penta.Switch.payload p b)) _ 6 v

theorem series (p b : Bool) (v : List Cmd) :
    Verdict (fun u => run (sender p b v) u 2) (eval v (!Penta.Switch.output p b))
      (Flare.Pin.due (finish 7090 v.length)) := (armed p b v).bell

theorem intervention (p b : Bool) (v : List Action) :
    Verdict (record (sender p b (v.map Action.cmd)) 7090 (start 7090 v.length) v)
      (actual v (!Penta.Switch.output p b)) (Flare.Pin.due (finish 7090 v.length)) := by
  rw [←signal]
  exact trace (Flare.Tidepool.input (Penta.Switch.payload p b)) _ 6 v

end Rule30.Quick.Seven.Library.Steer.RawGate
