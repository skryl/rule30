import Rule30.QuickLibrarySteerRawGateProgram
import Rule30.FlareTidepoolRead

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

/-! An appointment fed by the Tidepool station has a single
common western preparation for all eastern sources. -/

open Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool (Opens)

def pool (t : Nat) (v : List Cmd) (x : Row) := mount (Flare.Tidepool.input x) t 6 v

theorem shared (x y : Row) (t : Nat) (j : Int) (e : Opens t) :
    Flare.Beam.past (Flare.Beam.east (Flare.Tidepool.input x) (j-6)) t j=
    Flare.Beam.past (Flare.Beam.east (Flare.Tidepool.input y) (j-6)) t j := by
  funext u
  dsimp only [Flare.Beam.past]
  rw [Flare.Beam.translate,Flare.Beam.translate,Flare.Beam.translate,Flare.Beam.translate]
  have p := Flare.Tidepool.past (Flare.Tidepool.pool x) (Flare.Tidepool.pool y) e u.val u.isLt
  exact Prod.ext (p _ (by omega)) (p _ (by omega))

theorem common (x y : Row) (t : Nat) (e : Opens t) (v : List Cmd) (i : Int)
    (l : i<start t v.length+2) : pool t v x i=pool t v y i := by
  dsimp only [pool,mount]
  rw [load,load,shared x y t _ e]
  split
  · rfl
  rw [Flare.Beam.east,Flare.Beam.east,Flare.Tidepool.input,Flare.Tidepool.input]
  split
  · rfl
  rw [if_pos (by omega),if_pos (by omega)]

theorem literal (x : Row) (t : Nat) (v : List Cmd) (i : Int) (l : 0≤i) :
    pool t v x (start t v.length+2+i)=x i := by
  dsimp only [pool,mount]
  rw [load,if_neg (by omega),Flare.Beam.east,Flare.Tidepool.input,
    if_neg (by omega),if_neg (by omega),
    show start t v.length+2+i-(start t v.length-6)-8=i by omega]

theorem read (x : Row) (t : Nat) (v : List Cmd) (u : Nat) (e : u≤t) :
    run (pool t v x) u (start t v.length)=Flare.Tidepool.sample x u := by
  have q := source (Flare.Tidepool.input x) t 6 v u 6 (by omega)
  rwa [show 6+(start t v.length-6)=start t v.length by omega] at q

end Rule30.Quick.Seven.Library.Steer.RawGate
