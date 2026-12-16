import Rule30.QueueVetoRaceScan

/-! These times describe the outcome of the detector. They are used
only in auditing the four real jobs and twelve interventions. -/
namespace Rule30.QueueVeto.Race
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option maxHeartbeats 18000000

def completion : Bool → Bool → Bool → Bool → Nat
  | false,false,false,false => 603
  | false,false,false,true => 823
  | false,false,true,false => 251
  | false,false,true,true => 251
  | false,true,false,false => 801
  | false,true,false,true => 405
  | false,true,true,false => 603
  | false,true,true,true => 603
  | true,false,false,false => 339
  | true,false,false,true => 339
  | true,false,true,false => 724
  | true,false,true,true => 273
  | true,true,false,false => 394
  | true,true,false,true => 394
  | true,true,true,false => 438
  | true,true,true,true => 537

theorem actual : ∀a b i j,
    completion a b i j≤861 ∧
    Packed.check a b i j (completion a b i j)=(.q10,.done (expected a b i j)) :=
  by decide +kernel

theorem decides (a b i j : Bool) :
    Monitor.Decides (column a b i j) (completion a b i j) (expected a b i j) :=
  Packed.checked _ _ _ _ _ (actual a b i j).1 (actual a b i j).2

end Rule30.QueueVeto.Race
