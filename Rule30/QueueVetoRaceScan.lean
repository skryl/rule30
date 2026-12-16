import Rule30.QueueVetoRaceSeed

/-! Compute the detector itself in the same packed evolution as the
ordinary orbit. The finite check ends only after an absorbing state. -/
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
open Watched.Control.Motion.Vault (Ray.hop)
open Monitor (State)

namespace Packed

abbrev Pair := Nat × State

def nextPair (ch : Changes) (t : Nat) (p : Pair) : Pair :=
  (Ray.hop (alter 844 p.1 (ch t)),Monitor.next p.2 (p.1.testBit (861-t)))

def segment (ch : Changes) (p : Pair) (t : Nat) : Nat → Pair
  | 0 => p
  | n+1 => segment ch (nextPair ch t p) (t+1) n

def pair (a b i j : Bool) (t : Nat) : Pair :=
  (lane 844 (seed a b 6) (pulses a i j) t,Monitor.read (column a b i j) t)

variable (a b i j : Bool)

theorem advance (t : Nat) (l : t≤861) :
    nextPair (pulses a i j) t (pair a b i j t)=pair a b i j (t+1) := by
  have h := atTime a b i j t (861-t)
  rw [show (t:Int)-↑(844:Nat)+↑(861-t:Nat)=17 by omega] at h
  rw [nextPair,pair,pair,Monitor.read,lane,column,h]

theorem transfer (t n : Nat) (l : t+n≤861) :
    segment (pulses a i j) (pair a b i j t) t n=pair a b i j (t+n) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [segment,advance a b i j t (by omega),ih _ (by omega)]
    congr 1
    omega

def check (a b i j : Bool) (t : Nat) :=
  let c := pulses a i j
  let p := segment c (seed a b 6,.q0) 0 t
  (p.2,(nextPair c t p).2)

theorem checked (t : Nat) (l : t≤861)
    (e : check a b i j t=(.q10,.done (expected a b i j))) :
    Monitor.Decides (column a b i j) t (expected a b i j) := by
  change let c := pulses a i j
         let p := segment c (pair a b i j 0) 0 t
         (p.2,(nextPair c t p).2)=(.q10,.done (expected a b i j)) at e
  dsimp only at e
  rw [transfer a b i j _ _ (by omega),Nat.zero_add,advance _ _ _ _ _ l] at e
  exact Prod.mk.inj e

end Packed

end Rule30.QueueVeto.Race
