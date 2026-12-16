import Rule30.QueueVetoRaceModified

/-! Permanent rejection is essential here. The naked accepting
word really does occur later on each of the three live runs. -/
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

def bare (x : Row) (u : Nat) := ∀k : Fin 11,
  run x (u+k.val) 17=decide (k.val=3 ∨ k.val=7)

def later (a b : Bool) : Nat := if a then (if b then 1309 else 2182) else 1747

namespace Packed

def sample (a b : Bool) (t : Nat) :=
  (Ray.walk (seed a b 16) t).testBit (2291-t)

theorem direct (a b : Bool) (t : Nat) (l : t≤2291) :
    run (row a b) t 17=sample a b t := by
  have g := (packed a b 16).run t (2291-t)
  rwa [Ruler.frame,show (14:Int)-143*↑(16:Nat)+↑(2291-t:Nat)+↑t=17 by omega] at g

theorem aliases : ∀a b,answer a b=false →
    completion a b false false<later a b ∧ later a b≤2182 ∧
    ∀k : Fin 11,sample a b (later a b+k.val)=decide (k.val=3 ∨ k.val=7) :=
  by decide +kernel

end Packed

theorem aliasPresent (a b : Bool) (h : answer a b=false) :
    completion a b false false<later a b ∧ bare (row a b) (later a b) := by
  obtain ⟨u,v,w⟩ := Packed.aliases a b h
  refine ⟨u,?_⟩
  intro k
  rw [Packed.direct _ _ _ (by omega)]
  exact w k

end Rule30.QueueVeto.Race
