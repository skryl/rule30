import Rule30.CopperGuardChimePosition
import Rule30.CompassQueueFlareEncoding
/-!
One fixed period-143 left wall and a blank right tail suffice, even
when both the installed age and the reference depend on the input.
-/
namespace Rule30.Copper.GuardChime
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age body)
open Queue.Flare (Base gate terminal Socket same inspect)
open Queue.Flare.Mill (slide slideRun)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false

open Queue.Flare (edge edge_read)

structure Setup where
  prog : Program
  actual : Nat
  reference : Nat

namespace Setup
variable (d : Setup)

def row := install d.prog d.actual d.reference
def east : Int := ↑(distance d.prog d.reference)+15+↑(raw d.prog).length
def west : Int := ↑(distance d.prog d.reference)-247-40*↑(distance d.prog d.actual)
def patch := List.ofFn fun i : Fin (d.east+1-d.west).toNat => d.row (d.west+↑i.val)

theorem lower (i : Int) (l : i<d.west) : d.row i=edge.read (d.west-i-1).toNat := by
  rw [edge_read]
  have z := window d.prog d.actual d.reference 0 i
  rw [run,Nat.add_zero] at z
  rw [row,z,(base d.prog).below _ _ (by unfold west at l;omega)]
  exact same (by unfold west at *;omega)

theorem higher (i : Int) (l : d.east<i) : d.row i=false := by
  let k := i+(-↑(distance d.prog d.reference))
  have u : 15+↑(raw d.prog).length<k := by unfold k;unfold east at l;omega
  change (baseClock d.prog).row _ k=false
  rw [Clock.fixed _ _ _ (by change 15≤k;omega)]
  change stock d.prog k=false
  rw [top d.prog k (by omega),slide]
  exact HeadSplit.above _ _ _ (by omega)

end Setup

def encode (f : Word → Setup) : Encoding where
  left := edge
  right := Watched.code.right
  start w := (f w).west
  data w := (f w).patch

theorem encoded (f : Word → Setup) (w : Word) : (encode f).row w=(f w).row := by
  funext i
  rw [Encoding.row]
  dsimp only [encode]
  split
  · exact ((f w).lower i (by assumption)).symm
  split
  · simp only [Setup.patch,List.get_eq_getElem,List.getElem_ofFn,
      show (f w).west+↑(i-(f w).west).toNat=i by omega]
  rename_i a
  simp only [Setup.patch,List.length_ofFn] at a
  rw [(f w).higher i (by omega)]
  simp [Watched.code,Period.read]

end Rule30.Copper.GuardChime
