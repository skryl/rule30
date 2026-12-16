import Rule30.CopperChordSensor

/-! The common western period supplies one fixed calibration bit. It forces a moving tap at every rank, independently of both the incoming payload and the entire eastern rail. -/
namespace Rule30.Copper.Chord
open DoubleRelay.Bobbin
open MovingReel
open CyclicScan hiding first
open HiddenTile.Ivy.Fifo (Word)
open Carillon (Stream Token)
open Ruler (frame)
open Carillon.Token
open Coda (Same)
open Rotor.Front.Pair.Compass.Queue
open Fast (Clock)
open Flare.Focus.Path (state live)
open Binary (age elapsed)
open Diagonal.Packets.Spatial (Determined)


set_option Elab.async false

open Diagonal.Packets.Spatial (determines cut span)

def ref := start false false (fun _ => false)
def width := 2*pace

theorem determinesWest : Determined ref (-1-↑pace) width := by
  have h := install.station program (initial false false) (fun _ => false)
  have a := (h.each cycle).1
  rw [Nat.zero_add,show supply program cycle=supply program 0 from cyclic.same] at a
  refine determines (s:=0) (t:=pace) (d:=pace) (by decide) (by omega) ?_
  intro i l
  rw [Diagonal.Packets.Ground.right,Diagonal.Packets.Ground.right,Int.natCast_zero,Int.add_zero,run]
  exact (a _ (by omega)).trans (h.1 _ (by omega)).symm

theorem west (b c : Bool) (e : Row) (i : Int) (z : i<0) :
    start b c e i=ref i :=
  ((install.station program (initial b c) e).1 i z).trans
    ((install.station program (initial false false) (fun _ => false)).1 i z).symm

end Rule30.Copper.Chord
