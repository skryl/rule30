import Rule30.CouplerSealResult

/-! Recover the same eight appendants using the same bit count,
omitting one high in a longer returning frame. The extra returned
bits are independent of the mutable queue positions. -/
namespace Rule30.Coupler.Seal
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding bit east
open Queue (launch)
open Queue.Fast (Clock)
open Queue.Flare (Base bit)
open QueueVeto.FuseLine (live pulse First)
open Return (prog)
open Beacon (Fires)
open Current (yard setup encode clock epoch boot offset)
open QueueVeto.FuseLine (path front ribbon)
open Queue.Flare (center phase same)
open Queue.Flare.Mill (slide slideRun)
open Center.Reverse (word short)
open Ruler (frame)
set_option maxHeartbeats 410000
set_option maxRecDepth 6200
set_option Elab.async false
open Queue.Fast (raw)
open Queue.Flare.Focus (rawOrigin power room orderOf)
open Chorus (east led)
open Queue (cost production crossed body limit skip)
open Queue.Fast (shape fetchRaw fetched)
open Queue.Flare.Focus (agedLoaded)
open Queue.Flare.Focus.Path (state elapsed successor reaches)
open Current (reader)

def extract (n : Nat) (w : Word) := w.take (n-1) ++ (w.drop n).take 1

private theorem pick (A B : Word) :
    extract (A.length+4) (A ++ (Track.Shape.bit true ++ B))=A++tail := by
  rw [extract,show A.length+4-1=A.length+3 by omega,
    List.take_append,List.drop_append]
  rw [List.append_assoc]
  rfl

theorem recover (P u : Word) :
    extract (raw (prog P)).length (raw (prog (label P u)))=raw (prog P) := by
  rw [header,header,label,List.flatMap_append,List.flatMap_cons,
    List.append_assoc (P.flatMap Track.Shape.bit)]
  simp only [List.length_append,show tail.length=4 by rfl]
  simp only [List.append_assoc]
  simpa only [List.append_assoc,List.length_append] using
    pick (leader ++ P.flatMap Track.Shape.bit) (u.flatMap Track.Shape.bit ++ tail)

theorem literal (P u : Word) (n : Nat) :
    let c := reader (label P u) u
    extract (shape (prog P)).sum
      (c.table (shape (prog (label P u))).sum (c.row n))=raw (prog P) := by
  dsimp only
  have g := agedLoaded _ (epoch u) (Current.loaded (label P u))
  rw [reader,Clock.rawRead _ g,shape,Queue.Fast.size]
  exact recover P u

end Rule30.Coupler.Seal
