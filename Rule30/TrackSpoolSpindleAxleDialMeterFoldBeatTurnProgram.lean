import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnSigned
import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatGuardProgram

/-!
The eight-phase tape and moving gate run concurrently. In the
source chart the only additional wait is one initial Rule 30 tick.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Stock
open Ruler (frame)
open HiddenTile.Ivy.Fifo (Word)
open Watch.Four.Rail.Fifo.Compact
open DoubleRelay.Bobbin
open Guard (startTime)
set_option maxHeartbeats 1600000
set_option maxRecDepth 5600
set_option Elab.async false

def extent (P m : Word) : Int := Bank.eastSize P m (Pass.depth m) (P.length+1)
def build (P m : Word) (f : Reel.Mask) (j : Nat) (u : ListOf) (w : Row) (x y : Bool) :=
  coupled (Meter.origin P m f j) w (extent P m) (startTime P m) u x y

def Running (P m : Word) (f : Reel.Mask) (j : Nat) (u : ListOf) (w : Row) (x y : Bool) :=
  Link (build P m f j u w x y) (Meter.origin P m f j) w (extent P m) (startTime P m)
    u (Tap.signal m j) x y

def Full (P m : Word) (f : Reel.Mask) (j : Nat) (u : ListOf) (w : Row) (x y : Bool) :=
  let r := Pass.depth m
  let a := P.length+1
  let z := copy (build P m f j u w x y) (startTime P m) u.length
  Running P m f j u w x y ∧
  (∀i,i≤Reel.limit m → Tap.observe P (view z (-Axle.edge P r a)) r (Tap.position m j) m.length i=
    iterateSource CTS.next (Switch.source P m) (Code.elapsed (Switch.source P m) i)) ∧
  frame z (Reel.tick r 0) (Bank.probe P r a 0+6)=Tap.signal m j

variable {P m : Word} {k : Nat} {u : ListOf}

theorem prepare (g : P[0]?=some true) (m : Word) (f : Reel.Mask) (j : Nat)
    (s : safe u) (w : Row) (x y : Bool) : Running P m f j u w x y := by
  let D := Reel.echo P (Pass.depth m) f
  let a := Tap.position m j
  obtain ⟨p,o⟩ := Tap.accepted m j
  have t := Bank.selected (D:=D) (w:=m) p o g
  have v := (Axle.exterior (D:=D) (w:=m) a p o g).2
  exact linked v (by omega) t.boot (s _) w x y

theorem complete (g : P[0]?=some true) (h : m.length%2^(k+2)=2^k)
    (f : Reel.Mask) (j : Nat) (s : safe u) (w : Row) (x y : Bool) : Full P m f j u w x y := by
  let D := Reel.echo P (Pass.depth m) f
  obtain ⟨p,o⟩ := Tap.accepted m j
  have t := Bank.selected (D:=D) (w:=m) p o g
  have r := prepare g m f j s w x y
  have q := Link.keeps r
  refine ⟨r,?_,?_⟩
  · intro i z
    exact ((Meter.preserve (D:=D) q).same z).trans (Reel.through P f h z)
  have l0 : 0≤Bank.probe P (Pass.depth m) D.width 0+6 := by have := t.place;omega
  exact (q.front _ _ l0).trans t.raw

theorem source {α : Type} (a : Track.Alphabet α) (c : Track.Controller α)
    (ne : ∀x b,c.kind x≠.halt → c.output b x≠[]) {v : List α}
    (g : Track.Ready c v) (h : Forecast.Front a c v m)
    (f : Reel.Mask) (d : α) (s : safe u) (w : Row) (x y : Bool) :
    let j := Forecast.address a d
    Full (a.program c) m f j u w x y ∧
    (Tap.signal m j=true ↔ (Track.step c v)[0]?=some d) := by
  have t := (Forecast.projection a c ne g h).1
  exact ⟨complete (Herald.starts a c) t f _ s w x y,
    (Tap.on _ _).trans (Forecast.nextLetter a c ne g h d)⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Stock
