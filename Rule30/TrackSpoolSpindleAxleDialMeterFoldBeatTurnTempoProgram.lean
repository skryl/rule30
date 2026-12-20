import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnTempoVerdict
import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnImpact

/-!
The same execution gives both the bounded cyclic-tag projection
and the causally active next-letter mark. The operation selecting
the first affected visit sees only the dimensions of the tape.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Tempo
open Ruler (frame)
open HiddenTile.Ivy.Fifo (Word)
open Watch.Four.Rail.Fifo.Compact
open DoubleRelay.Bobbin
open Guard (startTime sense)
set_option maxHeartbeats 1900000
set_option maxRecDepth 5900
set_option Elab.async false

def atPoll (P m : Word) := Stock.polls (startTime P m) sense.length
def build (P m : Word) (f : Reel.Mask) (j : Nat) (x y a : Bool) :=
  coupled (Meter.origin P m f j) (startTime P m) sense (choose (atPoll P m) x y a)
def spot (P m : Word) := probe (startTime P m) sense.length (Guard.age m)
  (Bank.probe P (Pass.depth m) (P.length+1) 0)

def Ready (P m : Word) (f : Reel.Mask) (j : Nat) (x y a : Bool) :=
  let k := atPoll P m
  let z := build P m f j x y a
  let u := choose k x y a
  Link z (Meter.origin P m f j) (Stock.extent P m) (startTime P m) sense (Tap.signal m j) u ∧
  Impact z k (Guard.age m) (spot P m) u (Tap.signal m j)

def Full (P m : Word) (f : Reel.Mask) (j : Nat) (x y a : Bool) :=
  let r := Pass.depth m
  let l := P.length+1
  let z := restore (build P m f j x y a) (startTime P m) sense.length
  Ready P m f j x y a ∧
  (∀i,i≤Reel.limit m → Tap.observe P (view z (-Axle.edge P r l)) r (Tap.position m j) m.length i=
    iterateSource CTS.next (Switch.source P m) (Code.elapsed (Switch.source P m) i)) ∧
  frame z (Reel.tick r 0) (Bank.probe P r l 0+6)=Tap.signal m j

variable {P m : Word} {k : Nat}

theorem free (P m : Word) (f : Reel.Mask) (j : Nat) (x y a : Bool) :
    let z := build P m f j x y a
    z 6=a ∧ z 7=y ∧ z 8=x ∧
    ∀x' y' a' i,i≠6 → i≠7 → i≠8 → z i=build P m f j x' y' a' i :=
  literal _ _ _ _ _

theorem prepare (g : P[0]?=some true) (m : Word) (f : Reel.Mask) (j : Nat)
    (x y a : Bool) : Ready P m f j x y a := by
  let D := Reel.echo P (Pass.depth m) f
  obtain ⟨q,o⟩ := Tap.accepted m j
  have t := Bank.selected (D:=D) (w:=m) q o g
  have v := (Axle.exterior (D:=D) (w:=m) (Tap.position m j) q o g).2
  exact ⟨linked v (by omega) t.boot (Guard.logic.1 _) _,impact t v (by omega) x y a⟩

theorem complete (g : P[0]?=some true) (h : m.length%2^(k+2)=2^k)
    (f : Reel.Mask) (j : Nat) (x y a : Bool) : Full P m f j x y a := by
  let D := Reel.echo P (Pass.depth m) f
  obtain ⟨q,o⟩ := Tap.accepted m j
  have t := Bank.selected (D:=D) (w:=m) q o g
  have r := prepare g m f j x y a
  have f0 := Link.keeps r.1
  refine ⟨r,?_,?_⟩
  · intro i z
    exact ((Meter.preserve (D:=D) f0).same z).trans (Reel.through P f h z)
  have l0 : 0≤Bank.probe P (Pass.depth m) D.width 0+6 := by have := t.place;omega
  exact (f0.front _ _ l0).trans t.raw

theorem source {α : Type} (a : Track.Alphabet α) (c : Track.Controller α)
    (ne : ∀x b,c.kind x≠.halt → c.output b x≠[]) {v : List α}
    (g : Track.Ready c v) (h : Forecast.Front a c v m)
    (f : Reel.Mask) (d : α) (x y l : Bool) :
    let j := Forecast.address a d
    Full (a.program c) m f j x y l ∧
    (Tap.signal m j=true ↔ (Track.step c v)[0]?=some d) := by
  have t := (Forecast.projection a c ne g h).1
  exact ⟨complete (Herald.starts a c) t f _ x y l,
    (Tap.on _ _).trans (Forecast.nextLetter a c ne g h d)⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Tempo
