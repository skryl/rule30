import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatGuardScale
import Rule30.TrackSpoolSpindleAxleDialMeterFoldProgram

/-!
A selected eight-phase next-letter mark controls a signed count and
an arbitrary stationary continuation. The full source projection is
on the same orbit, with a layout translation fixed before execution.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard
open Ruler (frame)
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Restart (Past)
open Watch.Four.Rail.Fifo.Compact
open DoubleRelay.Bobbin
open LampStop.Borrow.Toggle hiding Word
set_option maxHeartbeats 1400000
set_option maxRecDepth 5400
set_option Elab.async false

def startTime (P w : Word) := Axle.date P (Pass.depth w) (P.length+1)
def build (P w : Word) (f : Reel.Mask) (j : Nat) (u : ListOf) (m : Nat) (y : Row) :=
  scaled (Meter.origin P w f j) y (startTime P w) u m

def Full (P w : Word) (f : Reel.Mask) (j : Nat) (u : ListOf) (m : Nat) (y : Row) :=
  let r := Pass.depth w
  let a := P.length+1
  let T := startTime P w
  let x := build P w f j u m y
  let z := home x T u.length m
  (∀i,i≤Reel.limit w → Tap.observe P (view z (-Axle.edge P r a)) r (Tap.position w j) w.length i=
    iterateSource CTS.next (Switch.source P w) (Code.elapsed (Switch.source P w) i)) ∧
  Pulse.Blank x (↑(Bank.eastSize P w r a)-bias T u.length m) ∧
  (∀v,y=Contact.program v → ∃i,Past x i) ∧
  frame z (Reel.tick r 0) (Bank.probe P r a 0+6)=Tap.signal w j ∧
  Contact.Landed x y (test u (Tap.signal w j)) (date (epoch T m u.length))

variable {P w : Word} {k m : Nat} {u : ListOf}

theorem complete (g : P[0]?=some true) (h : w.length%2^(k+2)=2^k)
    (f : Reel.Mask) (j : Nat) (s : safe u) (l : 0<m) (y : Row) : Full P w f j u m y := by
  let r := Pass.depth w
  let D := Reel.echo P r f
  let a := Tap.position w j
  obtain ⟨p,o⟩ := Tap.accepted w j
  have t := Bank.selected (D:=D) (w:=w) p o g
  have v := (Axle.exterior (D:=D) (w:=w) a p o g).2
  have q := earlier (Meter.origin P w f j) y (startTime P w) u m
  refine ⟨?_,blank v (by omega),?_,?_,reached t.boot (s _) y l⟩
  · intro i z
    exact ((preserve (D:=D) q).same z).trans (Reel.through P f h z)
  · intro rs eq
    subst y
    exact ⟨_,finiteAt m t.boot (s _) rs⟩
  have l0 : 0≤Bank.probe P (Pass.depth w) D.width 0+6 := by have := t.place;omega
  exact (q.front _ _ l0).trans t.raw

theorem source {α : Type} (a : Track.Alphabet α) (c : Track.Controller α)
    (ne : ∀x b,c.kind x≠.halt → c.output b x≠[]) {v : List α}
    (g : Track.Ready c v) (h : Forecast.Front a c v w)
    (f : Reel.Mask) (x : α) (s : safe u) (l : 0<m) (y : Row) :
    let j := Forecast.address a x
    Full (a.program c) w f j u m y ∧
    (Tap.signal w j=true ↔ (Track.step c v)[0]?=some x) := by
  have t := (Forecast.projection a c ne g h).1
  exact ⟨complete (Herald.starts a c) t f _ s l y,
    (Tap.on _ _).trans (Forecast.nextLetter a c ne g h x)⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard
