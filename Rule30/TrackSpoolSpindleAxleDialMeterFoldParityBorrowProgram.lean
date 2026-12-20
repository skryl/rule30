import Rule30.TrackSpoolSpindleAxleDialMeterFoldParityBorrowBoard
import Rule30.TrackSpoolSpindleAxleDialMeterFoldProgram

/-!
The actual next-letter mark can steer the signed instructions whose
delay arms a mod-four decrement with causal storage and reread.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Parity.Borrow
open Ruler (frame)
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Restart (Past)
open Watch.Four.Rail.Fifo.Compact
open DoubleRelay.Bobbin
set_option maxHeartbeats 1400000
set_option maxRecDepth 6800
set_option Elab.async false

def build (P w : Word) (f : Reel.Mask) (j : Nat) (u : ListOf) :=
  machine (Meter.origin P w f j) (Axle.date P (Pass.depth w) (P.length+1)) u

def Full (P w : Word) (f : Reel.Mask) (j : Nat) (u : ListOf) :=
  let r := Pass.depth w
  let m := P.length+1
  let T := Axle.date P r m
  let x := build P w f j u
  let y := view x (-edge P r m)
  (∀i,i≤Reel.limit w → Tap.observe P y r (Tap.position w j) w.length i=
    iterateSource CTS.next (Switch.source P w) (Code.elapsed (Switch.source P w) i)) ∧
  Pulse.Blank x (Bank.eastSize P w r m) ∧ (∃a,Past x a) ∧
  frame x (Reel.tick r 0) (Bank.probe P r m 0+6)=Tap.signal w j ∧
  Runs x T u (Tap.signal w j)

variable {P w : Word} {k : Nat} {u : ListOf}

theorem complete (g : P[0]?=some true) (h : w.length%2^(k+2)=2^k)
    (f : Reel.Mask) (j : Nat) (s : safe u) : Full P w f j u := by
  let r := Pass.depth w
  let D := Reel.echo P r f
  let a := Tap.position w j
  obtain ⟨l,o⟩ := Tap.accepted w j
  have t := Bank.selected (D:=D) (w:=w) l o g
  have v := (Axle.exterior (D:=D) (w:=w) a l o g).2
  have q : Agree (build P w f j u) (Meter.origin P w f j) 0 := east _ _ _
  have b := run t.boot (s _)
  refine ⟨?_,?_,⟨_,b.2.2⟩,?_,b⟩
  · intro i z
    exact ((preserve (D:=D) q).same z).trans (Reel.through P f h z)
  · intro i z
    exact (q i (by omega)).trans (v i z)
  have l0 : 0≤Bank.probe P (Pass.depth w) D.width 0+6 := by have := t.place;omega
  exact (q.front _ _ l0).trans t.raw

theorem source {α : Type} (a : Track.Alphabet α) (c : Track.Controller α)
    (ne : ∀x b,c.kind x≠.halt → c.output b x≠[]) {v : List α}
    (g : Track.Ready c v) (h : Forecast.Front a c v w)
    (f : Reel.Mask) (x : α) (s : safe u) :
    let j := Forecast.address a x
    Full (a.program c) w f j u ∧ (Tap.signal w j=true ↔ (Track.step c v)[0]?=some x) := by
  have t := (Forecast.projection a c ne g h).1
  exact ⟨complete (Herald.starts a c) t f _ s,
    (Tap.on _ _).trans (Forecast.nextLetter a c ne g h x)⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Parity.Borrow
