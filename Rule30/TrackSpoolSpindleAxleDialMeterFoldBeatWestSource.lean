import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestWire

/-!
A next-letter mark of the fixed eight-rule source initializes the
physical accumulator of a western sequence of arbitrary two-input
gates. Both periodic exteriors and the exact source projection are
certified on this same initial row.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
open Ruler (frame)
open HiddenTile.Ivy.Fifo (Word)
open Watch.Four.Rail.Fifo.Compact
open DoubleRelay.Bobbin
open Rule30.Transit.West
set_option maxHeartbeats 2200000
set_option maxRecDepth 4900
set_option Elab.async false

def build (P w : Word) (f : Reel.Mask) (j : Nat) (u : ListOf) (m : Nat) (v : Script) :=
  join (Meter.origin P w f j) (Guard.startTime P w) m u v
def Full (P w : Word) (f : Reel.Mask) (j : Nat) (u : ListOf) (m : Nat) (v : Script) :=
  let r := Pass.depth w
  let a := P.length+1
  let T := Guard.startTime P w
  let x := build P w f j u m v
  let z := home x T m u.length
  let n := date T m u.length
  (∀i,i≤Reel.limit w → Tap.observe P (view z (-Axle.edge P r a)) r (Tap.position w j) w.length i=
    iterateSource CTS.next (Switch.source P w) (Code.elapsed (Switch.source P w) i)) ∧
  Pulse.Blank x (↑(Bank.eastSize P w r a)-shift T m u.length) ∧
  (∀i,i≤ -(↑(Gates.width n v):Int) → x i=Carrier.background i) ∧
  frame z (Reel.tick r 0) (Bank.probe P r a 0+6)=Tap.signal w j ∧
  Loaded x n v (Guard.test u (Tap.signal w j))

variable {P w : Word} {k m : Nat} {u : ListOf}

theorem complete (g : P[0]?=some true) (h : w.length%2^(k+2)=2^k)
    (f : Reel.Mask) (j : Nat) (s : safe u) (l : 0<m) (v : Script) : Full P w f j u m v := by
  let r := Pass.depth w
  let D := Reel.echo P r f
  let a := Tap.position w j
  obtain ⟨p,o⟩ := Tap.accepted w j
  have t := Bank.selected (D:=D) (w:=w) p o g
  have e := (Axle.exterior (D:=D) (w:=w) a p o g).2
  have q := eastern (Meter.origin P w f j) (Guard.startTime P w) m u v
  have r0 := feed t.boot (s _) l v
  refine ⟨?_,blank e (by omega) _ _,r0.tail,?_,r0⟩
  · intro i z
    exact ((preserve (D:=D) q).same z).trans (Reel.through P f h z)
  have l0 : 0≤Bank.probe P (Pass.depth w) D.width 0+6 := by have := t.place;omega
  exact (q.front _ _ l0).trans t.raw

theorem source {α : Type} (a : Track.Alphabet α) (c : Track.Controller α)
    (ne : ∀x b,c.kind x≠.halt → c.output b x≠[]) {z : List α}
    (g : Track.Ready c z) (h : Forecast.Front a c z w)
    (f : Reel.Mask) (x : α) (s : safe u) (l : 0<m) (v : Script) :
    let j := Forecast.address a x
    Full (a.program c) w f j u m v ∧
    (Tap.signal w j=true ↔ (Track.step c z)[0]?=some x) := by
  have t := (Forecast.projection a c ne g h).1
  exact ⟨complete (Herald.starts a c) t f _ s l v,
    (Tap.on _ _).trans (Forecast.nextLetter a c ne g h x)⟩

namespace Fixed

def board (x k : Nat) (u : ListOf) (m : Nat) (v : Script) :=
  build Track.Fixed.P (Tap.Fixed.word x k) Tap.Fixed.mask Tap.Fixed.pin u m v
def contact (x k : Nat) (u : ListOf) (m : Nat) :=
  date (Guard.startTime Track.Fixed.P (Tap.Fixed.word x k)) m u.length

theorem first (x : Nat) (s : safe u) (l : 0<m) (v : Script) :
    Full Track.Fixed.P (Forecast.word x) Tap.Fixed.mask Tap.Fixed.pin u m v ∧
      (Tap.Fixed.stepBit x 0=true ↔
        (Track.step Forecast.control (Forecast.initial x))[0]?=some Forecast.finalLetter) := by
  let z := Track.Fixed.start x
  have a := Weave.Counter.Small.present z
  have g := (Weave.Counter.Small.correct Universal.program z).1 0 a
  have f := Forecast.load Forecast.alphabet Forecast.control a
  have t := source Forecast.alphabet Forecast.control (Weave.Counter.Small.nonempty _)
    g f Tap.Fixed.mask Forecast.finalLetter s l v
  dsimp only at t
  rw [show Forecast.address Forecast.alphabet Forecast.finalLetter=Tap.Fixed.pin
    from Forecast.position] at t
  exact t

theorem prepare (w : Word) (f : Reel.Mask) (j : Nat) (g : P[0]?=some true)
    (s : safe u) (l : 0<m) (v : Script) :
    Loaded (build P w f j u m v) (date (Guard.startTime P w) m u.length)
      v (Guard.test u (Tap.signal w j)) := by
  let D := Reel.echo P (Pass.depth w) f
  obtain ⟨a,b⟩ := Tap.accepted w j
  have q := Bank.selected (D:=D) (w:=w) a b g
  exact feed q.boot (s _) l v

theorem snapshot (x k : Nat) (s : safe u) (l : 0<m) (v : Script) :
    Loaded (board x k u m v) (contact x k u m) v (Guard.test u (Tap.Fixed.stepBit x k)) :=
  prepare (Tap.Fixed.word x k) Tap.Fixed.mask Tap.Fixed.pin
    (Herald.starts Forecast.alphabet Forecast.control) s l v

end Fixed
end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
