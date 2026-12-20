import Rule30.TrackSpoolSpindleAxleDialMeterFoldWheelPins
import Rule30.TrackSpoolSpindleAxleDialMeterProgram

/-!
Both forms of the timing-only transfer can use the selected
next-letter bit of the concrete eight-phase computation. Each
construction has a period-two west and a blank east.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold
open Ruler (frame)
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Restart (Past)
open Watch.Four.Rail.Fifo.Compact
open DoubleRelay.Bobbin
set_option maxHeartbeats 1400000
set_option maxRecDepth 6800
set_option Elab.async false

inductive End where
  | second (later : ListOf)
  | inverter

def machine (x : Row) (T : Nat) (u : ListOf) : End → Row
  | .second v => Drive.pipeline x T u (plan v)
  | .inverter => Drive.Wheel.machine x T u
def live (x : Row) (T : Nat) (u : ListOf) (b : Bool) : End → Prop
  | .second v => Drive.Both x T u v b
  | .inverter => Drive.Wheel.Runs x T u b
def safe (u : ListOf) := ∀b,0≤count u b
def build (P w : Word) (f : Reel.Mask) (j : Nat) (u : ListOf) (d : End) :=
  machine (origin P w f j) (date P (Pass.depth w) (P.length+1)) u d

def Full (P w : Word) (f : Reel.Mask) (j : Nat) (u : ListOf) (d : End) :=
  let r := Pass.depth w
  let m := P.length+1
  let T := date P r m
  let x := build P w f j u d
  let y := view x (-edge P r m)
  (∀i,i≤Reel.limit w → Tap.observe P y r (Tap.position w j) w.length i=
    iterateSource CTS.next (Switch.source P w) (Code.elapsed (Switch.source P w) i)) ∧
  Pulse.Blank x (Bank.eastSize P w r m) ∧ (∃a,Past x a) ∧
  frame x (Reel.tick r 0) (Bank.probe P r m 0+6)=Tap.signal w j ∧
  live x T u (Tap.signal w j) d

variable {P w : Word} {k : Nat} {u : ListOf}

theorem east (x : Row) (T : Nat) (u : ListOf) (d : End) : Agree (machine x T u d) x 0 := by
  intro i l
  have a := (ordered T 0).2.2.2
  have g : port T<0 := (Bank.distances T 0).2.2
  cases d with
  | second v =>
    dsimp only [machine,Drive.pipeline]
    rw [Drive.board,if_neg (by unfold Drive.site;omega),mount,if_neg (by omega)]
  | inverter =>
    rw [machine,Drive.Wheel.machine,Drive.Wheel.mount,Drive.board,
      if_neg (by unfold Drive.site;omega),Drive.Wheel.input,mount,if_neg (by omega)]

theorem transfer {x : Row} {T L : Nat} {b : Bool} (h : Bank.Boot x T L b)
    (s : safe u) (d : End) :
    (∃a,Past (machine x T u d) a) ∧ live (machine x T u d) T u b d := by
  cases d with
  | second v =>
    have a := Drive.both h (s b) v
    exact ⟨⟨_,a.1.1⟩,a⟩
  | inverter =>
    have a := (Drive.across h 64 u (s b)).1
    let j := Drive.site T 64 u.length
    have f : Past (Drive.Wheel.stock j) (j-168) := fun _ l=>if_pos l
    exact ⟨⟨_,Drive.background (T:=Drive.epoch T 64 u.length) (j:=j)
      f (by omega) (by omega) _⟩,Drive.Wheel.execute h (s b)⟩

theorem complete (g : P[0]?=some true) (h : w.length%2^(k+2)=2^k)
    (f : Reel.Mask) (j : Nat) (s : safe u) (d : End) : Full P w f j u d := by
  let r := Pass.depth w
  let D := Reel.echo P r f
  let a := Tap.position w j
  obtain ⟨l,o⟩ := Tap.accepted w j
  have t := Bank.selected (D:=D) (w:=w) l o g
  have v := (exterior (D:=D) (w:=w) a l o g).2
  have q : Agree (build P w f j u d) (origin P w f j) 0 := east _ _ _ _
  obtain ⟨y,b⟩ := transfer t.boot s d
  refine ⟨?_,?_,y,?_,b⟩
  · intro i z
    exact ((preserve (D:=D) q).same z).trans (Reel.through P f h z)
  · intro i z
    exact (q i (by omega)).trans (v i z)
  have l0 : 0≤Bank.probe P (Pass.depth w) D.width 0+6 := by have := t.place;omega
  exact (q.front _ _ l0).trans t.raw

theorem source {α : Type} (a : Track.Alphabet α) (c : Track.Controller α)
    (ne : ∀x b,c.kind x≠.halt → c.output b x≠[]) {v : List α}
    (g : Track.Ready c v) (h : Forecast.Front a c v w)
    (f : Reel.Mask) (x : α) (s : safe u) (d : End) :
    let j := Forecast.address a x
    Full (a.program c) w f j u d ∧ (Tap.signal w j=true ↔ (Track.step c v)[0]?=some x) := by
  have t := (Forecast.projection a c ne g h).1
  exact ⟨complete (Herald.starts a c) t f _ s d,
    (Tap.on _ _).trans (Forecast.nextLetter a c ne g h x)⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold
