import Rule30.TrackSpoolSpindleAxleDialMeterCycleSerial
import Rule30.TrackSpoolSpindleAxleDialMeterProgram

/-!
Drive the serial tests and recurrent state with an actual letter
indicator of the eight-phase program. The source still establishes
one complete projected command, not iteration of that projection.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Cycle
open Ruler (frame)
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Restart (Past)
open Watch.Four.Rail.Fifo.Compact
open DoubleRelay.Bobbin
open Zero (Script)
set_option maxHeartbeats 1400000
set_option maxRecDepth 6600
set_option Elab.async false

def Safe (s : Script) (u : ListOf) :=
  ∀b,Zero.Valid s b ∧ 0≤count u (Zero.output s b)
def build (P w : Word) (f : Reel.Mask) (j : Nat)
    (s : Script) (u : ListOf) (e : Bool) (p : Pair) :=
  program (origin P w f j) (date P (Pass.depth w) (P.length+1)) s u e p
def Live (x : Row) (T : Nat) (b : Bool) (s : Script) (u : ListOf) (e : Bool) (p : Pair) :=
  let c := Zero.output s b
  (∀q r : Script,s=q++r →
    Zero.Ready (frame x (Zero.start T+Zero.delay q))
      (Zero.done (Zero.entry T) q) (Zero.output q b)) ∧
  Visit (frame x (timeAt T s u.length)) (gateAt T s u.length) (value u c)
    e p (count u c).toNat
def Physical (P w : Word) (f : Reel.Mask) (j : Nat)
    (s : Script) (u : ListOf) (e : Bool) (p : Pair) :=
  let r := Pass.depth w
  let m := P.length+1
  let T := date P r m
  let x := build P w f j s u e p
  Pulse.Blank x (Bank.eastSize P w r m) ∧ Past x (bound T s u.length) ∧
    frame x (Reel.tick r 0) (Bank.probe P r m 0+6)=Tap.signal w j ∧
    Live x T (Tap.signal w j) s u e p
def Full (P w : Word) (f : Reel.Mask) (j : Nat)
    (s : Script) (u : ListOf) (e : Bool) (p : Pair) :=
  let r := Pass.depth w
  let y := view (build P w f j s u e p) (-edge P r (P.length+1))
  (∀i,i≤Reel.limit w → Tap.observe P y r (Tap.position w j) w.length i=
    iterateSource CTS.next (Switch.source P w) (Code.elapsed (Switch.source P w) i)) ∧
    Physical P w f j s u e p

variable {s : Script} {u : ListOf} {P w : Word} {k : Nat}

theorem validPrefix {q r : Script} {b : Bool} (h : Zero.Valid (q++r) b) : Zero.Valid q b := by
  induction q generalizing b with
  | nil => trivial
  | cons a q ih => exact ⟨h.1,ih h.2⟩

theorem live {x : Row} {T L : Nat} {b : Bool}
    (h : Bank.Boot x T L b) (z : Safe s u) (e : Bool) (p : Pair) :
    Live (program x T s u e p) T b s u e p := by
  refine ⟨?_,serial h s u e p (z b).1 (z b).2⟩
  intro q r a
  subst s
  rw [Ruler.add]
  exact ((Zero.initialized h (q++r) (tail (head T (q++r)) u e p)).scan
    (validPrefix (z b).1)).1

theorem physical (g : P[0]?=some true) (w : Word) (f : Reel.Mask)
    (j : Nat) (z : Safe s u) (e : Bool) (p : Pair) : Physical P w f j s u e p := by
  let r := Pass.depth w
  let D := Reel.echo P r f
  let a := Tap.position w j
  let T := date P r D.width
  obtain ⟨l,o⟩ := Tap.accepted w j
  have h := Bank.selected (D:=D) (w:=w) l o g
  have v := (exterior (D:=D) (w:=w) a l o g).2
  have q : Agree (build P w f j s u e p) (origin P w f j) 0 := east _ _ _ _ _ _
  have al := (across h.boot [] (by rw [count];omega)).1
  have d : 2∣Meter.base T 0 := by
    change 12∣epoch T 0 at al
    unfold epoch elapsed at al
    unfold Meter.base
    omega
  refine ⟨?_,left _ _ _ _ _ _ d,?_,live h.boot z e p⟩
  · intro i t
    exact (q i (by omega)).trans (v i t)
  have b : 0≤Bank.probe P (Pass.depth w) D.width 0+6 := by have := h.place;omega
  exact (q.front _ _ b).trans h.raw

theorem complete (g : P[0]?=some true) (h : w.length%2^(k+2)=2^k)
    (f : Reel.Mask) (j : Nat) (z : Safe s u) (e : Bool) (p : Pair) :
    Full P w f j s u e p := by
  refine ⟨?_,physical g w f j z e p⟩
  intro i l
  have a : Agree (build P w f j s u e p) (origin P w f j) 0 := east _ _ _ _ _ _
  exact ((preserve (D:=Reel.echo P (Pass.depth w) f) a).same l).trans (Reel.through P f h l)

theorem source {α : Type} (a : Track.Alphabet α) (c : Track.Controller α)
    (ne : ∀x b,c.kind x≠.halt → c.output b x≠[]) {v : List α}
    (g : Track.Ready c v) (h : Forecast.Front a c v w)
    (f : Reel.Mask) (x : α) (z : Safe s u) (e : Bool) (p : Pair) :
    let j := Forecast.address a x
    Full (a.program c) w f j s u e p ∧ (Tap.signal w j=true ↔ (Track.step c v)[0]?=some x) := by
  have d := (Forecast.projection a c ne g h).1
  exact ⟨complete (Herald.starts a c) d f _ z e p,
    (Tap.on _ _).trans (Forecast.nextLetter a c ne g h x)⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Cycle
