import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatDualTape
import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatGuardFixed

/-!
The moving countdown visits and a stationary control input can come
from the same generated eight-phase mark. The translation places
the fixed detector without changing any of the earlier projections.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Dual
open Ruler (frame)
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Restart (Past)
open Watch.Four.Rail.Fifo.Compact
open DoubleRelay.Bobbin
open LampStop.Borrow.Toggle hiding Word
set_option maxHeartbeats 1400000
set_option maxRecDepth 5400
set_option Elab.async false

open Guard (nominal startTime)

variable {x y : Row} {T L : Nat} {w : ListOf} {b : Bool}

theorem finiteAt (h : Bank.Boot x T L b) (d : 0≤count w b) (v : List Write.Op) :
    Past (scaled x (Contact.program v) T w)
      (-995-1152*↑v.length-4*↑(nominal (epoch T 128 w.length))) := by
  have q : span 128 w.length%2=0 := by unfold span;omega
  have a : site T 128 w.length%2=0 := by
    unfold site register Bank.register Bank.start Bank.port;omega
  have u := westOf (x:=Meter.mount x T (cap (chain 128 w))) (across h 128 w d).1 a
    (Contact.finite_west v) (by omega)
  rw [show -411-1152*↑v.length-584=(-995:Int)-1152*↑v.length by omega] at u
  exact u

theorem earlier (x y : Row) (T : Nat) (w : ListOf) :
    Agree (home (scaled x y T w) T w.length) x 0 := by
  intro i l
  have a := (ordered T 0).2.2.2
  have g : Dial.port T<0 := (Bank.distances T 0).2.2
  change entry (Meter.mount x T (cap (chain 128 w))) y _ _ (-bias T w.length+i)=x i
  rw [eastOf _ _ _ _ _ (by unfold bias site;omega),←bias,Int.add_neg_cancel_left,
    Meter.mount,if_neg (by omega)]

theorem blank {i : Int} (g : Pulse.Blank x i) (u : 0≤i) :
    Pulse.Blank (scaled x y T w) (i-bias T w.length) := by
  intro j l
  have e := earlier x y T w (j+bias T w.length) (by omega)
  rw [home,view,show -(bias T w.length)+(j+bias T w.length)=j by omega] at e
  exact e.trans (g _ (by omega))

def build (P w : Word) (f : Reel.Mask) (j : Nat) (u : ListOf) (y : Row) :=
  scaled (Meter.origin P w f j) y (startTime P w) u

def Full (P w : Word) (f : Reel.Mask) (j : Nat) (u : ListOf) (y : Row) :=
  let r := Pass.depth w
  let a := P.length+1
  let T := startTime P w
  let x := build P w f j u y
  let z := home x T u.length
  (∀i,i≤Reel.limit w → Tap.observe P (view z (-Axle.edge P r a)) r (Tap.position w j) w.length i=
    iterateSource CTS.next (Switch.source P w) (Code.elapsed (Switch.source P w) i)) ∧
  Pulse.Blank x (↑(Bank.eastSize P w r a)-bias T u.length) ∧
  (∀v,y=Contact.program v → ∃i,Past x i) ∧
  frame z (Reel.tick r 0) (Bank.probe P r a 0+6)=Tap.signal w j ∧
  Journey x y (epoch T 128 u.length) (count u (Tap.signal w j)).toNat (Meter.value u (Tap.signal w j))

variable {P w : Word} {k : Nat} {u : ListOf}

theorem complete (g : P[0]?=some true) (h : w.length%2^(k+2)=2^k)
    (f : Reel.Mask) (j : Nat) (s : safe u) (y : Row) : Full P w f j u y := by
  let r := Pass.depth w
  let D := Reel.echo P r f
  let a := Tap.position w j
  obtain ⟨p,o⟩ := Tap.accepted w j
  have t := Bank.selected (D:=D) (w:=w) p o g
  have v := (Axle.exterior (D:=D) (w:=w) a p o g).2
  have q := earlier (Meter.origin P w f j) y (startTime P w) u
  refine ⟨?_,blank v (by omega),?_,?_,signed t.boot (s _) y⟩
  · intro i z
    exact ((preserve (D:=D) q).same z).trans (Reel.through P f h z)
  · intro rs eq
    subst y
    exact ⟨_,finiteAt t.boot (s _) rs⟩
  have l0 : 0≤Bank.probe P (Pass.depth w) D.width 0+6 := by have := t.place;omega
  exact (q.front _ _ l0).trans t.raw

theorem source {α : Type} (a : Track.Alphabet α) (c : Track.Controller α)
    (ne : ∀x b,c.kind x≠.halt → c.output b x≠[]) {v : List α}
    (g : Track.Ready c v) (h : Forecast.Front a c v w)
    (f : Reel.Mask) (x : α) (s : safe u) (y : Row) :
    let j := Forecast.address a x
    Full (a.program c) w f j u y ∧
    (Tap.signal w j=true ↔ (Track.step c v)[0]?=some x) := by
  have t := (Forecast.projection a c ne g h).1
  exact ⟨complete (Herald.starts a c) t f _ s y,
    (Tap.on _ _).trans (Forecast.nextLetter a c ne g h x)⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Dual
