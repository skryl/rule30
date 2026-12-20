import Rule30.TrackSpoolSpindleAxleStationBoard

/-!
The same row has the actual command projection and the stationary
report. A separate choice of ordinal observes each one-hot letter.
Neither the west preparation nor the detector queries the letter.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Station
open HiddenTile.Ivy.Fifo (Word)
open Ruler (frame)
open Watch.Four.Rail.Fifo.Compact
open DoubleRelay.Bobbin
set_option maxHeartbeats 1100000
set_option maxRecDepth 6100
set_option Elab.async false

def seed (P w : Word) (f : Reel.Mask) (j n : Nat) :=
  source P (Pass.depth w) (Reel.echo P (Pass.depth w) f) (Tap.position w j) n w
def snapshot (P w : Word) (f : Reel.Mask) (j n i : Nat) :=
  let r := Pass.depth w
  let a := Tap.position w j
  Tap.observe P (layout P r (Reel.echo P r f) a n w) r a w.length i
def inputCell (P w : Word) (f : Reel.Mask) (j n : Nat) :=
  let r := Pass.depth w
  run (seed P w f j n) (Reel.tick r 0)
    (-origin P r (P.length+1) n+(Reel.site (-8) r 0+6+↑(Reel.tick r 0)))
def complete (P w : Word) (f : Reel.Mask) (j n : Nat) :=
  (∀i,i≤Reel.limit w → snapshot P w f j n i=
    iterateSource CTS.next (Switch.source P w) (Code.elapsed (Switch.source P w) i)) ∧
  inputCell P w f j n=Tap.signal w j ∧
  (reports (seed P w f j n) ↔ Tap.signal w j=true)

variable {P w : Word} {k : Nat}

theorem launchSignal (g : P[0]?=some true) (w : Word) (f : Reel.Mask) (j n : Nat) :
    inputCell P w f j n=Tap.signal w j ∧
      (reports (seed P w f j n) ↔ Tap.signal w j=true) := by
  obtain ⟨l,o⟩ := Tap.accepted w j
  let D := Reel.echo P (Pass.depth w) f
  have z := raw (D:=D) (w:=w) (n:=n) l o g
  rw [layout,frame,moved] at z
  exact ⟨z,result (D:=D) l o g⟩

theorem computer (h : w.length%2^(k+2)=2^k) (g : P[0]?=some true)
    (f : Reel.Mask) (j n : Nat) : complete P w f j n := by
  refine ⟨?_,launchSignal g w f j n⟩
  intro i u
  exact ((installed P (Pass.depth w) (Reel.echo P (Pass.depth w) f) (Tap.position w j) n w).same
    u).trans (Reel.through P f h u)

variable {α : Type} (a : Track.Alphabet α) (c : Track.Controller α)
  (ne : ∀x b,c.kind x≠.halt → c.output b x≠[]) {v : List α}

include ne in
theorem current (g : Track.Ready c v) (u : Herald.Frames a c v w)
    (f : Reel.Mask) (n : Nat) :
    complete (a.program c) w f 0 n ∧
    (reports (seed (a.program c) w f 0 n) ↔ Track.kind c v≠.halt) := by
  obtain ⟨_,_,_,l⟩ := Herald.launch a c ne g u
  have z := computer l (Herald.starts a c) f 0 n
  have e := (Tap.current a c ne g u f n).2.1
  refine ⟨z,z.2.2.trans ?_⟩
  rw [ne_eq,←e]
  cases Tap.signal w 0 <;> decide

include ne in
theorem next (g : Track.Ready c v) (u : Forecast.Front a c v w)
    (f : Reel.Mask) (x : α) (n : Nat) :
    let j := Forecast.address a x
    complete (a.program c) w f j n ∧
    (reports (seed (a.program c) w f j n) ↔ (Track.step c v)[0]?=some x) := by
  have l := (Forecast.projection a c ne g u).1
  have z := computer l (Herald.starts a c) f (Forecast.address a x) n
  exact ⟨z,z.2.2.trans ((Tap.on _ _).trans (Forecast.nextLetter a c ne g u x))⟩

end Rule30.TrackSpool.Spindle.Axle.Station
