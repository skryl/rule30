import Rule30.TrackSpoolSpindleWatchFourRailFifoCompactTapSource
import Rule30.TrackSpoolForecastFixed

/-!
Apply the physical branch to the unchanged eight-rule source.
The pin is the selected ordinal 162321. The external sequence
of installations below is explicit. One installation tests one
controller step, and the queue on that installation then runs
autonomously.
-/
namespace Rule30.TrackSpool.Spindle.Watch.Four.Rail.Fifo.Compact.Tap.Fixed
open Ruler (frame)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5400

def mask : Reel.Mask := fun _ _ => true
def pin := 162321
def word (x k : Nat) := Forecast.times Track.Fixed.P (Forecast.word x) k
def board (x k n : Nat) := seed Track.Fixed.P (word x k) mask pin n
def stepBit (x k : Nat) := signal (word x k) pin
def raw (P w : Word) (n : Nat) :=
  let r := Pass.depth w
  frame (seed P w mask pin n) (Reel.tick r 0) (Reel.site (-8) r 0+6)
def active (P w : Word) (n t : Nat) :=
  let r := Pass.depth w
  let y := frame (seed P w mask pin n) (date P r (P.length+1)+duration n*t)
  ¬empty y (edge P r (P.length+1)-↑(shift n*t:Nat))
def Connected (P w : Word) (n : Nat) :=
  Branch (seed P w mask pin n) P (Pass.depth w) (P.length+1) n 0 (signal w pin)
def emitted (x k n : Nat) := raw Track.Fixed.P (word x k) n
def seen (x k n t : Nat) := active Track.Fixed.P (word x k) n t

theorem start (x n : Nat) :
    let w := Forecast.word x
    let b := stepBit x 0
    (b=true ↔ (Track.step Forecast.control (Forecast.initial x))[0]?=some Forecast.finalLetter) ∧
    Run Track.Fixed.P w mask pin n b := by
  let s := Track.Fixed.start x
  have l := Weave.Counter.Small.present s
  have g := (Weave.Counter.Small.correct Universal.program s).1 0 l
  have f := Forecast.load Forecast.alphabet Forecast.control l
  have p := Tap.next Forecast.alphabet Forecast.control (Weave.Counter.Small.nonempty _)
    g f mask Forecast.finalLetter n
  dsimp only at p
  rw [show Forecast.address Forecast.alphabet Forecast.finalLetter=pin from Forecast.position] at p
  exact p.2

theorem literal (x k : Nat) : stepBit x k=true ↔ Forecast.high x k := on _ _

theorem general (P : Word) (h : P[0]?=some true) (w : Word) (n : Nat) :
    Connected P w n := by
  obtain ⟨l,o⟩ := accepted w pin
  exact connection (P:=P) (q:=0) (D:=Reel.echo P (Pass.depth w) mask) (w:=w)
    (n:=n) (position w pin) l o h

theorem connected (x k n : Nat) : Connected Track.Fixed.P (word x k) n :=
  general (Forecast.alphabet.program Forecast.control)
    (Herald.starts Forecast.alphabet Forecast.control) (word x k) n

theorem check (P w : Word) (n t : Nat) (h : Connected P w n) :
    raw P w n=signal w pin ∧ (active P w n t ↔ t<2 ∨ signal w pin=true) := by
  refine ⟨h.1,?_⟩
  have g := (h.2.1 t 0 (Nat.zero_le _)).2
  simp only [Nat.mul_zero,Nat.add_zero,Int.natCast_zero,Int.sub_zero] at g
  unfold active
  dsimp only
  rw [g]
  cases signal w pin <;> simp <;> omega

theorem trace (x k n : Nat) :
    emitted x k n=stepBit x k ∧
    (∀t,seen x k n t ↔ t<2 ∨ Forecast.high x k) := by
  have h (t : Nat) := check _ _ _ t (connected x k n)
  exact ⟨(h 0).1,fun t => (h t).2.trans (or_congr_right (literal x k))⟩

theorem unique (x n i j : Nat) (a : seen x i n 2) (b : seen x j n 2) : i=j :=
  Forecast.once (((trace x i n).2 _).mp a |>.resolve_left (by decide))
    (((trace x j n).2 _).mp b |>.resolve_left (by decide))

variable {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m))

theorem input (n : Nat) :
    let x := Universal.number p s
    let w := Forecast.word x
    let c := CTS.initial Track.Fixed.source (Track.Fixed.input p s)
    (∀i,i≤Reel.limit w → sample Track.Fixed.P w mask pin n i=
      iterateSource CTS.next c (Code.elapsed c i)) ∧
    (emitted x 0 n=true ↔ (Track.step Forecast.control (Forecast.initial x))[0]?=
      some Forecast.finalLetter) ∧
    (Halts CTS.next CTS.halted c ↔ Halts (Two.step p) (Two.stopped p) s) := by
  let x := Universal.number p s
  obtain ⟨a,g,_⟩ := start x n
  exact ⟨g,by rw [(trace x 0 n).1];exact a,Track.Fixed.correct p s⟩

/-- The quantifier ranges over separate supplied boards. -/
theorem external (n : Nat) :
    (∃k,seen (Universal.number p s) k n 2) ↔ Halts (Two.step p) (Two.stopped p) s := by
  rw [←Forecast.universal p s]
  apply exists_congr
  intro k
  rw [(trace _ _ _).2,or_iff_right (by decide)]

end Rule30.TrackSpool.Spindle.Watch.Four.Rail.Fifo.Compact.Tap.Fixed
