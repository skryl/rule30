import Rule30.TrackSpoolSpindleAxleStationSource

/-!
One ordinary capped row per supplied command boundary. At pin 162321
the fixed four-tick detector fires precisely for the next final
controller letter on a live boundary. Existential quantification over
those initial rows is external and does not execute a simulation loop.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Station.Fixed
open DoubleRelay.Bobbin
open Watch.Four.Rail.Fifo.Compact
open Tap.Fixed (mask stepBit)
set_option Elab.async false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6200

def board (x k n : Nat) := seed Track.Fixed.P (Tap.Fixed.word x k) mask Tap.Fixed.pin n
def emitted (x k n : Nat) := inputCell Track.Fixed.P (Tap.Fixed.word x k) mask Tap.Fixed.pin n
def detected (x k n : Nat) := reports (board x k n)

theorem trace (x k n : Nat) :
    emitted x k n=stepBit x k ∧ (detected x k n ↔ Forecast.high x k) := by
  have g := launchSignal (Herald.starts Forecast.alphabet Forecast.control) (Tap.Fixed.word x k) mask Tap.Fixed.pin n
  exact ⟨g.1,g.2.trans (Tap.Fixed.literal x k)⟩

theorem unique {x n i j : Nat} (a : detected x i n) (b : detected x j n) : i=j :=
  Forecast.once ((trace _ _ _).2.mp a) ((trace _ _ _).2.mp b)

theorem start (x n : Nat) :
    complete Track.Fixed.P (Forecast.word x) mask Tap.Fixed.pin n ∧
    (detected x 0 n ↔ (Track.step Forecast.control (Forecast.initial x))[0]?=
      some Forecast.finalLetter) := by
  let s := Track.Fixed.start x
  have l := Weave.Counter.Small.present s
  have g := (Weave.Counter.Small.correct Universal.program s).1 0 l
  have f := Forecast.load Forecast.alphabet Forecast.control l
  have p := Station.next Forecast.alphabet Forecast.control (Weave.Counter.Small.nonempty _)
    g f mask Forecast.finalLetter n
  dsimp only at p
  rw [show Forecast.address Forecast.alphabet Forecast.finalLetter=Tap.Fixed.pin from Forecast.position] at p
  exact p

theorem observed {x k n : Nat} (h : detected x k n) :
    let u := Tap.Fixed.word x k
    let w := iterateSource (Track.step Forecast.control) (Forecast.initial x) k
    Track.kind Forecast.control w≠.halt ∧
      u[Tap.position u Tap.Fixed.pin]?=some true ∧
      complete Track.Fixed.P u mask Tap.Fixed.pin n ∧
      (Track.step Forecast.control w)[0]?=some Forecast.finalLetter := by
  have g := (trace _ _ _).2.mp h
  let t := Track.Fixed.start x
  have f := Forecast.load Forecast.alphabet Forecast.control (Weave.Counter.Small.present t)
  have s := (Weave.Counter.Small.correct Universal.program t).1
  have e := Weave.Counter.Small.nonempty Universal.program
  obtain ⟨r,v,p⟩ := Tap.Fixed.liveFrame Forecast.alphabet Forecast.control e s f k Tap.Fixed.pin g
  have z := Station.next Forecast.alphabet Forecast.control e r v mask Forecast.finalLetter n
  dsimp only at z
  rw [show Forecast.address Forecast.alphabet Forecast.finalLetter=Tap.Fixed.pin from Forecast.position] at z
  exact ⟨p,(Tap.selected (Tap.Fixed.word x k) Tap.Fixed.pin).symm.trans g,z.1,z.2.mp h⟩

variable {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m))

theorem input (n : Nat) :
    let x := Universal.number p s
    let w := Forecast.word x
    let c := CTS.initial Track.Fixed.source (Track.Fixed.input p s)
    (∀i,i≤Reel.limit w → snapshot Track.Fixed.P w mask Tap.Fixed.pin n i=
      iterateSource CTS.next c (Code.elapsed c i)) ∧
    (detected x 0 n ↔ (Track.step Forecast.control (Forecast.initial x))[0]?=
      some Forecast.finalLetter) ∧
    (Halts CTS.next CTS.halted c ↔ Halts (Two.step p) (Two.stopped p) s) := by
  have a := start (Universal.number p s) n
  exact ⟨a.1.1,a.2,Track.Fixed.correct p s⟩

/-- Every k here chooses a different supplied initial row. -/
theorem external (n : Nat) :
    (∃k,detected (Universal.number p s) k n) ↔ Halts (Two.step p) (Two.stopped p) s := by
  rw [←Forecast.universal p s]
  exact exists_congr fun k => (trace _ _ _).2

end Rule30.TrackSpool.Spindle.Axle.Station.Fixed
