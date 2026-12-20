import Rule30.TrackSpoolSpindleAxleDialProgram

/-!
The original fixed eight-rule program supplies its selected next
letter to an independent Boolean bank. A physical alarm now queries
the result of that bank, which may differ from the next letter.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Fixed
open DoubleRelay.Bobbin
open Bank (Entry eval)
open Watch.Four.Rail.Fifo.Compact
set_option maxHeartbeats 1150000
set_option maxRecDepth 6300
set_option Elab.async false

def board (x k : Nat) (v : List Entry) (n : Nat) :=
  boardSeed Track.Fixed.P (Tap.Fixed.word x k) Tap.Fixed.mask Tap.Fixed.pin v n

theorem installed (x k : Nat) (v : List Entry) (n : Nat) :
    Physical Track.Fixed.P (Tap.Fixed.word x k) Tap.Fixed.mask Tap.Fixed.pin v n :=
  physical (Herald.starts Forecast.alphabet Forecast.control) _ _ _ _ _

theorem trace (x k : Nat) (v : List Entry) (n : Nat) :
    (Tap.Fixed.stepBit x k=true ↔ Forecast.high x k) ∧
      (Station.reports (board x k v n) ↔ eval v (Tap.Fixed.stepBit x k)=true) :=
  ⟨Tap.Fixed.literal x k,query (Herald.starts Forecast.alphabet Forecast.control)
    (Tap.Fixed.word x k) Tap.Fixed.mask Tap.Fixed.pin v n⟩

theorem start (x : Nat) (v : List Entry) (n : Nat) :
    Full Track.Fixed.P (Forecast.word x) Tap.Fixed.mask Tap.Fixed.pin v n ∧
      (Tap.Fixed.stepBit x 0=true ↔
        (Track.step Forecast.control (Forecast.initial x))[0]?=some Forecast.finalLetter) ∧
      (Station.reports (board x 0 v n) ↔ eval v (Tap.Fixed.stepBit x 0)=true) := by
  let s := Track.Fixed.start x
  have l := Weave.Counter.Small.present s
  have g := (Weave.Counter.Small.correct Universal.program s).1 0 l
  have f := Forecast.load Forecast.alphabet Forecast.control l
  have p := Dial.next Forecast.alphabet Forecast.control (Weave.Counter.Small.nonempty _)
    g f Tap.Fixed.mask Forecast.finalLetter v n
  dsimp only at p
  rw [show Forecast.address Forecast.alphabet Forecast.finalLetter=Tap.Fixed.pin
    from Forecast.position] at p
  exact p

theorem present {x k : Nat} (a : Forecast.high x k) (v : List Entry) (n : Nat) :
    Full Track.Fixed.P (Tap.Fixed.word x k) Tap.Fixed.mask Tap.Fixed.pin v n := by
  let t := Track.Fixed.start x
  have f := Forecast.load Forecast.alphabet Forecast.control (Weave.Counter.Small.present t)
  have s := (Weave.Counter.Small.correct Universal.program t).1
  have e := Weave.Counter.Small.nonempty Universal.program
  obtain ⟨r,u,_⟩ := Tap.Fixed.liveFrame Forecast.alphabet Forecast.control e s f k Tap.Fixed.pin a
  exact complete (Herald.starts Forecast.alphabet Forecast.control)
    (Forecast.projection Forecast.alphabet Forecast.control e r u).1 _ _ _ _

end Rule30.TrackSpool.Spindle.Axle.Dial.Fixed
