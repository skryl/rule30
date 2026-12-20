import Rule30.TrackSpoolSpindleWatchFourRailFifoCompactTapFixed

/-!
Whenever a supplied fixed-source board has an enduring loop,
its pin is in range, the current frame is live, and the very same
row decodes the full controller command plus the next write.
Nothing here generates the next board from this one.
-/
namespace Rule30.TrackSpool.Spindle.Watch.Four.Rail.Fifo.Compact.Tap.Fixed
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5400

theorem liveFrame {α : Type} (a : Track.Alphabet α) (c : Track.Controller α)
    (ne : ∀x b,c.kind x≠.halt → c.output b x≠[]) {v : List α} {u : Word}
    (s : Weave.Counter.Safe c v) (f : Forecast.Front a c v u) (k j : Nat)
    (h : (Herald.strip (Forecast.times (a.program c) u k))[j]?=some true) :
    let w := iterateSource (Track.step c) v k
    let z := Forecast.times (a.program c) u k
    Track.Ready c w ∧ Forecast.Front a c w z ∧ Track.kind c w≠.halt := by
  induction k generalizing v u with
  | zero =>
    have g : Track.Ready c v := s 0 (Forecast.awake a c f)
    refine ⟨g,f,?_⟩
    intro e
    change Track.kind c v=.halt at e
    have z := (Forecast.projection a c ne g f).2
    rw [if_pos e] at z
    obtain ⟨l,b⟩ := z
    change (Herald.strip u)[j]?=some true at h
    rw [b] at h
    simp [Track.Z,List.getElem?_replicate] at h
  | succ k ih =>
    have g : Track.Ready c v := s 0 (Forecast.awake a c f)
    by_cases e : Track.kind c v=.halt
    · have z := (Forecast.projection a c ne g f).2
      rw [if_pos e] at z
      obtain ⟨l,b⟩ := z
      have p : Herald.written (a.program c) u=Track.Z l := by
        rw [Herald.written,b,Track.Alphabet.zero_emit]
      rw [Forecast.times,iterateSource,p] at h
      exact False.elim (Forecast.quiet _ _ _ _ h)
    exact ih (fun i => s (i+1)) (Forecast.returns _ _ ne g f e) h

def genuine (x k n : Nat) :=
  let u := word x k
  let w := iterateSource (Track.step Forecast.control) (Forecast.initial x) k
  Track.kind Forecast.control w≠.halt ∧
    u[position u pin]?=some true ∧
    Run Track.Fixed.P u mask pin n true

theorem observed {x k n : Nat} (h : seen x k n 2) : genuine x k n := by
  have g := ((trace x k n).2 2).mp h |>.resolve_left (by decide)
  let t := Track.Fixed.start x
  have f := Forecast.load Forecast.alphabet Forecast.control (Weave.Counter.Small.present t)
  have s := (Weave.Counter.Small.correct Universal.program t).1
  have e := Weave.Counter.Small.nonempty Universal.program
  obtain ⟨r,v,p⟩ := liveFrame Forecast.alphabet Forecast.control e s f k pin g
  have z := Tap.next Forecast.alphabet Forecast.control e r v mask Forecast.finalLetter n
  dsimp only at z
  rw [show Forecast.address Forecast.alphabet Forecast.finalLetter=pin from Forecast.position] at z
  have a : signal (word x k) pin=true := (literal x k).mpr g
  have m : Run Track.Fixed.P (word x k) mask pin n (signal (word x k) pin) := z.2.2
  rw [a] at m
  exact ⟨p,(selected (word x k) pin).symm.trans g,m⟩

end Rule30.TrackSpool.Spindle.Watch.Four.Rail.Fifo.Compact.Tap.Fixed
