import Rule30.CopperTwillAlarm
import Rule30.DoubleRelayBobbinWeaveCounterSmallRun

/-! Every reachable pass of the two-counter controller has an exact one-orbit implementation. Chaining these implementations here requires an external read and reload between passes. -/
namespace Rule30.Copper.Twill
open ForwardLoom.Switch
open Rule30.Copper.Weft (board padded tick place date count scriptSize)
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
open Rule30.Copper.Weft (Script)
open Rule30.Copper.Skein (pin)
open Center.Reverse (word)
set_option Elab.async false

open DoubleRelay.Bobbin
variable {α : Type} (a : Track.Alphabet α) (c : Track.Controller α)

/-- One external installation, ordinary Rule 30 up to the final sample,
then a read of the one-hot output slots. Repetition of this function
explicitly creates a fresh installation on every call. -/
def reload (w : List α) := extract a c w.length (run (row (plan a c) w))

theorem sequenceReload (w : List α) (h : Weave.Counter.Safe c w) (j : Nat) :
    iterateSource (reload a c) w j=iterateSource (Track.step c) w j := by
  induction j generalizing w with
  | zero => rfl
  | succ j ih =>
    have g : reload a c w=Track.step c w := by
      by_cases e : w=[]
      · subst w;rfl
      exact ordinary a c w (h 0 e)
    rw [iterateSource,iterateSource,g]
    exact ih _ (fun k => h (k+1))

theorem observed (w : List α) (h : Weave.Counter.Safe c w) (j : Nat) :
    let v := iterateSource (Track.step c) w j
    extract a c v.length (run (row (plan a c) v))=Track.step c v := by
  dsimp only
  by_cases e : iterateSource (Track.step c) w j=[]
  · rw [e];rfl
  exact ordinary a c _ (h _ e)

open Weave.Counter
variable {n : Nat} (p : Program (Fin n)) (s : Two.Config (Fin n))

theorem counter (j : Nat) :
    let v := iterateSource (Track.step (Small.machine p)) (Small.input s) j
    let a := Small.symbols n
    let c := Small.machine p
    (extract a c v.length (run (row (plan a c) v))).map Small.expand=
      Track.step (controller p) (v.map Small.expand) := by
  dsimp only
  rw [observed (Small.symbols n) _ _ (Small.correct p s).1 j,Small.step]

theorem external :
    Halts (reload (Small.symbols n) (Small.machine p)) (·=[]) (Small.input s) ↔
      Halts (Two.step p) (Two.stopped p) s := by
  rw [←(Small.correct p s).2]
  apply exists_congr
  intro j
  rw [sequenceReload _ _ _ (Small.correct p s).1]

end Rule30.Copper.Twill
