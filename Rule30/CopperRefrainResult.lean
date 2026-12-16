import Rule30.CopperRefrainVisit

/-! The rooted moving observations and the fixed stationary receiver agree for every counter pair. The forty-command signature is literal on the growing ranks. The fixed-site reports are still descendants of the initial seek event. -/
namespace Rule30.Copper.Refrain
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

open Bellows (terminal listen copies)

def signal (x y j : Nat) := rise x y j ∧ rise x y (j+10) ∧ rise x y (j+20)

theorem signalIff (x y j : Nat) : signal x y j ↔ Triple (Scale.initial x y) j := by
  rw [signal,seen,seen,seen,triple]

theorem matching (x y n : Nat) :
    (∃t,n≤t ∧ listen (Forte.row x y) t) ↔ ∃j,signal x y j := by
  rw [Bellows.late]
  have e := (Track.Latch.Script.correct Track.Mirror.program (Track.Mirror.start x y)).explicit
  exact e.symm.trans (exists_congr fun j => (signalIff x y j).symm)

theorem repeated (x y : Nat) :
    Track.Mirror.halts x y ↔ ∃j,∀k,
      let n := j+40*k
      terminal x y n ∧ signal x y n ∧
      copies (Forte.row x y) (launch x y n) (launch x y (n+40)) 40 ∧
      ∀i,i<40 →
        (rise x y (n+i) ↔ i=0 ∨ i=10 ∨ i=20 ∨ i=34) ∧
        (rise x y (n+i) →
          copies (Forte.row x y) (launch x y (n+i)) (launch x y (n+i+1)) (Bellows.growth i)) := by
  constructor
  · intro h
    obtain ⟨j,a⟩ := (Track.Latch.Script.correct Track.Mirror.program (Track.Mirror.start x y)).stable h
    refine ⟨j,fun k =>
      ⟨(a k).1,(signalIff ..).mpr (a k).2,perCycle (a k).1,fun i l => ⟨?_,?_⟩⟩⟩
    · dsimp only
      rw [seen,←high,Bellows.highs (a k).1,Nat.mod_eq_of_lt l]
    exact fun b => perHigh (a k).1 i l ((seen ..).mp b)
  rintro ⟨_,h⟩
  exact (Track.Mirror.decides x y).mpr (Bellows.positive (h 0).1)

end Rule30.Copper.Refrain
