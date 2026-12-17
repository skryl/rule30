import Rule30.TrackFugueOrder
import Rule30.TrackFugueRefresh

/-! Simultaneous timing checks, each comparing a concrete row with
the result of one independent intervention. Kernel reduction only. -/
namespace Rule30.TrackFugue
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 6000

abbrev writes (a b : Bool) (t i : Nat) :=
  let q := hotX b i
  let y := changed (frame a t) q 12 1
  (frame a t).testBit q=true ∧
  (script b i).all (fun r => decide (contact r<1816) &&
    (frame a (t+145)).testBit (contact r) && !y.testBit (contact r))=true

abbrev uses (a b : Bool) (t i : Nat) :=
  let q := port b i
  let x := changed (frame a (t+145)) q 67 5
  (frame a (t+145)).testBit q=true ∧
    (x.testBit (rail i false) ≠ (frame a (t+954)).testBit (rail i false) ∨
     x.testBit (rail i true) ≠ (frame a (t+954)).testBit (rail i true))

theorem produced (a : Bool) (k : Nat) (i : Fin 8) :
    writes a (hot a k) (phase k) i.val := by
  unfold hot phase
  by_cases e : k%2=0 <;> simp only [e,↓reduceIte] <;> cases a <;> decide +revert +kernel

theorem consumed (a : Bool) (k : Nat) (i : Fin 8) :
    uses a (hot a k) (phase k) i.val := by
  unfold hot phase
  by_cases e : k%2=0 <;> simp only [e,↓reduceIte] <;> cases a <;> decide +revert +kernel

end Rule30.TrackFugue
