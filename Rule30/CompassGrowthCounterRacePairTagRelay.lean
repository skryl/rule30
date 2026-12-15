import Rule30.CompassGrowthCounterRacePairTagOrbit

/-!
A singleton reads the bit just written on site 9. A pair
retains the older bit at 8 and the same write waits at 9.
A one-site change of the waiting item changes the next head,
leaving the older read untouched.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
open Beacon (Marker)
open Center.Reverse (word short)
open Queue.Flare (bit)
open Stop (detector)

def pointIn (z : Row) (b : Bool) := Growth.replace z 8 b
def store (z : Row) := !z 9
def put (z : Row) (b : Bool) := Growth.replace z 9 (!b)

structure Waiting (z : Row) (older : Bool) : Prop where
  seven : z 7=true
  eight : z 8=false
  nine : z 9=false
  ten : z 10=(!older)

variable {z : Row} {b : Bool}

theorem Loaded.write (a : Loaded z b) (v : Bool) :
    store (step (pointIn z v))=v := by
  rw [store,step]
  change (!localRule (pointIn z v 8) (pointIn z v 9) (pointIn z v 10))=v
  simp [pointIn,Growth.replace,a.nine,localRule]

theorem Loaded.next (a : Loaded z b) : Waiting (step z) b := by
  have f : (z 10 || z 11)=b := a.other
  refine ⟨?_,?_,?_,?_⟩
  · change localRule (z 6) (z 7) (z 8)=true
    rw [a.six,a.seven,a.head];decide
  · change localRule (z 7) (z 8) (z 9)=false
    rw [a.seven,a.head,a.nine];decide
  · change localRule (z 8) (z 9) (z 10)=false
    simp [localRule,a.head,a.nine]
  change localRule (z 9) (z 10) (z 11)=(!b)
  simp [localRule,a.nine,f]

theorem Waiting.at_head (a : Waiting z b) :
    middle z=true ∧ store z=true ∧ step z 8=true ∧ step z 9=(!b) := by
  have f : step z 8=true := by
    change localRule (z 7) (z 8) (z 9)=true
    rw [a.seven,a.eight,a.nine];decide
  have g : step z 9=(!b) := by
    change localRule (z 8) (z 9) (z 10)=_
    simp [a.eight,a.nine,a.ten,localRule]
  exact ⟨by simp [middle,a.nine,a.eight],by rw [store,a.nine];rfl,f,g⟩

theorem Waiting.override (a : Waiting z b) (v : Bool) :
    store (put z v)=v ∧ middle (put z v)=(if b then true else v) ∧
    step (put z v) 8=v ∧ ∀i,i≠9 → put z v i=z i := by
  refine ⟨?_,?_,?_,fun _ h => if_neg h⟩
  · simp [store,put,Growth.replace]
  · cases b <;> simp [middle,put,Growth.replace,a.ten,a.eight]
  change localRule (put z v 7) (put z v 8) (put z v 9)=v
  simp [put,Growth.replace,localRule,a.seven,a.eight]

theorem Loaded.follow (a : Loaded z b) (v : Bool) :
    middle (step (pointIn z v))=(if b then true else v) ∧
    run (pointIn z v) 2 8=v := by
  have e : step (pointIn z v) 7=true := by
    change localRule (pointIn z v 6) (pointIn z v 7) (pointIn z v 8)=true
    simp [pointIn,Growth.replace,a.six,a.seven,localRule]
  have f : step (pointIn z v) 8=false := by
    change localRule (pointIn z v 7) (pointIn z v 8) (pointIn z v 9)=false
    simp [pointIn,Growth.replace,a.seven,a.nine,localRule]
  have g : step (pointIn z v) 9=(!v) := by
    have c := a.write v
    simp only [store] at c
    simpa using congrArg Bool.not c
  have h : step (pointIn z v) 10=(!b) := by
    rw [←a.next.ten]
    change localRule (pointIn z v 9) (pointIn z v 10) (pointIn z v 11)=_
    simp [pointIn,Growth.replace,step]
  constructor
  · cases b <;> simp [middle,f,g,h]
  change localRule (step (pointIn z v) 7) (step (pointIn z v) 8) (step (pointIn z v) 9)=v
  simp [e,f,g,localRule]

theorem ready (n j : Nat) : Marker (run (switched n) (tap n j)) 0 := by
  rw [tap,Nat.add_assoc,run_add]
  exact Cancel.recurring (joined n) j

theorem launch (a : Marker z 0) : Incoming (put z false) := by
  change Queue.Flare.Band (put z false) 8 124 5 (Queue.Flare.flight 2)
  constructor
  · intro i h
    rw [put,Growth.replace,if_neg (by omega),a.base _ h]
    rfl
  have g : ∀i : Fin 32,i.val.testBit 0=false → i.val.testBit 1=true →
      i.val.testBit 2=false → (Queue.Flare.flight 2).testBit i.val=true := by decide +kernel
  apply g ⟨word _ _ 5,short ..⟩
  · rw [Center.word_bit _ _ (by decide)]
    change put z false 8=false
    rw [put,Growth.replace,if_neg (by decide)]
    exact a.one
  · rw [Center.word_bit _ _ (by decide)]
    change put z false 9=true
    rw [put,Growth.replace,if_pos rfl];rfl
  rw [Center.word_bit _ _ (by decide)]
  change put z false 10=false
  rw [put,Growth.replace,if_neg (by decide)]
  exact a.three

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
