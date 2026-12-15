import Rule30.ForwardLoomOffsetTrace

/-! A full parse at the selected time occurs precisely on the U
branch of a sensitive input. All other cases are between launches. -/
namespace Rule30.SparseTag.Offset
open Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect (rank)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state elapsed)

variable (d m n : Nat) (b : Bool)

theorem identity :
    raw d m n b=Select.raw d (central (m+n)) true ↔ chosen m n ∧ b=true := by
  constructor
  · intro h
    have e := congrArg direct h
    rw [selected,central,←raw,selected] at e
    have a := value m n false
    rw [e,value] at a
    have g := existsCentral (m+n)
    have f := sum (m+n)
    have t : chosen m n := by unfold chosen at *;omega
    rw [center m n t,raw] at h
    have k := Select.receives d (fields m n) b
    rw [Select.entry,h,←Select.entry,Select.receives] at k
    exact ⟨t,k.symm⟩
  rintro ⟨t,rfl⟩
  rw [center m n t,raw]

theorem parse (i : Nat) (v : Bits) :
    let c := clock d m n b
    let x := central (m+n)
    c.parse (c.row (Select.age d x)) (3*i) v=true ↔
      (chosen m n ∧ b=true) ∧ i=Select.index d x ∧ v=Select.payload x true := by
  dsimp only
  have h := (Select.lower d (central (m+n))).1
  have f := (clock d m n b).isolated (w:=raw d m n b) (j:=Select.index d (central (m+n))) rfl
    (Select.arrival d (central (m+n)))
    (by rw [Select.length];unfold Select.index;omega)
    (by rw [length,←representative];unfold Select.index;omega)
    i v
  rw [f,identity]

theorem unmarked (h : chosen m n) :
    let c := clock d m n true
    let i := Select.index d (fields m n)
    let s := state program (raw d m n true) i
    let z := Select.age d (central (m+n))
    c.State s z ∧ c.parse (c.row z) (3*i) s.tape=true ∧ s.phase.val=0 ∧
      s.tape.head?=some true ∧ ∀j≤i,¬Mark (state program (raw d m n true) j) := by
  have g := moving d m n true (Select.index d (fields m n))
    (Select.before d (fields m n) true).live
  dsimp only at g ⊢
  rw [raw,←Select.ageEq] at g
  rw [center m n h]
  exact ⟨g.1,g.2.1,(Select.unmarked d (fields m n)).2.2⟩

theorem interval (h : chosen m n) :
    let w := raw d m n false
    let i := Select.cut d (fields m n)
    let z := Select.age d (central (m+n))
    elapsed program w i<z ∧ z<elapsed program w (i+1) := by
  dsimp only
  rw [center m n h]
  exact Select.interval ..

end Rule30.SparseTag.Offset
