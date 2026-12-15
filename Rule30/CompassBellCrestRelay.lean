import Rule30.CompassBellCrestRelayUnique
import Rule30.CompassBellCrestRelayRange
import Rule30.CompassBellCrestRelayWrites

/-!
A fixed four-cell alarm at every ordinary tick for a restricted
three-phase cyclic tag system. The first generated mark may occur
at arbitrarily many different command numbers at a fixed length.
A row outside the specified family may alias a silent tape.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Relay
open Pulse (Word)
open Queue.Flare
open Queue.Flare.Relay (program target atStep Active)

theorem budget (w : Word) :
    code.left.bits.length=143 ∧ code.right.bits.length=1 ∧
      code.start w=9 ∧ (code.data w).length=1435+1606*size w := by
  refine ⟨by change Rounds.left.bits.length=143; simp only [Rounds.left,List.length_ofFn],rfl,rfl,?_⟩
  simp only [code,List.length_ofFn,(geometry _).2]
  omega

theorem empty : ¬alarm.eventually (code.row []) := by
  have v : ∀ i, data [] i=(false,true) := by
    intro i
    rw [data]
    split <;> simp
  have p := shielded [] v
  rintro ⟨t,h⟩
  rw [literal,encoded] at h
  exact p.1.silent p.2 ⟨t,h⟩

theorem alias :
    code.row [false,true,false,true]=code.row (tape false [] true) ∧
    Halts CTS.next target.marked (CTS.initial program [false,true,false,true]) ∧
    ¬alarm.eventually (code.row [false,true,false,true]) := by
  have q : data [false,true,false,true]=data (tape false [] true) := by
    funext i
    match i with
    | 0 => rfl
    | 1 => rfl
    | i+2 =>
      rw [data,data,List.getElem?_eq_none (by simp;omega),
        List.getElem?_eq_none (by rw [lengths];simp;omega)]
      simp
  have e : code.row [false,true,false,true]=code.row (tape false [] true) := by
    rw [encoded,encoded]
    funext j
    rw [board,board,patternAt,patternAt,q]
    rfl
  refine ⟨e,⟨1,rfl,rfl⟩,?_⟩
  rw [e,encoded]
  rintro ⟨t,h⟩
  apply silent [] true _ ⟨t,(literal _).mp h⟩
  intro j
  cases j <;> simp

theorem contacts {w : Word} {k : Nat} (f : Form w) (h : Before w (3*k+1)) :
    let y := scene w (3*k+1)
    run (code.row w) (listen k-1) 12=true ∧
    (atStep w (3*k+1)).tape.head?=some (!y 12) ∧
    (first y 18 ↔ target.marked (atStep w (3*k+1))) ∧
    first (force y false) 18 ∧ ∀ j<29, ¬lit (run (force y true) j) := by
  refine ⟨(checked f h).1,head f h,?_⟩
  dsimp only [scene]
  rw [strobe]
  exact ⟨readout f h,wire f h⟩

theorem range (m : Nat) :
    let w := sampleTape m
    (∀ i, (w i).length=3*(m+1)+1) ∧
    (∀ i≤m+1, FirstMark (w i) (3*(m+1+i)+1) ∧
      first (code.row (w i)) (40+286*(m+1+i))) ∧
    (∀ j,Active (atStep (w (m+2)) j)) ∧ ¬rings (code.row (w (m+2))) :=
  ⟨sameLength m,firstChoice m,noChoice m⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Relay
