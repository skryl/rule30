import Rule30.GridLogicActive
import Rule30.StripBits

/-!
Choose the function once, before any data or tape arrives.
Different objectives use different program libraries. Even the
longest of these choices is a finite literal word.
-/
namespace Rule30.Grid.Logic
open Wire (Digits)
open Product (instruction)
open Wire.Head (flip)

def truthIndex {n : Nat} (f : Fin n → Bool) : Fin (2^n) :=
  let a := fun i : Nat => if h : i<n then f ⟨i,h⟩ else false
  ⟨StripBits.number a n,StripBits.small a n⟩

theorem packed {n : Nat} (f : Fin n → Bool) (s : Fin n) :
    (truthIndex f).val.testBit s.val=f s := by
  simp [truthIndex,StripBits.label _ _ _ s.isLt,s.isLt]

theorem choice (f : Input → Bool) :
    ∃ k : Key,∀ s : Input,∀ w : Digits,
      let x := tape addressCode 22 k s w
      let z := tape addressCode 22 k s (flip w 2)
      let a := instruction 0 (packet s) x 8
      let b := instruction 0 (packet s) z 8
      run (board outputCode 23 k s w) 33 1=f s ∧
        (!run (board addressCode 22 k s w) 34 3)=f s ∧ (a.keep ^^ b.keep)=f s ∧
        (run (guard k s w) 48 1=f s ∧ directLink (run (guard k s w) 48)) ∧
        (run (lit k s w) 48 1=f s ∧ run (lit k s w) 49 1=(f s ^^ w 0)) := by
  let k : Key := truthIndex f
  refine ⟨k,fun s w => ?_⟩
  have code : value k s=f s := packed f s
  rw [←code]
  exact ⟨output k s w,address k s w,(controls k s w).2,
    ⟨(pair k s w).1,(sensitive _).mpr (pair k s w).2⟩,(literal k s w).2⟩

theorem choose_binary (f : Batch → Bool) :
    ∃ k : Binary,∀ s : Batch,∀ w : Digits,
      let x := twin k s w
      run x 39 1=f s ∧ run x 40 1=(f s ^^ w 0) ∧
        run x 41 1=(f s ^^ w 0 ^^ w 1) ∧
        directLink (run x 39) ∧ directLink (run x 40) ∧ run x 41 2=w 0 := by
  let k : Binary := truthIndex f
  refine ⟨k,fun s w => ?_⟩
  have code : binary k s=f s := packed f s
  rw [←code]
  obtain ⟨a,_,b,_,c,d,e,g⟩ := double k s w
  exact ⟨a,b,c,e,g,d⟩

theorem choose_three (f : Triple → Bool) :
    ∃ k : Ternary,∀ s : Triple,∀ w : Digits,
      let x := three k s w
      run x 48 1=f s ∧ run x 49 1=(f s ^^ w 0) ∧
        run x 50 1=(f s ^^ w 0 ^^ run x 49 0) ∧
        directLink (run x 48) ∧ directLink (run x 49) := by
  let k : Ternary := truthIndex f
  refine ⟨k,fun s w => ?_⟩
  have code : ternary k s=f s := packed f s
  rw [←code]
  exact three_repeat k s w

end Rule30.Grid.Logic
