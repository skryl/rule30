import Rule30.RecurrentBootCheck
import Rule30.RecurrentDepth

/-! The controller produces the whole recurrent state from a short
input on a blank eastern half-line. Only the two adjacent inputs vary. -/
namespace Rule30.Recurrent.Range.Boot

theorem same (a b c d : Bool) (i : Int) (u : i≠9) (v : i≠10) :
    small a b i=small c d i := by
  unfold small seed
  split
  · rfl
  split
  · have h : i.toNat ≠ 9 := by omega
    have l : i.toNat ≠ 10 := by omega
    have f : ∀ a b c d, ∀ k : Fin 9,
        (bits a b).testBit k.val=(bits c d).testBit k.val := by decide +kernel
    exact f a b c d ⟨i.toNat, by omega⟩
  rfl

theorem circuit (a b : Bool) (n : Nat) :
    let t := 97331+208*n
    let r := 44922+96*(n:Int)
    run (small a b) t (↑mode-r)=(!(a || b)) ∧
    run (small a b) t (↑latch-r)=((!(a || b)) || decide (n%2=0)) := by
  have e := ((ready a b).forever n).shows
  rw [read,←frame_add,frame,frame,
    show 13*(7487+16*n)=97331+208*n by omega,
    show 6*↑(7487+16*n:Nat)=44922+96*(n:Int) by omega] at e
  have f : (true ^^ decide (n%2=1))=decide (n%2=0) := by
    by_cases p : n%2=1
    · simp [p,show n%2≠0 by omega]
    · simp [p,show n%2=0 by omega]
  rw [f] at e
  exact Prod.mk.inj e

theorem growing (a b : Bool) (s N j k : Nat) (l : j<k) (r : k≤N) :
    ∃ i : Nat, size≤i ∧ i < Depth.span (32*N) ∧
      frame (small a b) (7487+32*(s+j)) i ≠ frame (small a b) (7487+32*(s+k)) i := by
  rw [frame_add,frame_add]
  exact Depth.distinct (ready a b) s N j k l r

end Rule30.Recurrent.Range.Boot
