import Rule30.RayListenLimit

/-! Interpret a successful packed test as two actual successive visits. -/
namespace Rule30.Listen

theorem lag_small (a b : Bool) : lag a b ≤ 2 := by
  cases a <;> cases b <;> decide

theorem lag_mask (a b : Bool) : decide (lag a b%2=1)=b := by
  cases a <;> cases b <;> rfl

namespace Packed
open Ruler (frame)
open Transit.Instruction.Packed (rows select Copy)
open Transit.Sync (width)
open Plan.Packed (ones_bit)

variable {x : Row} {j : Int} {w i t n : Nat} {s u a b c d : Bool}

private theorem selected (lt : i<width) (hit : (select w a).testBit i=true) :
    w.testBit i=a := by
  cases a <;> simpa [select,Nat.testBit_xor,lt] using hit

private theorem bit (copy : Copy w i x (j-2) 16) (fit : i+16≤width)
    (hi : t≤6) (k : Nat) (small : k≤3)
    (yes : (select (rows w t >>> k) a).testBit i=true) :
    frame x t (j-2+k)=a := by
  have f : Copy w i x (j-2) (4+2*t) := fun z hz => copy z (by omega)
  have q := selected (by omega) yes
  rw [Nat.testBit_shiftRight,Nat.add_comm,f.after k (by omega)] at q
  exact q

private theorem edge (copy : Copy w i x (j-2) 16) (fit : i+16≤width)
    (hi : t≤6) (yes : (boundary w t a).testBit i=true) :
    frame x t j=a := by
  have z := bit copy fit hi 2 (by decide) yes
  simpa using z

private theorem duration (copy : Copy w i x (j-2) 16) (fit : i+16≤width)
    (hi : t+n≤6) (yes : (high w t n).testBit i=true) : Closed x j t n := by
  induction n with
  | zero => intro k l;omega
  | succ n ih =>
    rw [high,Nat.testBit_and,Bool.and_eq_true] at yes
    intro k l
    by_cases eq : k=n
    · subst k
      exact edge copy fit (by omega) yes.2
    exact ih (by omega) yes.1 k (by omega)

private theorem chosen (copy : Copy w i x (j-2) 16) (fit : i+16≤width)
    (hi : t≤3) (yes : (gate w t a b).testBit i=true) :
    Choice x j t (lag a b) a b := by
  simp only [gate,Nat.testBit_and,Bool.and_eq_true] at yes
  have small := lag_small a b
  refine ⟨⟨edge copy fit (by omega) yes.1.1.1,duration copy fit (by omega) yes.1.2,
    edge copy fit (by omega) yes.2⟩,?_,lag_mask ..⟩
  have v := bit copy fit (by omega) 3 (by decide) yes.1.1.2
  rw [show j-2+↑(3:Nat)=j+1 by omega] at v
  exact v

theorem realize (hit : (window w s u a b c d).testBit i=true) :
    i+16≤width ∧ ∀ {x : Row} {j : Int}, Copy w i x (j-2) 16 →
    slots x j 0=(s,u) ∧ Choice x j 0 (lag a b) a b ∧
      Choice x j (1+lag a b) (lag c d) c d := by
  simp only [window,Nat.testBit_and,Bool.and_eq_true,ones_bit,decide_eq_true_eq] at hit
  have lt : i+16≤width := by have := hit.1.1.1.1; unfold width at *;omega
  have small := lag_small a b
  refine ⟨lt,fun {x j} copy => ?_⟩
  have p := chosen copy lt (by decide) hit.1.2
  refine ⟨?_,p,chosen copy lt (by omega) hit.2⟩
  have w0 := selected (by omega) hit.1.1.1.2
  have z0 := selected (by omega) hit.1.1.2
  rw [Nat.testBit_shiftRight,Nat.add_comm,copy 1 (by decide)] at z0
  have v : frame x 0 (j-2)=s := by
    simpa [Ruler.origin] using (copy 0 (by decide)).symm.trans w0
  have z : record x j 0=(s ^^ u) := by
    simpa only [record,Ruler.origin,show j-2+↑(1:Nat)=j-1 by omega] using z0
  have e : frame x 0 j=false := p.1.low
  rw [slots,cell,v,z,e,Bool.or_false]
  cases s <;> cases u <;> rfl

end Packed
end Rule30.Listen
