import Rule30.DoubleTapeThreeRoute

/-!
Extend a trit collision eastward by any multiple of 101 cells.
The underlying marker can continue on the stock until an extended
tape starts. At that point the ordinary arrival proof applies again.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Glide
open Ruler Receiver.Wave.Dispatch Routing.Op
open Rule30.Plan.Packed (pack pack_bit)
set_option Elab.async false

def drift (n : Nat) := 1010*n
def span (n : Nat) := 909*n
def moveBy (x : Row) (n : Nat) := Two.Feedback.Five.Guarded.after x (drift n) (span n)

def Stocked (x : Row) (n : Nat) := ∀ i : Int,
  -406-↑(span n)≤i → i< -406 → x i=stock 0 i

variable {x y : Row} {q : State} {k : Key} {n : Nat}

theorem stock_move (n t : Nat) (j : Int) :
    stock (drift n+t) (j-↑(span n))=stock t j := by
  unfold stock drift span
  exact bit.same (by omega)

theorem Stocked.shared (s : Stocked x n) (t : Nat) (i : Int) (lo : -406-↑(span n)≤i) :
    frame x t i=frame (shield x) t i := by
  refine Ruler.same (a:=-406-↑(span n)) ?_ t i lo
  intro j hj
  rw [shield]
  split
  · exact s _ hj (by omega)
  rfl

private theorem periodic {t : Nat} {b : Int}
    (h : Lane .right x (t+drift n) (b-↑(span n))) :
    Lane .right (shift x (-↑(span n))) t b := by
  refine ⟨?_,Stride.head ?_,?_⟩
  · have e := h.1
    unfold Aligned drift span at *
    omega
  · intro i hi
    rw [shift,show b+↑i+ -↑(span n)=b-↑(span n)+↑i by omega]
    exact h.2.1.1 i hi
  intro j hj
  rw [shift,h.early _ (by omega),Bool.false_and,Bool.xor_false,Nat.add_comm,
    ←Int.sub_eq_add_neg,stock_move]

theorem clean (a : Arrival x q) (n : Nat) :
    Clean (shield x) 0 (drift n+edge q) (-404-↑(span n)) := by
  have b := (a.1.right (101*n)).2
  intro t ht j hj
  by_cases lt : t<edge q
  · exact a.2 _ lt j (by omega)
  have e := b (t-edge q) (by unfold drift at ht;omega) (j+404)
    (by unfold span at hj;unfold leadIn;omega)
  rw [move,shift,show j+404+ -404=j by omega,←Ruler.add,show edge q+(t-edge q)=t by omega] at e
  rw [e,Nat.zero_add,stock,stock]
  exact bit.same (by omega)

theorem covered (a : Arrival x q) (s : Stocked x n) :
    shield (moveBy x n)=moveBy (shield x) n := by
  funext i
  rw [shield,moveBy,moveBy,Two.Feedback.Five.Guarded.after,Two.Feedback.Five.Guarded.after,shift,shift]
  split
  · rw [clean a n _ (by unfold edge;omega) _ (by omega),Nat.zero_add,
      ←Int.sub_eq_add_neg,←Nat.add_zero (drift n),stock_move]
  exact s.shared _ _ (by omega)

theorem arrive (a : Arrival x q) (s : Stocked x n) : Arrival (moveBy x n) q := by
  unfold Arrival
  rw [covered a s,moveBy,Two.Feedback.Five.Guarded.after]
  constructor
  · have z := (a.1.right (101*n)).1
    rw [show 10*(101*n)=drift n by unfold drift;omega,
      show (-5:Int)+↑(leadIn q)-9*↑(101*n:Nat)= -5+↑(leadIn q)-↑(span n) by unfold span;omega] at z
    have r := periodic z
    rw [move,←Ruler.add,Nat.add_comm (edge q)] at r
    rw [move,←Ruler.add]
    rw [show shift (shift (frame (shield x) (drift n+edge q)) (-↑(span n))) (-404)=
      shift (shift (frame (shield x) (drift n+edge q)) (-404)) (-↑(span n))
      by funext i;rw [shift,shift,shift,shift];congr 1;omega]
    exact r
  intro t lt j hj
  rw [move,shift,←Ruler.add,clean a n _ (by omega) _ (by omega),Nat.zero_add,Nat.zero_add,
    ←Int.sub_eq_add_neg,stock_move]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Glide
