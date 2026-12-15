import Rule30.DoubleTapeDirection

/-! Arithmetic on a fixed group of physical rays. All operations below
use ordinary forward Rule 30. The lower continuation is unrestricted. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction
open Ruler

def Window (x : Row) (v : Nat) := v<32768 ∧ Fits x 186 15 v ∧ ∀ j≥201, x j=stock 0 j

def Device (x : Row) (p q r t s : Bool) := Window x (word p q r t s)

def input (p q r t s : Bool) : Row := fun j =>
  if 186≤j ∧ j<201 then (word p q r t s).testBit (j-186).toNat else stock 0 j

variable {x : Row} {v : Nat} {p q r t s : Bool}

set_option maxHeartbeats 4000000 in
private theorem upperBits (i : Fin 202) :
    stock 0 (201+i.val)=stockWord.testBit i.val := by
  decide +revert +kernel

private theorem chunk (h : Window x v) :
    Window (frame x 101) (evolve (v ||| (stockWord <<< 15)) 101 &&& 32767) := by
  let w := v ||| (stockWord <<< 15)
  let y : Row := fun j => w.testBit (j-186).toNat
  have packed : Packed y 186 w := by
    intro i
    unfold y
    rw [show (186+(i:Int)-186).toNat=i by omega]
  have eq (j : Int) (lo : 186≤j) (hi : j<403) : x j=y j := by
    let i := (j-186).toNat
    change x j=w.testBit i
    rw [show w=v ||| (stockWord <<< 15) by rfl,Nat.testBit_or,Nat.testBit_shiftLeft]
    by_cases small : i<15
    · rw [decide_eq_false (by omega : ¬15≤i),Bool.false_and,Bool.or_false]
      have e := h.2.1 i small
      rwa [show (186:Int)+i=j by unfold i;omega] at e
    have high : 201≤j := by unfold i at small;omega
    have bound : v<2^i := Nat.lt_of_lt_of_le h.1
      (Nat.pow_le_pow_right (by decide : 0<2) (show 15≤i by omega))
    rw [h.2.2 _ high,decide_eq_true (by omega : 15≤i),Bool.true_and,
      Nat.testBit_lt_two_pow bound,Bool.false_or]
    have e := upperBits ⟨i-15,by unfold i;omega⟩
    dsimp only at e
    rwa [show (201:Int)+↑(i-15:Nat)=j by unfold i;omega] at e
  refine ⟨Nat.lt_succ_of_le Nat.and_le_right,?_,?_⟩
  · intro i hi
    have a : frame x 101 (186+i)=frame y 101 (186+i) :=
      light_cone fun j low high => eq j (by omega) (by omega)
    rw [a,packed.after 101 i,Nat.testBit_and,show 32767=Rule30.Plan.Packed.ones 15 by rfl,
      Rule30.Plan.Packed.ones_bit,decide_eq_true hi,Bool.and_true]
  intro j hj
  rw [Ruler.same h.2.2 101 j hj,phase,stock,stock]
  exact bit.same (by omega)

private theorem runChunks (h : Window x v) (k : Nat) :
    Window (frame x (101*k)) (advance v k) := by
  induction k generalizing v x with
  | zero => rw [Nat.mul_zero,Ruler.origin,advance];exact h
  | succ k ih =>
    rw [show 101*(k+1)=101+101*k by omega,add,advance]
    exact ih (chunk h)

theorem install (p q r t s : Bool) : Device (input p q r t s) p q r t s := by
  refine ⟨?_,?_,?_⟩
  · cases p <;> cases q <;> cases r <;> cases t <;> cases s <;> decide
  · intro i hi
    rw [input,if_pos (by omega),show (186+(i:Int)-186).toNat=i by omega]
  intro j hj
  exact if_neg (by omega)

/-- P, Q, R, T and S are unencoded single bits. -/
theorem Device.bits (h : Device x p q r t s) :
    x 196=p ∧ x 189=q ∧ x 188=r ∧ x 187=t ∧ x 186=s := by
  have truth (a b c d e : Bool) : (word a b c d e).testBit 10=a ∧
      (word a b c d e).testBit 3=b ∧ (word a b c d e).testBit 2=c ∧
      (word a b c d e).testBit 1=d ∧ (word a b c d e).testBit 0=e := by
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide
  obtain ⟨a,b,c,d,e⟩ := truth p q r t s
  exact ⟨(h.2.1 10 (by decide)).trans a,(h.2.1 3 (by decide)).trans b,
    (h.2.1 2 (by decide)).trans c,(h.2.1 1 (by decide)).trans d,
    (h.2.1 0 (by decide)).trans e⟩

theorem Device.gate (h : Device x p q r t s) :
    frame x 4040 188=(r ^^ (p && q)) :=
  ((runChunks h 40).2.1 2 (by decide)).trans (Direction.gate _ _ _ _ _)

theorem Device.next (h : Device x p q r t s) :
    Device (frame x 16160) p (!q) (r ^^ (p == q)) (t ^^ p) (s ^^ fire p q r t) := by
  have a := runChunks h 160
  rw [table] at a
  exact a

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction
