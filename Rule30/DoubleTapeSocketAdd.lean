import Rule30.DoubleTapeSocketRestore

/-! Arbitrary precision. Read the low digit directly and the upper
base-four digits complemented. On geometric zero a unit leaves the
signed operand and enters this counter. The last raw carry detects
overflow. Complementing the entire counter gives subtraction. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Socket.Transfer
open Ruler
open Direction.Cascade (Digit Train mirrored)
set_option Elab.async false

def amount (d : Digit) (ds : List Digit) :=
  d.val+4*mirrored (Direction.Cascade.value ds) ds.length

def opening (x : Row) (k : Nat) :=
  value x+4*mirrored (Direction.Cascade.opening (frame x 5930) 166 k) k

def closing (x : Row) (k : Nat) :=
  value (frame x 5922)+4*mirrored (Direction.Cascade.closing (frame x 5930) 166 k) k

def overflow (x : Row) (k : Nat) :=
  Direction.Cascade.last (frame x 5930) 166 k

def Add (x : Row) (k b : Nat) (hit : Bool) :=
  Direction.second (frame x 24)=1 ∧ frame x 5911 200=hit ∧
    Direction.second (frame x 5922)=1-hit.toNat ∧
    opening x k=b ∧ closing x k+4^(k+1)*(overflow x k).toNat=b+hit.toNat ∧
    overflow x k=(hit && decide (b+1=4^(k+1)))

variable {x : Row} {m n b k : Nat} {d : Digit} {ds : List Digit} {hit : Bool}

private theorem off (p : Prop) [Decidable p] : false=decide p ↔ ¬p := by
  rw [eq_comm,decide_eq_false_iff_not]

private theorem on (p : Prop) [Decidable p] : true=decide p ↔ p := by
  rw [eq_comm,decide_eq_true_iff]

private theorem balance (L a c i z : Nat) (h q r : Bool) (pos : 0<L)
    (ha : a<L) (hi : i<4) (low : z=(i+h.toNat)%4)
    (carry : q=(h && decide (i=3))) (term : r=(q && decide (a=0)))
    (high : c+q.toNat=a+L*r.toNat) :
    z+4*(L-1-c)+L*4*r.toNat=i+4*(L-1-a)+h.toNat ∧
      r=(h && decide (i+4*(L-1-a)+1=L*4)) := by
  cases h <;> cases q <;> cases r <;>
    simp only [and_true,Bool.false_and,Bool.true_and,Bool.toNat_true,Bool.toNat_false,
      Nat.mul_one,Nat.mul_zero,Bool.false_eq_true,Bool.true_eq_false,reduceCtorEq,
      off,on,decide_eq_true_eq,decide_eq_false_iff_not] at * <;> omega

theorem Active.add (f : Active x d ds n) (le : m≤n) :
    Add (frame x (period ds.length*m)) ds.length (amount d ds) (decide (m=n)) := by
  obtain ⟨a,old,test,new,low,carry,_,train⟩ := f.foreground le
  obtain ⟨start,term,high⟩ := train.correct
  rw [test] at new low carry
  refine ⟨old,test,new,?_,?_⟩
  · rw [opening,a,start,amount]
  rw [closing,overflow,amount,mirrored,mirrored,Nat.pow_succ]
  exact balance _ _ _ _ _ _ _ _ (Nat.pow_pos (by decide)) (Direction.Cascade.value.lt ds)
    d.isLt low carry term high

def first (b : Nat) : Digit := ⟨b%4,by omega⟩
def rest (b k : Nat) := Direction.Cascade.digits (mirrored (b/4) k) k

def install (b k n : Nat) := launch (first b) (rest b k) n

theorem rest.length (b k : Nat) : (rest b k).length=k :=
  Direction.Cascade.digits.length _ _

theorem amount.correct (small : b<4^(k+1)) : amount (first b) (rest b k)=b := by
  have pos : 0<4^k := Nat.pow_pos (by decide)
  rw [Nat.pow_succ] at small
  rw [amount,rest.length,rest,Direction.Cascade.digits.valueOf]
  · unfold first mirrored
    dsimp only
    omega
  unfold mirrored;omega

theorem install.run (small : b<4^(k+1)) (n : Nat) :
    let x := install b k n
    Rhythm.Core x (station k) ∧
    (∀ i, i≤scale k*n → value (frame x (129280*i))=(b%4+3*i)%4) ∧
    ∀ m≤n, Add (frame x (period k*m)) k b (decide (m=n)) := by
  have f := launch.active (first b) (rest b k) n
  have core := launch.core (first b) (rest b k) n
  rw [rest.length] at core
  refine ⟨core,?_,?_⟩
  · intro i hi
    exact f.subclock i (by rw [rest.length];exact hi)
  intro m le
  have eq := f.add le
  rw [amount.correct small,rest.length] at eq
  exact eq

theorem Add.subtract (f : Add x k b hit) (small : b<4^(k+1)) :
    let w := mirrored b (k+1)
    mirrored (closing x k) (k+1)+hit.toNat=w+4^(k+1)*(overflow x k).toNat ∧
      overflow x k=(hit && decide (w=0)) := by
  obtain ⟨_,_,_,_,eq,o⟩ := f
  have comp (l b z : Nat) (r h : Bool) (small : b<l) (eq : z+l*r.toNat=b+h.toNat)
      (o : r=(h && decide (b+1=l))) :
      l-1-z+h.toNat=l-1-b+l*r.toNat ∧ r=(h && decide (l-1-b=0)) := by
    cases h <;> cases r <;>
      simp only [and_true,Bool.false_and,Bool.true_and,Bool.toNat_true,Bool.toNat_false,
        Nat.mul_one,Nat.mul_zero,reduceCtorEq,off,on,
        decide_eq_true_eq,decide_eq_false_iff_not] at * <;> omega
  exact comp _ _ _ _ _ small eq o

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Socket.Transfer
