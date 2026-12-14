import Rule30.DualPorts
import Rule30.RingAddition

/-!
The full adder uses the two earlier command cells and one fresh raw
literal. Its carry is the second command of the next instruction.
The first command there is the complement of the sum. A second copy
of the sum is available without inversion at offset nine.
-/
namespace Rule30.Twin.Dual

open RingScan

theorem literal_action {p : Program} {k : Nat} {m : Mode} {x : Bool}
    (s : Pair) (h : Nat) (a : p k=m.op x) :
    view p s h k (m.site k)=x := by
  rw [Mode.site,instruction _ _ _ _ _ m.fits,a,m.raw]

theorem sum_lane (s : Pair) : label s 9=(!s.a) := by
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;> decide

theorem raw_sum (p : Program) (s : Pair) (h k : Nat) :
    view p s h (k+1) (address (k+1)+9)=(!(eval p s (k+1)).a) := by
  have e : address (k+1)+40≤width h (6*(k+1)) := enough h (k+1) 0 (by omega)
  rw [seen _ _ _ _ _ (by omega),assembled _ _ _ _ (by decide),sum_lane]

namespace Adder

def plan (a b : Tape) (n : Nat) := List.ofFn (fun i : Fin (2*n) =>
  if i.val%2=0 then Mode.first.op (a (i.val/2)) else Mode.add.op (b (i.val/2)))

def sequence (a b : Tape) (n : Nat) := jobs (plan a b n)
def start (c : Bool) : Pair := ⟨false,c⟩
def carry (a b : Tape) (c : Bool) := Add.carry (Add.binary a b) c

def result (a b : Tape) (n : Nat) (c : Bool) (k : Nat) :=
  view (sequence a b n) (start c) 0 (2*k+2) (address (2*k+2)+9)

def overflow (a b : Tape) (n : Nat) (c : Bool) :=
  view (sequence a b n) (start c) 0 (2*n) (address (2*n)+32)

variable (a b : Tape) (n : Nat) (c : Bool) (k : Nat)

theorem load (u : k<n) : sequence a b n (2*k)=Mode.first.op (a k) := by
  rw [sequence,before_end _ _ (by simp [plan];omega)]
  simp [plan,show 2*k%2=0 by omega,show 2*k/2=k by omega]

theorem compute (u : k<n) : sequence a b n (2*k+1)=Mode.add.op (b k) := by
  rw [sequence,before_end _ _ (by simp [plan];omega)]
  simp [plan,show (2*k+1)%2=1 by omega,show (2*k+1)/2=k by omega]

theorem inputs (u : k<n) :
    view (sequence a b n) (start c) 0 (2*k) (Mode.first.site (2*k))=a k ∧
    view (sequence a b n) (start c) 0 (2*k+1) (Mode.add.site (2*k+1))=b k :=
  ⟨literal_action _ _ (load _ _ _ _ u),literal_action _ _ (compute _ _ _ _ u)⟩

theorem stored (u : k≤n) :
    (eval (sequence a b n) (start c) (2*k)).b=carry a b c k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : k<n := by omega
    rw [show 2*(k+1)=2*k+1+1 by omega,eval,eval,compute _ _ _ _ h,load _ _ _ _ h]
    dsimp only [Mode.op]
    rw [ih (by omega)]
    rw [carry,Add.carry,Add.binary,(Add.arithmetic _ _ _).2.1]
    rfl

theorem live (u : k<n) :
    ports (view (sequence a b n) (start c) 0 (2*k+1)) (address (2*k+1))=
      ⟨a k,carry a b c k⟩ := by
  rw [value,eval,load _ _ _ _ u]
  exact congrArg (Pair.mk (a k)) (stored a b n c k (by omega))

theorem correct (u : k<n) :
    result a b n c k=(Add.binary a b k).sum (carry a b c k) := by
  rw [result,show 2*k+2=2*k+1+1 by omega,raw_sum,eval,eval,compute _ _ _ _ u,
    load _ _ _ _ u]
  simp only [Mode.op,Bool.not_not,stored _ _ _ _ _ (Nat.le_of_lt u),
    Add.binary,Add.digit,Add.Cell.sum]
  cases a k <;> cases b k <;> cases carry a b c k <;> rfl

theorem last : overflow a b n c=carry a b c n := by
  have e := congrArg Pair.b (value (sequence a b n) (start c) 0 (2*n))
  exact e.trans (stored _ _ _ _ _ (Nat.le_refl _))

theorem total :
    Add.value a n+Add.value b n+c.toNat=
      Add.value (result a b n c) n+2^n*(overflow a b n c).toNat := by
  rw [last]
  exact Add.total (correct a b n c)

end Adder
end Rule30.Twin.Dual
