import Rule30.DoubleRelaySigned

/-! An arbitrary-width bank chooses its direction solely from the
incoming packet. Numeric values use the same binary convention in
all three cases. -/
namespace Rule30.Two.SignedRelay
open Routing.Op

def bit (a : Nat) := decide (a%2=1)
def bank (a : Nat) : Nat → Row → Row
  | 0,y => y
  | k+1,y => load (bit a) (bank (a/2) k y)

def visit (x : Row) (k : Nat) : Row := fun i => run x (5*k) (i-5*k)
def amount (f : Row → Bool) (x : Row) : Nat → Nat
  | 0 => 0
  | k+1 => (f x).toNat+2*amount f (next x) k

def Move.minus (m : Move) : Nat := if m=.down then 1 else 0
def Move.plus (m : Move) : Nat := if m=.up then 1 else 0
def Move.out (m : Move) (a k : Nat) :=
  match m with
  | .down => if a=0 then Move.down else Move.stay
  | .stay => Move.stay
  | .up => if a+1=2^k then Move.up else Move.stay

def Move.action (m : Move) (a : Nat) := a+m.plus-m.minus
def Move.rejected (m : Move) (a : Nat) := decide (m=.down) && decide (a=0)
def failure (x : Row) (k : Nat) := visit x k 1
def output (x : Row) (k : Nat) := if failure x k then 0 else amount written x k

theorem visitZero (x : Row) : visit x 0=x := by funext i;simp [visit,run]

theorem visitStep (x : Row) (k : Nat) : visit x (k+1)=visit (next x) k := by
  funext i
  unfold visit next
  rw [Recurrent.translate,←run_add,show 5*(k+1)=5+5*k by omega]
  congr 1;omega

private theorem unit (m : Move) (d : Bool) :
    (m.write d).toNat+m.minus+2*(m.carry d).plus=d.toNat+m.plus+2*(m.carry d).minus := by
  cases m <;> cases d <;> decide

theorem split (a : Nat) : (bit a).toNat+2*(a/2)=a := by
  by_cases h : a%2=1 <;> simp [bit,h] <;> omega

private theorem transport (m : Move) (a k : Nat) :
    (m.carry (bit a)).out (a/2) k=m.out a (k+1) := by
  cases m <;> by_cases e : a%2=1 <;>
    simp [Move.out,Move.carry,bit,e,Nat.pow_succ] <;>
    split <;> first | rfl | omega | (split <;> first | rfl | omega)

def Armed (x : Row) (a k : Nat) (y : Row) (m : Move) :=
  LeftEq x (bank a k y) ∧ Signal x m

variable {x y : Row} {a k : Nat} {m : Move}

theorem Armed.first (h : Armed x a (k+1) y m) :
    read x=bit a ∧ written x=m.write (bit a) ∧
    Armed (next x) (a/2) k y (m.carry (bit a)) :=
  advance (d:=bit a) (y:=bank (a/2) k y) h.1 h.2

theorem Armed.reverse (h : Armed x a (k+1) y m) :
    let z := Recurrent.toggle x (-1)
    read z=(!bit a) ∧ written z=m.write (!bit a) ∧
      Armed (next z) (a/2) k y (m.carry (!bit a)) := by
  obtain ⟨u,p⟩ := SignedRelay.reverse (d:=bit a) (y:=bank (a/2) k y) h.1 h.2
  exact advance u p

theorem Armed.run (h : Armed x a k y m) (l : a<2^k) :
    amount read x k=a ∧
    amount written x k+m.minus+2^k*(m.out a k).plus=a+m.plus+2^k*(m.out a k).minus ∧
    LeftEq (visit x k) y ∧ Signal (visit x k) (m.out a k) := by
  induction k generalizing x a m with
  | zero =>
    rw [Nat.pow_zero] at l
    have e : a=0 := by omega
    subst a
    have f : m.out 0 0=m := by cases m <;> rfl
    rw [amount,amount,visitZero,f,Nat.pow_zero,Nat.one_mul,Nat.one_mul]
    exact ⟨rfl,by omega,h⟩
  | succ k ih =>
    obtain ⟨u,p,r⟩ := h.first
    rw [Nat.pow_succ] at l
    obtain ⟨b,e,f⟩ := ih r ((Nat.div_lt_iff_lt_mul (by decide)).mpr l)
    rw [transport] at e f
    rw [amount,amount,visitStep,u,p,b,Nat.pow_succ]
    have j (v : Nat) : 2^k*2*v=2*(2^k*v) := by rw [Nat.mul_comm (2^k),Nat.mul_assoc]
    rw [j,j]
    have g := unit m (bit a)
    have v := split a
    exact ⟨v,by omega,f⟩

theorem Armed.natural (h : Armed x a k y m) (l : a<2^k) (room : m=.up → a+1<2^k) :
    amount read x k=a ∧ output x k=m.action a ∧ failure x k=m.rejected a ∧
    LeftEq (visit x k) y ∧ Signal (visit x k) (m.out a k) := by
  obtain ⟨u,p,b,t⟩ := h.run l
  have f : failure x k=m.rejected a := by
    rw [failure,t.test]
    cases m with
    | down => by_cases z : a=0 <;> simp [Move.out,Move.rejected,z]
    | stay => rfl
    | up => by_cases e : a+1=2^k <;> simp [Move.out,Move.rejected,e]
  refine ⟨u,?_,f,b,t⟩
  rw [output,f]
  cases m with
  | down =>
    by_cases z : a=0 <;> simp [Move.action,Move.out,Move.plus,Move.minus,Move.rejected,z] at p ⊢ <;> omega
  | stay => simp [Move.action,Move.out,Move.plus,Move.minus,Move.rejected] at p ⊢;exact p
  | up =>
    have e := Nat.ne_of_lt (room rfl)
    simp [Move.action,Move.out,Move.plus,Move.minus,Move.rejected,e] at p ⊢
    exact p

end Rule30.Two.SignedRelay
