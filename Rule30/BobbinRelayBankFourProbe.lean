import Rule30.BobbinRelayBankFourOrbit

/-!
Expose the conditional part of every older transfer. A fixed probe
chooses the other high-input branch. The same probe a second time
restores the previous answers. A fresh subsequent high operand can
then choose either of the earlier readings in the unmodified orbit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Bank.Four
open Pulse
set_option Elab.async false

theorem neutral (p : Op) : product idOp p = p ∧ product p idOp = p := by
  rcases p with ⟨a,b,c⟩
  decide +revert +kernel

theorem associative (p q r : Op) :
    product (product p q) r = product p (product q r) := by
  apply faithful
  intro s
  rw [compose,compose,compose,compose]

def inverse (p : Op) : Op := (p.1,p.2.1 ^^ (p.2.2 && p.1),p.2.2)

theorem cancellation (p : Op) :
    product (inverse p) p=idOp ∧ product p (inverse p)=idOp := by
  rcases p with ⟨a,b,c⟩
  decide +revert +kernel

theorem multiply (w : Tape) (i d k : Nat) :
    fold w i (d+k) = product (fold w i d) (fold w (i+d) k) := by
  induction d generalizing i with
  | zero =>
    rw [Nat.zero_add,Nat.add_zero,fold.eq_1,(neutral _).1]
  | succ d ih =>
    rw [show d+1+k=d+k+1 by omega,fold.eq_2 w i,fold.eq_2 w i,ih,
      associative,show i+1+d=i+(d+1) by omega]

def test : Op := (true,false,false)

def glimpsed (x : Row) (w : Tape) (i n : Nat) : Op :=
  let p := read x w i n
  let q := read x w i (n+1)
  (p.1,p.2,p.2 ^^ q.2)

/-- At date n+1 all the lower-address results have received the test
signal. Together the two physical rows determine the entire suffix
action on *all four* possible states. -/
theorem exposed (w : Tape) (x : Row) {i n : Nat} (le : i ≤ n)
    (h : w (n+1) = test)
    (before : read x w i n=answer w i n)
    (after : read x w i (n+1)=answer w i (n+1)) :
    glimpsed x w i n = fold w i (n+1-i) := by
  unfold glimpsed
  simp only [before,after,answer]
  rw [show n+1+1-i=n+1-i+1 by omega,multiply w i (n+1-i) 1,compose,
    show i+(n+1-i)=n+1 by omega,fold.eq_2 w (n+1),fold.eq_1, (neutral _).2,h]
  generalize fold w i (n+1-i) = g
  rcases g with ⟨a,b,c⟩
  decide +revert +kernel

theorem restore (w : Tape) {i n : Nat} (le : i ≤ n)
    (p : w (n+1)=test) (q : w (n+2)=test) :
    fold w i (n+2+1-i) = fold w i (n+1-i) := by
  rw [show n+2+1-i=n+1-i+2 by omega,multiply w i (n+1-i) 2,
    show i+(n+1-i)=n+1 by omega,fold.eq_2 w (n+1),fold.eq_2 w (n+2),fold.eq_1,
    p,q]
  exact (neutral _).2

def Reads (x : Row) (w : Tape) (m : Nat) :=
  ∀ i n, i ≤ n → n ≤ m → read x w i n=answer w i n

theorem select (w : Tape) (x : Row) {i n : Nat} (le : i ≤ n)
    (p : w (n+1)=test) (q : w (n+2)=test) (verified : Reads x w (n+3)) :
    let old := raw x w i n
    let other := raw x w i (n+1)
    let fresh := read x w (n+3) (n+3)
    raw x w i (n+2) = old ∧
    (raw x w i (n+3)).2 = (fresh.2 ^^ (if fresh.1 then other.2 else old.2)) := by
  have e (j k : Nat) (l : j ≤ k) (r : k ≤ n+3) :
      raw x w j k = bits (answer w j k) := by
    rw [← verified j k l r,read,Deck.read,unpack]
  dsimp only
  rw [e i (n+2) (by omega) (by omega),e i n le (by omega),
    e i (n+3) (by omega) (by omega),e i (n+1) (by omega) (by omega),
    verified (n+3) (n+3) (by omega) (by omega)]
  unfold answer
  rw [show n+3+1-i=n+2+1-i+1 by omega,multiply w i (n+2+1-i) 1,
    show i+(n+2+1-i)=n+3 by omega,restore w le p q,
    show n+1+1-i=n+1-i+1 by omega,multiply w i (n+1-i) 1,
    show i+(n+1-i)=n+1 by omega,fold.eq_2 w (n+1),fold.eq_1, (neutral _).2,p,
    show n+3+1-(n+3)=1 by omega,compose,compose]
  generalize fold w i (n+1-i)=g
  generalize act (fold w (n+3) 1) (false,false)=s
  rcases g with ⟨a,b,c⟩
  rcases s with ⟨d,e⟩
  decide +revert +kernel

end Rule30.ForwardLoom.Bobbin.Relay.Bank.Four
