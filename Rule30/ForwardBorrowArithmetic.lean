import Rule30.ForwardBorrowClock

/-!
With the second cell of each loaded pair set, the first cells perform
a conditional binary decrement. The outgoing borrow distinguishes
zero exactly. The value equations are about the literal cells at the
ordered dates in ForwardBorrowClock, for every word width.
-/
namespace Rule30.Twin.Dual.Borrow
open RingScan
open Storage (Script select)

def word (p : Script) (i : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => (p i).a.toNat+2*word p (i+1) k

def Guard (p : Script) (i k : Nat) := ∀ j,i≤j → j<i+k → (p j).b=true

def borrow (x : Tape) (n i : Nat) := (!signal x n i).toNat

variable {p : Script} {i k : Nat}

theorem valid (p : Script) (i k : Nat) : word p i k<2^k := by
  induction k generalizing i with
  | zero => simp [word]
  | succ k ih =>
    rw [word,Nat.pow_succ]
    have := ih (i+1)
    cases (p i).a <;> simp <;> omega

theorem low_bit (s : Bool) (d : Pair) (a : d.b=true) :
    (update s d).a.toNat+(!s).toNat=d.a.toNat+2*(!select s d).toNat := by
  rcases d with ⟨b,c⟩
  change c=true at a
  subst c
  cases s <;> cases b <;> decide

theorem send (s : Bool) (d : Pair) (a : d.b=true) : select s d=(s || d.a) := by
  cases s <;> simp [select,a]

variable (h : Pair) (p : Script) (n : Nat)

theorem block_balance (a : Guard p i k) :
    word (result (seed h p) n) i k+borrow (seed h p) n i=
      word p i k+2^k*borrow (seed h p) n (i+k) := by
  induction k generalizing i with
  | zero => simp [word]
  | succ k ih =>
    have q := ih (i:=i+1) (fun j _ _ => a j (by omega) (by omega))
    have r : (result (seed h p) n i).a.toNat+borrow (seed h p) n i=
        (p i).a.toNat+2*borrow (seed h p) n (i+1) := by
      rw [counted,borrow,borrow,seen,seen,decision]
      exact low_bit _ _ (a i (by omega) (by omega))
    rw [word,word,Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc,
      show i+(k+1)=i+1+k by omega]
    omega

theorem physical_balance (a : Guard p i k) :
    let x := seed h p
    word (result x n) i k+borrow x n i=word (input x n) i k+2^k*borrow x n (i+k) := by
  have z : input (seed h p) n=p := funext (measured h p n)
  dsimp only
  rw [z,block_balance h p n a]

theorem underflow (a : Guard p i k) :
    let x := seed h p
    signal x n (i+k)=false ↔ signal x n i=false ∧ word (input x n) i k=0 := by
  have q := physical_balance h p n a
  have u := valid (result (seed h p) n) i k
  have v := valid (input (seed h p) n) i k
  dsimp only [borrow] at q ⊢
  cases z : signal (seed h p) n (i+k) <;> cases w : signal (seed h p) n i <;>
    rw [z,w] at q <;> simp at q ⊢ <;> omega

theorem no_change (a : Guard p i k) (t : 0<k) :
    let x := seed h p
    word (result x n) i k=word (input x n) i k ↔ signal x n i=true := by
  have q := physical_balance h p n a
  have r := underflow h p n a
  have u : k<2^k := Nat.lt_two_pow_self
  dsimp only [borrow] at q r ⊢
  cases z : signal (seed h p) n (i+k) <;> cases w : signal (seed h p) n i <;>
    rw [z,w] at q r <;> simp at q r ⊢ <;> omega

theorem held (a : Guard p i k) (t : signal (seed h p) n i=true) :
    ∀ j,i≤j → j<i+k → result (seed h p) n j=input (seed h p) n j := by
  intro j l u
  have b := underflow h p n (i:=i) (k:=j-i) (fun r _ _ => a r (by omega) (by omega))
  dsimp only at b
  rw [Nat.add_sub_of_le l,t] at b
  have f : signal (seed h p) n j=true := by simpa using b
  rw [seen] at f
  rw [counted,measured,f];rfl

/-- Above a resolved borrow, all remaining pairs are preserved. -/
theorem above (a : Guard p i k) (j : Nat) (l : i≤j) (u : j<i+k) (t : (p j).a=true) :
    ∀ r,j<r → r<i+k → result (seed h p) n r=input (seed h p) n r := by
  have b : signal (seed h p) n (j+1)=true := by
    rw [incoming,measured,send _ _ (a j l u),t,Bool.or_true]
  exact fun r m w => held h p n (i:=j+1) (k:=i+k-(j+1))
    (fun _ _ _ => a _ (by omega) (by omega)) b r m (by omega)

end Rule30.Twin.Dual.Borrow
