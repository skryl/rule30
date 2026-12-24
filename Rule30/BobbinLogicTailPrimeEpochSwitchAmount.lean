import Rule30.BobbinLogicTailPrimeEpochSwitchContext

/-!
Split the count at any width m into a finite operand x and a natural
operand y. The correction to the high part is one bit from the first
physical cycle. It makes the low bit of y visible at one physical site
at all times, up to a constant sign. Every x and every positive y
can be loaded independently.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
namespace Field.Pair.Prime.Epoch.Half.Memory.Switch.Register.Split
open Ruler.Tapped.Flow (Digital)

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

abbrev Signals := Ruler.Tapped.Flow.Bits

def phase (m n : Nat) := n%2^m

def bias (f : Signals) (m x : Nat) := f x m ^^ f 0 m

def amount (f : Signals) (m n : Nat) := n/2^m+(bias f m (phase m n)).toNat

def setting (f : Signals) (m x y : Nat) := x+2^m*(y-(bias f m x).toNat)

abbrev State := Nat × Nat

def view (f : Signals) (m n : Nat) : State := (phase m n,amount f m n)

def display (m : Nat) (v : State) : Nat → Bool :=
  fun j => if j<m then v.1.testBit j else v.2.testBit (j-m)

def content (f : Signals) (m : Nat) : Signals := fun n => display m (view f m n)

variable {m n x y : Nat} {f : Signals}

theorem below (m n : Nat) : phase m n<2^m := Nat.mod_lt _ (Nat.two_pow_pos m)

theorem lower (m n : Nat) : Arithmetic.Agree m (logical (phase m n)) (logical n) := by
  intro j l
  simp [logical,phase,Nat.testBit_mod_two_pow,l]

theorem cycle (f : Signals) (m n j : Nat) :
    view f m (n+2^m*j)=(phase m n,amount f m n+j) := by
  unfold view amount phase
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (Nat.two_pow_pos m)]
  congr 1
  omega

/-- The lower constraint also permits zero whenever its required
    bias is zero. Every positive y satisfies it for every x. -/
theorem load (f : Signals) (hx : x<2^m) (hy : (bias f m x).toNat≤y) :
    view f m (setting f m x y)=(x,y) := by
  rw [setting,cycle,amount,phase,Nat.div_eq_of_lt hx,Nat.mod_eq_of_lt hx]
  congr 1
  omega

theorem independent (f : Signals) (hx : x<2^m) (hy : 0<y) :
    0<setting f m x y ∧ view f m (setting f m x y)=(x,y) := by
  have b : (bias f m x).toNat≤y := by cases bias f m x <;> simp <;> omega
  refine ⟨?_,load f hx b⟩
  by_cases e : x=0
  · subst x
    simpa [setting,bias] using Nat.mul_pos (Nat.two_pow_pos m) hy
  unfold setting
  omega

theorem content_digits (f : Signals) (m : Nat) : Digital (content f m) := by
  intro j n
  by_cases l : j<m
  · have a := lower m (n+2^j) j l
    have b := lower m n j l
    dsimp only [logical] at a b
    simp only [content,display,view,if_pos l,a,b]
    rw [Nat.add_comm]
    exact Nat.testBit_two_pow_add_eq n j
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  rw [content,content,Nat.pow_add,cycle,display,display,if_neg l,if_neg l,
    Nat.add_sub_cancel_left]
  change (amount f m n+2^k).testBit k=(!(amount f m n).testBit k)
  rw [Nat.add_comm]
  exact Nat.testBit_two_pow_add_eq _ _

private theorem upwards (p : Digital f) (hx : x<2^m) (q : Nat) :
    (amount f m (x+2^m*q)).testBit 0=bias f m (x+2^m*q) := by
  induction q with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,amount,phase,Nat.div_eq_of_lt hx,
      Nat.mod_eq_of_lt hx,Nat.zero_add]
    exact (show ∀b : Bool,b.toNat.testBit 0=b by decide) _
  | succ q ih =>
    have e := congrArg Prod.snd (cycle f m (x+2^m*q) 1)
    simp only [view,Nat.mul_one] at e
    rw [Nat.mul_succ,←Nat.add_assoc,e,Nat.add_comm]
    rw [show 1=2^0 by rfl,Nat.testBit_two_pow_add_eq,ih,bias,bias,p]
    exact (show ∀a b : Bool,(!(a ^^ b))=((!a) ^^ b) by decide) _ _

/-- One literal site reports the parity of the high operand. -/
theorem visible (p : Digital f) (m n : Nat) :
    (amount f m n).testBit 0=(f n m ^^ f 0 m) := by
  have e := upwards p (below m n) (n/2^m)
  rwa [phase,Nat.mod_add_div] at e

end Field.Pair.Prime.Epoch.Half.Memory.Switch.Register.Split
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
