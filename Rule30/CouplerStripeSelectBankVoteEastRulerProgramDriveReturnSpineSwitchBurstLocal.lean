import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchBurstCode
import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchLong

/-! Physical interpretation of the packed truth table.
At each launch only a finite band immediately to the
east of the source must be blank. Farther sites are free. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Burst
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right Shared Cycle)
attribute [local irreducible] cell Switch.Register.right


open Plan.Packed (pack pack_bit pack_lt)

def guard (x : Row) (t : Nat) (o : Int) (n : Nat) :=
  ∀i : Int,o<i → i≤o+2*↑n → right x t i=false

def word (x : Row) (t : Nat) (o : Int) :=
  pack (fun i => right x t (o-9+↑i)) 10

def read (x : Row) (t : Nat) (o : Int) (d : Nat) := right x t (o-↑d)

def first (x : Row) (t : Nat) (o : Int) :=
  let b := read x t o
  hit (b 0) (b 1) (b 2)

def second (x : Row) (t : Nat) (o : Int) :=
  let b := read x t o
  later (b 0) (b 1) (b 2) (b 3) (b 4) (b 5)

variable {x : Row} {o : Int} {t n j d k : Nat} {b : Bool}

theorem within (x : Row) (t : Nat) (o : Int) : word x t o<1024 := pack_lt _ _

theorem bit (x : Row) (t : Nat) (o : Int) (d : Nat) (l : d≤9) :
    (word x t o).testBit (9-d)=read x t o d := by
  rw [word,pack_bit,decide_eq_true (by omega),Bool.true_and,read,
    show o-9+↑(9-d:Nat)=o-↑d by omega]

theorem good (x : Row) (t : Nat) (o : Int) :
    Good (word x t o) := verified ⟨_,within x t o⟩

theorem command (x : Row) (t : Nat) (o : Int) :
    fire (word x t o)=first x t o ∧ again (word x t o)=second x t o := by
  have q := bit x t o
  have e₀ := q 0 (by decide)
  have e₁ := q 1 (by decide)
  have e₂ := q 2 (by decide)
  have e₃ := q 3 (by decide)
  have e₄ := q 4 (by decide)
  have e₅ := q 5 (by decide)
  simp only [Nat.reduceSub] at e₀ e₁ e₂ e₃ e₄ e₅
  rw [fire,again,e₀,e₁,e₂,e₃,e₄,e₅]
  exact ⟨rfl,rfl⟩

theorem evolve (h : guard x t o n) (q : j+2*k≤9+2*n) :
    right x (t+k) (o-9+↑j)=(walk (word x t o) k).testBit j := by
  induction k generalizing j with
  | zero =>
    rw [Nat.add_zero,walk,word,pack_bit]
    by_cases w : j<10
    · rw [decide_eq_true w,Bool.true_and]
    rw [decide_eq_false w,Bool.false_and,h _ (by omega) (by omega)]
  | succ k ih =>
    rw [←Nat.add_assoc,Switch.Register.advance,walk,hop,Nat.testBit_xor,Nat.testBit_or,
      Nat.testBit_shiftRight,Nat.testBit_shiftRight,
      show o-9+↑j+1=o-9+↑(1+j:Nat) by omega,show o-9+↑j+2=o-9+↑(2+j:Nat) by omega,
      ih (by omega),ih (by omega),ih (by omega)]

structure Effect (x : Row) (t : Nat) (o : Int) (k d : Nat) (b : Bool) : Prop where
  update : read x (t+k) o d=(read x t o d ^^ b)
  restored : ∀e,e<d → read x (t+k) o e=read x t o e

theorem shown (h : guard x t o n) (q : k≤n) (l : d≤9)
    (e : Same (word x t o) k (9-d) b) : Effect x t o k d b := by
  have r (a : Nat) (y : a≤d) :
      read x (t+k) o a=(read x t o a ^^ (decide (d-a=0) && b)) := by
    have z := congrArg (fun v : Nat => v.testBit (d-a)) e
    dsimp only at z
    rw [Nat.testBit_shiftRight,Nat.testBit_xor,Nat.testBit_shiftRight,
      Nat.testBit_bool_to_nat,show 9-d+(d-a)=9-a by omega,bit _ _ _ _ (by omega)] at z
    rw [read,show o-↑a=o-9+↑(9-a:Nat) by omega,evolve h (by omega)]
    exact z
  exact ⟨by simpa using r d (Nat.le_refl _),fun a w => by
    rw [r a (by omega),decide_eq_false (by omega),Bool.false_and,Bool.xor_false]⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Burst
