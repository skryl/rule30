import Rule30.CouplerStripeSelectBankVoteDepthScale

/-! Once the strict eastern tail is fixed, motion on the
payload cell is XOR by one fixed bit. It transports either
possible result, even with arbitrary changes farther west. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Depth
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right

def date (m n : Nat) := period m+4*period m*n

def rest (m k : Nat) := 4*period m-(k+3)

def label (p : Bool) (m k : Nat) :=
  data (right (field p m) (k+3)) k ^^ data (right (field p m) (4*period m)) k

def Carries (y : Row) (k w : Nat) (b : Bool) :=
  ∀z : Row,Shared (slot k+1) z y → data (right z w) k=(data z k ^^ b)

variable {p a : Bool} {k m : Nat} {x y : Row}

theorem tickDate (m n : Nat) : date m (n+1)=date m n+4*period m := by
  rw [date,date,Nat.mul_succ,←Nat.add_assoc]

theorem laterDate (m n : Nat) : date m n<date m (n+1) := by
  rw [tickDate]
  have h := positive m
  omega

theorem same (g : Gap (field p m) k a) (s : Shared (slot k+1) x (base p)) (n : Nat) :
    Shared (slot k+1) (right x (date m n)) (field p m) := by
  intro i l
  rw [s.after _ _ l,date,Nat.add_comm,Switch.Register.add,field]
  exact ((alignment g).times n).after (period m) _ l

theorem transport (l : k≤period m) (e : Shared (slot k+1) y (field p m)) :
    Carries (right y (k+3)) k (rest m k) (label p m k) := by
  intro z s
  have g : Shared (slot k+1) z (right (field p m) (k+3)) := fun i u =>
    (s i u).trans (e.after (k+3) i u)
  have b := Switch.Register.flip g (rest m k)
  rw [←Switch.Register.add,show k+3+rest m k=4*period m by unfold rest;have := positive m;omega] at b
  unfold data label
  exact (show ∀a b c d : Bool,(a ^^ b)=(c ^^ d) → a=(c ^^ (d ^^ b)) by decide) _ _ _ _ b

end Rule30.WriteChain.Select.Bank.Vote.Depth
