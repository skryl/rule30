import Rule30.WatchHeadSlots

/-!
An occupied slot contributes its index to the first amount.
A fixed signed adjustment allows arbitrary initial amounts and
independent choices of all higher occupancy bits.
-/
namespace Rule30.HeadSlots

def priceFrom (a x : Nat) : Nat :=
  if x=0 then 0 else (if x%2=1 then a else 0)+priceFrom (a+1) (x/2)
termination_by x
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

def price := priceFrom 0
def origin (u w : Nat) := if w≤u then 2*(u-w) else 2*(w-u)+1
def plus (n : Nat) := if n%2=0 then n/2 else 0
def minus (n : Nat) := if n%2=1 then n/2 else 0

theorem split (a x : Nat) :
    priceFrom a x=(if x%2=1 then a else 0)+priceFrom (a+1) (x/2) := by
  by_cases e : x=0
  · subst x
    rw [priceFrom,if_pos rfl,show 0/2=0 by decide,priceFrom]
    simp
  rw [priceFrom,if_neg e]

theorem fee {i m x : Nat} (a : Nat) (h : x+1=2^i*(2*m+1)) :
    priceFrom a (x+2^i)=priceFrom a x+(a+i) := by
  induction i generalizing x a with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul] at h
    rw [split a (x+2^0),split a x,if_pos (by simp;omega),if_neg (by omega),
      show (x+2^0)/2=x/2 by simp;omega]
    omega
  | succ i ih =>
    have t : x+1=2*(2^i*(2*m+1)) := by
      rw [h,Nat.pow_succ,Nat.mul_comm (2^i) 2,Nat.mul_assoc]
    have g := ih (x:=x/2) (a+1) (by omega)
    rw [split a (x+2^(i+1)),split a x,Nat.pow_succ,if_pos (by omega),if_pos (by omega),
      show (x+2^i*2)/2=x/2+2^i by omega,g]
    omega

theorem charge (x : Nat) : price (x+2^free x)=price x+free x := by
  obtain ⟨m,h⟩ := index x
  simpa only [Nat.zero_add] using fee 0 h

theorem offset (u w : Nat) : w+plus (origin u w)=u+minus (origin u w) := by
  unfold origin plus minus
  split <;> split <;> split <;> omega

end Rule30.HeadSlots
