import Rule30.CouplerStripeSelectBankCascadeFold
import Rule30.CouplerStripeSelectBankCascadeCount

/-! A fixed truth table on lower outgoing bits controls the
net update between two trigger pulses. Odd parity forces every lower
bit to matter. No truth table is supplied to Rule 30. -/
namespace Rule30.WriteChain.Select.Bank.Cascade
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Rule30.WriteChain.Bank.Degree (Word Table parity essential each)

attribute [local irreducible] Carrier.ray first leave index

def base (x : Row) (s n : Nat) :=
  max (s+31) (settledAt x s n)+(3-max (s+31) (settledAt x s n)%4)

def table (x : Row) (s n : Nat) (f : Nat → Bool) (w : Word) :=
  delta f (pick x s (base x s n) w n)

variable {x : Row} {s n t u : Nat} {f : Nat → Bool}

theorem started (x : Row) (s n : Nat) :
    settledAt x s n≤base x s n ∧ s+31≤base x s n ∧ base x s n%4=3 := by
  unfold base
  omega

theorem finite (x : Row) (s n : Nat) (f : Nat → Bool) (w v : Word)
    (e : ∀i,i<n → w i=v i) : table x s n f w=table x s n f v := by
  rw [table,table,dependsOn _ _ _ _ _ _ e]

theorem odd (d : Flips x s n f) : parity n (table x s n f)=true := by
  have a := telescope x s (base x s n) n f
  rw [d _ (started _ _ _).1] at a
  exact a.trans ((show ∀r : Bool,(r ^^ !r)=true by decide) _)

theorem uses (d : Flips x s n f) (j : Nat) (l : j<n) :
    essential n j (table x s n f) := each n _ (odd d) j l

theorem decode (h : Loaded x s) (d : Flips x s n f) (l : settledAt x s n≤t)
    (p : t%4=3) (w : Word) (e : ∀i,i<n → issued x s t i=w i) :
    delta f t=table x s n f w := by
  obtain ⟨a,_,b⟩ := started x s n
  obtain ⟨v,_,k⟩ := bound x s (base x s n) w n
  exact invariant h d l (Nat.le_trans a v) (p.trans (k.trans b).symm)
    (fun i z => (e i z).trans (chosen h a w z).symm)

theorem applyTable (h : Loaded x s) (d : Flips x s n f) (l : settledAt x s n≤t)
    (p : t%4=3) : f (t+4)=(f t ^^ table x s n f (issued x s t)) := by
  rw [←decode h d l p _ (fun _ _ => rfl),delta,←Bool.xor_assoc,Bool.xor_self,Bool.false_xor]

theorem independent (h : Loaded x s) (d : Flips x s n f) (l : settledAt x s n≤t)
    (p : t%4=3) (w : Word) (r : Bool) :
    ∃u,t≤u ∧ u<t+interval (n+1) ∧ u%4=3 ∧ (∀i,i<n → issued x s u i=w i) ∧
      f u=r ∧ f (u+4)=(r ^^ table x s n f w) := by
  have g (u : Nat) (a : t≤u) (c : u%4=3)
      (e : ∀i,i<n → issued x s u i=w i) (y : f u=r) :
      f (u+4)=(r ^^ table x s n f w) := by
    rw [←decode h d (Nat.le_trans l a) c w e,delta,←y,←Bool.xor_assoc,
      Bool.xor_self,Bool.false_xor]
  let u := pick x s t w n
  obtain ⟨a,b,c⟩ : t≤u ∧ u<t+interval n ∧ u%4=t%4 := bound x s t w n
  have k (i : Nat) (z : i<n) : issued x s u i=w i := chosen h l w z
  by_cases e : f u=r
  · have b' : u<t+interval (n+1) := by rw [double];omega
    exact ⟨u,a,b',c.trans p,k,e,g _ a (c.trans p) k e⟩
  have m : interval n%4=0 := by
    unfold interval Strip.Head.Train.Compare.Order.Bridge.Bank.span
    omega
  have a' : t≤u+interval n := by omega
  have b' : u+interval n<t+interval (n+1) := by rw [double];omega
  have c' : (u+interval n)%4=3 := by omega
  have k' (i : Nat) (z : i<n) : issued x s (u+interval n) i=w i :=
    (lower h (Nat.le_trans l a) z).trans (k i z)
  have e' : f (u+interval n)=r :=
    (d u (Nat.le_trans l a)).trans ((show ∀a b : Bool,a≠b → (!a)=b by decide) _ _ e)
  exact ⟨_,a',b',c',k',e',g _ a' c' k' e'⟩

end Rule30.WriteChain.Select.Bank.Cascade
