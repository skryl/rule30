import Rule30.CouplerStripeSelectBankLatchReuse
import Rule30.CouplerStripeSelectBankLatchCount
import Rule30.CouplerStripeSelectBankLatchOdd

/-! For each receiver four fixed tables give its local
ternary instruction from the current lower latches alone. The
tables are properties of the orbit. They remain valid at all
settled dates. -/
namespace Rule30.WriteChain.Select.Bank.Latch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Rule30.WriteChain.Bank.Degree (Word parity)
open Cascade (index settledAt)
attribute [local irreducible] Carrier.ray index

def epoch (x : Row) (s i : Nat) := 4*settledAt x s i

def instruction (x : Row) (s i d : Nat) : Word → Bool × Bool :=
  policy x s i (epoch x s i+d)

def effect (x : Row) (s i d : Nat) (w : Word) := (instruction x s i d w).2

variable {x : Row} {s t i d : Nat} {w v : Word}

theorem below (e : ∀r,r<i → w r=v r) :
    instruction x s i d w=instruction x s i d v := by
  rw [instruction,policy,policy,dependsOn _ _ _ _ _ _ e]

theorem full (h : Installed x s) (i : Nat) :
    ∃d,d<4 ∧ parity i (effect x s i d)=true :=
  odd h (n:=i) (t:=epoch x s i) (by unfold epoch;omega)

theorem active (h : Installed x s) (l : settledAt x s i≤t)
    (p : t%4=d) (e : ∀r,r<i → stored x s t r=w r) :
    action x (index x s i) t=instruction x s i d w := by
  obtain ⟨a,_,b⟩ := bound x s (epoch x s i+d) w i
  have g : settledAt x s i≤epoch x s i+d := by unfold epoch;omega
  exact invariant h l (Nat.le_trans g a) (by unfold epoch at b ⊢;omega)
    (fun r z => (e r z).trans (chosen h g w z).symm)

theorem applyAt (h : Installed x s) (l : settledAt x s i≤t)
    (p : t%4=d) (e : ∀r,r<i → stored x s t r=w r) :
    stored x s (t+1) i=(stored x s t i ^^ effect x s i d w) := by
  have g := live h i
  rw [stored,stored,clock g.active (by unfold settledAt at l;omega),effect,←active h l p e]
  rfl

theorem updateAll (h : Installed x s) (l : settledAt x s i≤t) :
    action x (index x s i) t=instruction x s i (t%4) (stored x s t) ∧
    stored x s (t+1) i=(stored x s t i ^^ effect x s i (t%4) (stored x s t)) :=
  ⟨active h l rfl (fun _ _ => rfl),applyAt h l rfl (fun _ _ => rfl)⟩

end Rule30.WriteChain.Select.Bank.Latch
