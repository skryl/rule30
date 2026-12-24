import Rule30.CouplerStripeSelectBankLatchMachine

/-! Every lower latch is an essential operand for the
local toggle, with other simultaneous lower latch values fixed.
These witnesses occur for either old target on the same orbit. -/
namespace Rule30.WriteChain.Select.Bank.Latch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Rule30.WriteChain.Bank.Degree (Word parity sameExcept each)
open Strip.Head.Train.Compare.Order.Bridge.Bank.Relay (slot)
open Cascade (index settledAt)
attribute [local irreducible] Carrier.ray index

def Trial (x : Row) (s i t d : Nat) (w : Word) (r : Bool) :=
  t%4=d ∧
  (∀a,a<i → stored x s t a=w a ∧ Previous x (index x s a) (interval a) t (w a)) ∧
  Previous x (index x s i) (interval i) t r ∧
  Frame x (index x s i) (interval i) t r (instruction x s i d w)

variable {x : Row} {s i t d : Nat}

theorem every (h : Installed x s) (l : due x s (i+1)≤t)
    (p : t%4=d) (w : Word) (r : Bool) :
    ∃u,t≤u ∧ u<t+interval (i+1) ∧ Trial x s i u d w r := by
  let u := pick x s t (slot w i r) (i+1)
  obtain ⟨a,b,c⟩ : t≤u ∧ u<t+interval (i+1) ∧ u%4=t%4 := bound _ _ _ _ _
  have g : settledAt x s (i+1)≤t := by unfold due at l;omega
  have m (v : Nat) (f : v<i+1) : stored x s u v=slot w i r v := chosen h g _ f
  have y : stored x s u i=r := (m i (by omega)).trans (if_neg (Nat.lt_irrefl _))
  have k (v : Nat) (f : v<i) : stored x s u v=w v :=
    (m v (by omega)).trans (if_pos f)
  have e : due x s i≤u := Nat.le_trans (past h l (Nat.le_succ _)) a
  have o : settledAt x s i≤u := by unfold due at e;omega
  refine ⟨u,a,b,c.trans p,?_,?_,frame (live h i) o y (active h o (c.trans p) k)⟩
  · intro v z
    refine ⟨k v z,?_⟩
    rw [←k v z]
    exact storedBefore h (past h e (by omega))
  rw [←y]
  exact storedBefore h e

theorem sensitive (h : Installed x s) (i : Nat) :
    ∃d,d<4 ∧ parity i (effect x s i d)=true ∧
    ∀a,a<i → ∃w z : Word,sameExcept i a w z ∧ w a≠z a ∧
      effect x s i d w≠effect x s i d z ∧
      ∀r t,due x s (i+1)≤t → t%4=d → ∃u v,
        t≤u ∧ u<t+interval (i+1) ∧ t≤v ∧ v<t+interval (i+1) ∧
        Trial x s i u d w r ∧ Trial x s i v d z r ∧
        stored x s (u+1) i≠stored x s (v+1) i := by
  obtain ⟨d,b,p⟩ := full h i
  refine ⟨d,b,p,fun a l => ?_⟩
  obtain ⟨w,z,g,u,m⟩ := each _ _ p a l
  refine ⟨w,z,g,u,m,fun r t e k => ?_⟩
  obtain ⟨f,a₁,a₂,y⟩ := every h e k w r
  obtain ⟨q,b₁,b₂,c⟩ := every h e k z r
  refine ⟨f,q,a₁,a₂,b₁,b₂,y,c,?_⟩
  rw [stored,stored,y.2.2.2.written,c.2.2.2.written]
  exact fun f => m (Bool.xor_right_inj.mp f)

end Rule30.WriteChain.Select.Bank.Latch
