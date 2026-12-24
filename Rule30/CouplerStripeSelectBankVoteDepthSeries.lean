import Rule30.CouplerStripeSelectBankVoteDepthRoute

/-! Each return spaced by four periods used here brings the same record
to another scan. Its physical output is transported to the next
input with one polarity fixed for the whole infinite sequence. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Depth
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

def atVisit (x : Row) (m n : Nat) := right x (date m n)

structure Series (x : Row) (p : Bool) (m k : Nat) (a b : Bool) : Prop where
  bound : k≤period m
  scan : ∀n : Nat,Scan (atVisit x m n) p k a
  separated : ∀n : Nat,date m n+k+3<date m (n+1)
  carries : ∀n : Nat,Carries (right (atVisit x m n) (k+3)) k (rest m k) b
  feeds : ∀n : Nat,data (atVisit x m (n+1)) k=(ray (atVisit x m n) (k+3) 5 ^^ b)
  used : ∀n : Nat,ray (atVisit x m (n+1)) k (-1)=bit (ray (atVisit x m n) (k+3) 5 ^^ b) k

variable {x : Row} {p a b : Bool} {m k : Nat}

theorem series (l : k≤period m) (g : Gap (field p m) k a)
    (s : Shared (slot k+1) x (base p)) : Series x p m k a (label p m k) := by
  have h (n : Nat) : Scan (atVisit x m n) p k a := localScan g (same g s n)
  have r (n : Nat) : Carries (right (atVisit x m n) (k+3)) k (rest m k) (label p m k) :=
    transport l (same g s n)
  have u : k+3<4*period m := by have := g.size;omega
  have v (n : Nat) :
      data (atVisit x m (n+1)) k=(ray (atVisit x m n) (k+3) 5 ^^ label p m k) := by
    have z := r n (right (atVisit x m n) (k+3)) (fun _ _ => rfl)
    rw [←Switch.Register.add,show k+3+rest m k=4*period m by unfold rest;omega,
      (h n).written,←(h n).emitted] at z
    rw [atVisit,tickDate,Switch.Register.add]
    exact z
  refine ⟨l,h,?_,r,v,?_⟩
  · intro n
    rw [tickDate]
    omega
  intro n
  rw [(h (n+1)).fetched,v]

theorem progression (h : Series x p m k a b) (n : Nat) :
    data (atVisit x m (n+1)) k=(data (atVisit x m n) k ^^ p ^^ a ^^ b) := by
  rw [h.feeds,(h.scan n).emitted,result]

theorem twice (h : Series x p m k a b) (n : Nat) :
    data (atVisit x m (n+2)) k=data (atVisit x m n) k := by
  rw [progression h (n+1),progression h n]
  exact (show ∀u p a b : Bool,((u ^^ p ^^ a ^^ b) ^^ p ^^ a ^^ b)=u by decide) _ _ _ _

end Rule30.WriteChain.Select.Bank.Vote.Depth
