import Rule30.CouplerStripeBankFeed

/-! A single high on ray 11 announces the first comparison. At that tick the other rail is the negative answer. A tick later both weak and strict comparisons are raw cells. -/
namespace Rule30.WriteChain.Bank
open Duplex (Bits Code First date)
open Rule30.Coupler
open Coupler.Stripe (ray Tail)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

structure Pulse (x : Row) (t : Nat) (s : Bits) : Prop where
  waiting : ∀j<t,ports x j=Dock.pair
  fire : ports x t=(!s.1,true)
  read : ports x (t+1)=(s.1,s.1 && !s.2)

variable {p : Code} {t k : Nat} {x : Row} {s : Bits}

theorem pulse (y : Row) (g : p 0=Dock.pair) (h : First (Relay.tail p 0) k)
    (e : 15+t=date k+2) :
    Pulse (join p y) t (p (0+1+k)) := by
  have u := Relay.write h
  rw [g] at u
  constructor
  · intro j b
    rw [rails]
    have a := Splice.history h (15+j) (by unfold Splice.writeTime;omega)
    rw [g,steady] at a
    exact a
  · rw [rails,e]
    rw [u.first,u.complement.1]
    simp [Dock.pair]
  · rw [rails,←Nat.add_assoc,e]
    rw [u.parity,u.second]
    simp [Dock.pair]

theorem Pulse.unique (h : Pulse x t s) (j : Nat) (l : j≤t) :
    ray x j 11=true ↔ j=t := by
  rcases Nat.eq_or_lt_of_le l with e|b
  · subst j
    exact ⟨fun _ => rfl, fun _ => (Prod.mk.inj h.fire).2⟩
  have v : ray x j 11=false := (Prod.mk.inj (h.waiting j b)).2
  rw [v]
  simp [Nat.ne_of_lt b]

end Rule30.WriteChain.Bank
