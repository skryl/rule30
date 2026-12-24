import Rule30.CouplerStripeDockCarrier

/-! No message gives infinitely many complete default countdowns
on the same ordinary row. Inserting a high arbitrarily far east leaves
all earlier turns intact and changes the selected exit. -/
namespace Rule30.WriteChain.Dock
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near)
open Splice (pin steps arm pause clock drive writeTime result aligned source span)
open Strip
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

theorem marked (r : Bits) (a : Nat) :
    First (Relay.tail (emit r a) 0) (a+1) := by
  refine ⟨by omega,?_,?_⟩
  · intro j l
    rw [Relay.tail,emit,if_neg (by omega),decide_eq_false (by omega)]
  rw [Relay.tail,emit,if_neg (by omega),decide_eq_true (by omega)]
  simp [Active]

theorem silent (r : Bits) (m t : Nat) (l : 6≤t) :
    flag (field (quiet r) m) m t=false := by
  rw [reads]
  exact Relay.silent (p:=quiet r) (i:=0)
    (fun j e => if_neg (by omega)) _ l

theorem always (r : Bits) (m u : Nat) (l : 14≤u) :
    Ready (field (quiet r) m) r m u := by
  refine ⟨west _ _,l,?_⟩
  have h := wait (m:=m) (marked r u)
  have e : Near (field (emit r u) m) (field (quiet r) m) (remote m u-1) := by
    intro j b
    rw [one,if_neg (by omega)]
  intro t a
  have d := h.drives t (by unfold writeTime date;omega)
  simp only [ray,offset] at d ⊢
  rw [e.after t _ (by unfold remote;omega),e.after t _ (by unfold remote;omega)] at d
  exact d

variable {r : Bits} {m N : Nat}

theorem defaults (p : Period r m N) (j : Nat) :
    Countdown (current (field (quiet r) m) (shift N j)) m (old r) := by
  have h := always r m (turn N (j+1)) (Nat.le_add_right _ _)
  have a := order p (Nat.lt_succ_self j)
  have b : Prepared (current (field (quiet r) m) (shift N j)) m :=
    h.returns p j (Nat.le_of_lt a)
  rw [←preceding h p (Nat.lt_succ_self j)]
  exact b.free

theorem triggered (p : Period r m N) (q : Nat) :
    Turns (field (emit r (N*q)) m) m N q r (true,false) := by
  let v := emit r (N*q)
  have g : First (Relay.tail v 0) (slot N q) := marked _ _
  have s := execute g (show Period (v 0) m N from p)
  have a : v (0+1+slot N q)=(true,false) := by
    unfold v slot
    rw [emit,if_neg (by omega),decide_eq_true (by omega)]
  rw [a] at s
  exact s

end Rule30.WriteChain.Dock
