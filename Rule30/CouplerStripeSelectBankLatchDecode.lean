import Rule30.CouplerStripeSelectBankLatchCycle

/-! The ternary action (idle, hold, toggle) discards all
values of the register. Two consecutive actions still recover a
pulse exactly. One period gives the full later input stream. -/
namespace Rule30.WriteChain.Select.Bank.Latch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Response (Live)
open Quartet.Signal (Prefix)
attribute [local irreducible] Carrier.ray

def recover (a b : Bool × Bool) := if a.1 then a.2 else !b.1

variable {x y : Row} {s t j k p a b u : Nat}

theorem decode (h : Live x s j p) (l : s≤t) :
    Relay.feed x t j=recover (action x j t) (action x j (t+1)) := by
  rw [signal h.active l,signal h.active (by omega),Relay.modeStep h.active l]
  unfold recover
  dsimp only
  cases Relay.mode x j t <;> simp

def Same (x y : Row) (s t j k u p : Nat) :=
  ∀v,u≤v → v<u+p → action x j (s+v)=action y k (t+v)

theorem extend (h : Live x a j p) (g : Live y b k p)
    (c : a+p≤s+u) (d : b+p≤t+u) (e : Same x y s t j k u p)
    (v : Nat) (l : u≤v) : action x j (s+v)=action y k (t+v) := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    by_cases m : v<u+p
    · exact e _ l m
    have z := h.positive
    have f := ih (v-p) (by omega) (by omega)
    rw [show s+v=s+(v-p)+p by omega,show t+v=t+(v-p)+p by omega,
      repeats h (by omega),repeats g (by omega)]
    exact f

theorem line (h : Live x a j p) (g : Live y b k p)
    (c : a+p≤s+u) (d : b+p≤t+u) (e : Same x y s t j k u p) :
    Prefix x y s t (↑j-1) (↑k-1) u := by
  have f := extend h g c d e
  constructor
  · intro i r
    rw [h.active.zero _ (by omega),g.active.zero _ (by omega)]
  intro i r
  rw [show (↑j:Int)-1-1=↑j-2 by omega,show (↑k:Int)-1-1=↑k-2 by omega]
  change Relay.feed x (s+i) j=Relay.feed y (t+i) k
  rw [decode h (by omega),decode g (by omega),Nat.add_assoc s,Nat.add_assoc t,
    f _ (by omega),f _ (by omega)]

end Rule30.WriteChain.Select.Bank.Latch
