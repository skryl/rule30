import Rule30.CouplerStripeSelectBankResponseReset
import Rule30.CouplerStripeSelectBankResponsePeriod

/-! One full period of the change stream determines every
later input pulse after a reset. The two tap addresses and the two
time origins need not coincide. -/
namespace Rule30.WriteChain.Select.Bank.Response
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Quartet.Signal (Prefix)

attribute [local irreducible] Carrier.ray

variable {x y : Row} {a b j k p s t u : Nat}

def Same (x y : Row) (s t j k u p : Nat) :=
  ∀v,u≤v → v<u+p → changed x j p (s+v)=changed y k p (t+v)

theorem extend (h : Live x a j p) (g : Live y b k p)
    (c : a+p≤s+u) (d : b+p≤t+u) (e : Same x y s t j k u p)
    (v : Nat) (l : u≤v) : changed x j p (s+v)=changed y k p (t+v) := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    by_cases m : v<u+p
    · exact e _ l m
    have z := h.positive
    have f := ih (v-p) (by omega) (by omega)
    rw [show s+v=s+(v-p)+p by omega,show t+v=t+(v-p)+p by omega,
      invariant h (by omega),invariant g (by omega)]
    exact f

theorem line (h : Live x a j p) (g : Live y b k p)
    (c : a+p≤s+u) (d : b+p≤t+u) (e : Same x y s t j k u p) :
    ∃r,u≤r ∧ r≤u+p ∧ Prefix x y s t (↑j-1) (↑k-1) r := by
  have f := extend h g c d e
  obtain ⟨v,l,m,y₁⟩ := varies h (t:=s+u) (by omega)
  have y₂ : changed y k p (t+(v-s))≠changed y k p (t+(v-s)+1) := by
    rw [Nat.add_assoc,←f _ (by omega),←f _ (by omega),←Nat.add_assoc s,
      Nat.add_sub_of_le (by omega)]
    exact y₁
  have z (r : Nat) (q : v-s+1≤r) : Relay.mode x j (s+r)=Relay.mode y k (t+r) := by
    induction q with
    | refl =>
      rw [←Nat.add_assoc,←Nat.add_assoc,Nat.add_sub_of_le (by omega),
        reset h (by omega) y₁,reset g (by omega) y₂]
    | step b' ih =>
      rename_i n
      have lower : v-s+1≤n := b'
      rw [Nat.succ_eq_add_one,←Nat.add_assoc,←Nat.add_assoc,
        mode h (by omega),mode g (by omega),ih,Nat.add_assoc s,Nat.add_assoc t,
        f _ (by omega),f _ (by omega)]
  refine ⟨v-s+1,by omega,by omega,?_,?_⟩
  · intro i r
    rw [h.active.zero _ (by omega),g.active.zero _ (by omega)]
  intro i r
  rw [show (↑j:Int)-1-1=↑j-2 by omega,show (↑k:Int)-1-1=↑k-2 by omega]
  change Relay.feed x (s+i) j=Relay.feed y (t+i) k
  rw [decode h (by omega),decode g (by omega),z _ r,Nat.add_assoc s,Nat.add_assoc t,
    f _ (by omega),f _ (by omega)]

end Rule30.WriteChain.Select.Bank.Response
