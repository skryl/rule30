import Rule30.CouplerStripeSelectBankRelayMode

/-! A high pulse resets the receiver mode. Every half-period
contains such a pulse, so the same mode recurs under each further
half-period shift after the first reset. -/
namespace Rule30.WriteChain.Select.Bank.Relay
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Quartet (Source)
open Strip.Head.Train.Compare.Order.Bridge.Bank

variable {x : Row} {s i j p h u v : Nat}

theorem high (g : Source x s j h) :
    ∃u,s≤u ∧ u<s+h ∧ feed x u j=true := by
  apply Classical.byContradiction
  intro bad
  have e (u : Nat) (l : s≤u) (b : u<s+h) : ray x u (↑j-2)=false := by
    cases r : ray x u (↑j-2)
    · rfl
    exact False.elim (bad ⟨_,l,b,r⟩)
  have f (u : Nat) (l : s≤u) (b : u≤s+h) : ray x u j=ray x s j := by
    induction l with
    | refl => rfl
    | step a ih =>
      rw [Carrier.advance,g.zero _ a,e _ a (by omega),localRule,
        Bool.false_xor,Bool.false_or,ih (by omega)]
  have m := f (s+h) (by omega) (by omega)
  rw [g.flips s (Nat.le_refl _)] at m
  exact (show ∀r : Bool,(!r)≠r by decide) _ m

theorem lock (a : Rail.Pair x s i j p h) (g : Source x s j h)
    (l : s+h≤u) : mode x j (u+h)=mode x j u := by
  obtain ⟨b,c,r,f⟩ := high g
  have e (u : Nat) (l : s≤u) : feed x (u+h) j=feed x u j :=
    (a.right u l).lower _ (by omega)
  have z : b+1≤u := by omega
  clear l
  induction z with
  | refl =>
    rw [show b+1+h=b+h+1 by omega,modeStep g (by omega),modeStep g (by omega),
      e _ c,f]
    simp
  | step d ih =>
    rename_i t
    have et : b+1≤t := d
    rw [show t+1+h=t+h+1 by omega,modeStep g (by omega),modeStep g (by omega),
      e _ (by omega),ih]

theorem lockMany (a : Rail.Pair x s i j p h) (g : Source x s j h)
    (l : s+h≤u) (k : Nat) : mode x j (u+h*k)=mode x j u := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,lock a g (by omega),ih]

theorem retain (a : Rail.Pair x s i j p h) (g : Source x s j h)
    (l : s+h≤u) (e : mode x j u=mode x j (u+p))
    (b : Rail.choices p h v) (k : Nat) :
    mode x j (u+(v+(h+h)*k))=mode x j u := by
  rw [Nat.add_mul,←Nat.mul_add,←Nat.add_assoc,lockMany a g (by omega)]
  rcases b with f|f|f|f
  · rw [f,Nat.add_zero]
  · rw [f,e]
  · rw [f,lock a g l]
  rw [f,←Nat.add_assoc,lock a g (by omega),e]

end Rule30.WriteChain.Select.Bank.Relay
