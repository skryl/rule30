import Rule30.CouplerStripeSelectBankRelayResult

/-! A local event is a 01 followed by a pair of copies,
the high marker and the next use of the command. Select the first
such event strictly after a given contact. -/
namespace Rule30.WriteChain.Select.Bank.Cascade
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Quartet (Source)
open Relay (Fire Emits)

def Stamp (x : Row) (j t : Nat) := Fire x j t (ray x t j)

instance (x : Row) (j t : Nat) : Decidable (Stamp x j t) := by
  unfold Stamp Fire Visit Command
  infer_instance

def First (x : Row) (j t v : Nat) :=
  t<v ∧ Stamp x j v ∧ ∀r,t<r → Stamp x j r → v≤r

def seek (x : Row) (j : Nat) : Nat → Nat → Nat
  | t,0 => t+1
  | t,k+1 => if Stamp x j (t+1) then t+1 else seek x j (t+1) k

variable {x : Row} {s j t u v w k P : Nat} {q : Bool}

theorem stamp (h : Fire x j t q) : Stamp x j t := by
  unfold Stamp
  have r : ray x t j=q := h.1.1
  rwa [r]

theorem pair (h : Stamp x j t) : flag x j t := h.1.2.1

theorem actual (g : Source x s j P) (l : s≤t) : Stamp x j t ↔ flag x j t :=
  ⟨pair,fun a => Relay.fire g l a rfl⟩

theorem unique (a : First x j t v) (b : First x j t w) : v=w :=
  Nat.le_antisymm (a.2.2 _ b.1 b.2.1) (b.2.2 _ a.1 a.2.1)

theorem ordered (a : First x j t v) (b : First x j u w) (l : t≤u) : v≤w :=
  a.2.2 _ (Nat.lt_of_le_of_lt l b.1) b.2.1

theorem emits (a : Emits x j t v q) : First x j t v := by
  refine ⟨a.1,stamp a.2.1,fun r l h => ?_⟩
  exact Nat.le_of_not_lt (fun e => a.2.2 r l e (pair h))

theorem search (h : ∃v,t<v ∧ v≤t+k ∧ Stamp x j v) :
    First x j t (seek x j t k) := by
  induction k generalizing t with
  | zero => obtain ⟨v,l,d,_⟩ := h; omega
  | succ k ih =>
    rw [seek]
    split
    · exact ⟨by omega,by assumption,fun _ e _ => e⟩
    rename_i e
    obtain ⟨v,l,d,a⟩ := h
    have g : t+1≠v := fun y => e (y.symm ▸ a)
    have f := ih (t:=t+1) ⟨v,by omega,by omega,a⟩
    refine ⟨Nat.lt_trans (by omega) f.1,f.2.1,fun r b c => ?_⟩
    have w : t+1≠r := fun y => e (y.symm ▸ c)
    exact f.2.2 _ (by omega) c

theorem shifted (e : ∀y,t<y → (Stamp x j (y+P) ↔ Stamp x j y))
    (a : First x j t v) : First x j (t+P) (v+P) := by
  refine ⟨Nat.add_lt_add_right a.1 _,(e _ a.1).mpr a.2.1,?_⟩
  intro r l b
  have i : t<r-P := by omega
  have h := a.2.2 _ i ((e _ i).mp (by rwa [Nat.sub_add_cancel (by omega)]))
  omega

end Rule30.WriteChain.Select.Bank.Cascade
