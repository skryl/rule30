import Rule30.CouplerStripeSelectBankVoteFlowTick

/-! A constant right-moving bit forces zeros farther east.
A permanent high to the east therefore bounds the wait at every
new gate, even for an arbitrary western half-line. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Flow
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right

def Beacon (x : Row) (j : Int) := ∀t : Nat,right x t j=true

def Flat (x : Row) (i : Int) (t n : Nat) (a : Bool) :=
  ∀u : Nat,u≤n → right x (t+u) i=a

variable {x : Row} {i j : Int} {t n : Nat} {a : Bool}

theorem nextZero (h : Flat x i t (n+1) a) : Flat x (i+1) t n false := by
  intro u l
  have e := h (u+1) (by omega)
  rw [←Nat.add_assoc,Switch.Register.advance,h u (by omega)] at e
  exact (show ∀a b c : Bool,(a ^^ (b || c))=a → b=false by decide) _ _ _ e

theorem forced (h : Flat x i t (n+1) a) : right x t (i+↑(n+1:Nat))=false := by
  induction n generalizing i a with
  | zero => exact nextZero h 0 (Nat.le_refl _)
  | succ n ih =>
    rw [show i+↑(n+1+1:Nat)=i+1+↑(n+1:Nat) by omega]
    exact ih (nextZero h)

theorem eventual (h : Beacon x j) (l : i+1<j) (t : Nat) :
    ∃d : Nat,d≤(j-i-1).toNat ∧ right x (t+d) (i+1)=false := by
  by_cases e : ∃d : Nat,d≤(j-i-1).toNat ∧ right x (t+d) (i+1)=false
  · exact e
  let n := (j-i-2).toNat
  have f : Flat x (i+1) t (n+1) true := by
    intro u r
    cases g : right x (t+u) (i+1) with
    | true => rfl
    | false => exact False.elim (e ⟨u,by unfold n at r;omega,g⟩)
  have v := forced f
  rw [show i+1+↑(n+1:Nat)=j by unfold n;omega,h t] at v
  contradiction

theorem inherits (h : Beacon x j) {y : Row} (s : Shared i y x) (l : i≤j) :
    Beacon y j := fun t => (s.after t _ l).trans (h t)

end Rule30.WriteChain.Select.Bank.Vote.Flow
