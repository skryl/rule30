import Rule30.CouplerStripeSelectBankCycle

/-! The literal 01 pair marks a fresh write. A gap without
that pair would force the incoming address to alternate at every
tick, which cannot last through a complementary even displacement. -/
namespace Rule30.WriteChain.Select.Bank
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Quartet (Source)

def flag (x : Row) (j : Int) (t : Nat) := memory x j t=(false,true)

theorem rule (v : Pair) (b : Bool) :
    (step v b=(false,true) ↔ v≠(false,true) ∧ b=v.1) ∧
    (step v b≠(false,true) → (step v b).1=b) := by
  rcases v with ⟨a,d⟩
  decide +revert +kernel

variable {x : Row} {s P t : Nat} {j : Int}

theorem next (h : Source x s j P) (l : s≤t) :
    flag x j (t+1) ↔ ¬flag x j t ∧ address x j t=(memory x j t).1 := by
  rw [flag,update h l]
  exact (rule _ _).1

theorem track (h : Source x s j P) (l : s≤t) (g : ¬flag x j (t+1)) :
    (memory x j (t+1)).1=address x j t := by
  rw [flag,update h l] at g
  rw [update h l]
  exact (rule _ _).2 g

theorem change (h : Source x s j P) (l : s≤t)
    (g : ¬flag x j (t+1)) (e : ¬flag x j (t+2)) :
    address x j (t+1)=(!address x j t) := by
  have f : address x j (t+1)≠address x j t := by
    intro m
    exact e ((next h (t:=t+1) (by omega)).mpr ⟨g,m.trans (track h l g).symm⟩)
  exact (show ∀b c : Bool,b≠c → b=(!c) by decide) _ _ f

theorem found (h : Source x s j P) (l : s≤t) (a : P%2=0) :
    ∃u,t<u ∧ u≤t+P+1 ∧ flag x j u := by
  apply Classical.byContradiction
  intro bad
  have m (r : Nat) (c : r<P) : address x j (t+r+1)=(!address x j (t+r)) :=
    change h (by omega) (fun z => bad ⟨_,by omega,by omega,z⟩)
      (fun z => bad ⟨_,by omega,by omega,z⟩)
  have e (k : Nat) (u : 2*k≤P) : address x j (t+2*k)=address x j t := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show t+2*(k+1)=t+(2*k+1)+1 by omega,m _ (by omega),
        ←Nat.add_assoc,m _ (by omega),Bool.not_not,ih (by omega)]
  have z := e (P/2) (by omega)
  rw [show 2*(P/2)=P by omega,address,h.flips t l,address] at z
  exact (show ∀b : Bool,(!b)≠b by decide) _ z

theorem feedback (h : Source x s j P) (l : s≤t) :
    flag x j (t+2) ↔ ¬flag x j (t+1) ∧ ray x t (j-2)=false := by
  have a (g : ¬flag x j (t+1)) :
      address x j (t+1)=(memory x j (t+1)).1 ↔ ray x t (j-2)=false := by
    rw [track h l g,address,address,Carrier.advance,h.zero _ l,localRule,Bool.false_or]
    cases ray x t (j-2) <;> cases ray x t j <;> decide
  rw [show t+2=t+1+1 by omega,next h (by omega)]
  exact ⟨fun z => ⟨z.1,(a z.1).mp z.2⟩,fun z => ⟨z.1,(a z.1).mpr z.2⟩⟩

end Rule30.WriteChain.Select.Bank
