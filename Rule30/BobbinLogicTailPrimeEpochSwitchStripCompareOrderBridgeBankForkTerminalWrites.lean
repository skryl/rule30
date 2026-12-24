import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalContacts

/-! The physical commands recur at all later visits. On the
short address they select XOR and hold or clear. On the middle
address they select invert or clear. The last address inverts
on its selected branch. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal
open Carrier (ray)

variable {x : Row}

theorem operate {t k : Nat} {a b : Bool} (g : pair x t k=(a,b)) :
    ray x (t+1) (↑(k+2))=localRule a b (ray x t (↑(k+2))) := by
  rw [pair,Prod.mk.injEq] at g
  rw [Carrier.advance,show (↑(k+2):Int)-2=↑k by omega,
    show (↑(k+2):Int)-1=↑(k+1) by omega,g.1,g.2]

theorem shortWrites (h : Ready x) (r : Nat) :
    ray x (2+visit r) 527724=((!first x) ^^ ray x (1+visit r) 527724) ∧
    ray x (4+visit r) 527724=((!first x) && ray x (3+visit r) 527724) := by
  obtain ⟨q,p⟩ := shortPulse h r
  have a := operate q
  have b := operate p
  rw [show 1+visit r+1=2+visit r by omega] at a
  rw [show 3+visit r+1=4+visit r by omega] at b
  exact ⟨a,b.trans ((show ∀u v : Bool,localRule u u v=((!u) && v) by decide) _ _)⟩

theorem middleWrite (h : Ready x) (f : first x=true) (r : Nat) :
    ray x (5+visit r) 634886=((!second x) && !ray x (4+visit r) 634886) := by
  have a := operate (midPulse h f r)
  rw [show 4+visit r+1=5+visit r by omega] at a
  exact a.trans ((show ∀u v : Bool,localRule true u v=((!u) && !v) by decide) _ _)

theorem longWrite (h : Ready x) (f : first x=true) (e : second x=true) (r : Nat) :
    ray x (6+visit r) 645655=(!ray x (5+visit r) 645655) := by
  have a := operate (longPulse h f e r)
  rw [show 5+visit r+1=6+visit r by omega] at a
  exact a.trans ((show ∀v : Bool,localRule true false v=(!v) by decide) _)

theorem controls (a b c d : Bool) (r : Nat) :
    let x := input a b c d
    ray x (2+visit r) 527724=((a || b) ^^ ray x (1+visit r) 527724) ∧
    ray x (4+visit r) 527724=((a || b) && ray x (3+visit r) 527724) ∧
    ((a || b)=false →
      ray x (5+visit r) 634886=((!(c && d)) && !ray x (4+visit r) 634886)) ∧
    ((a || b)=false → (c && d)=true →
      ray x (6+visit r) 645655=(!ray x (5+visit r) 645655)) := by
  have h := configured a b c d
  obtain ⟨f,e⟩ := values a b c d
  have s := shortWrites h r
  rw [f,Bool.not_not] at s
  refine ⟨s.1,s.2,?_,?_⟩
  · intro g
    have m := middleWrite h (by rw [f,g];rfl) r
    rwa [e] at m
  intro g j
  exact longWrite h (by rw [f,g];rfl) (e.trans j) r

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal
