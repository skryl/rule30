import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinActive

/-! A fixed location reads the phase bit and acts on its
current contents. Set phase one to clear it, or phase zero to
hold and then invert. Phase one also enables a later invert at
the farther address. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin
open Carrier (ray)
set_option maxHeartbeats 2000000

theorem phases : ∀q : Bool,
    proposed (ref q) 0 87865=(q,q) ∧
    proposed (ref q) 1 87865=(true,q) ∧
    proposed (ref q) 5 87865=(!q,false) := by decide +kernel

theorem farther : proposed (ref true) 6 229336=(true,false) := by decide +kernel

variable {q : Bool} {x : Row} {r : Nat}

theorem commands (h : Valid x q r) :
    pair x (delay r) 87865=(q,q) ∧
    pair x (delay r+1) 87865=(true,q) ∧
    pair x (delay r+5) 87865=(!q,false) := by
  have a : 87866<dest q := by cases q <;> decide
  obtain ⟨p,m,n⟩ := phases q
  exact ⟨receive (readAt h _ 0 (by decide) (by omega) (by decide))
      (readAt h _ 0 (by decide) a (by decide)) p,
    receive (readAt h _ 1 (by decide) (by omega) (by decide))
      (readAt h _ 1 (by decide) a (by decide)) m,
    receive (readAt h _ 5 (by decide) (by omega) (by decide))
      (readAt h _ 5 (by decide) a (by decide)) n⟩

theorem short (h : Valid x q r) :
    ray x (delay r+1) 87867=((!q) && ray x (delay r) 87867) ∧
    ray x (delay r+2) 87867=((!q) && !ray x (delay r+1) 87867) ∧
    ray x (delay r+6) 87867=((!q) ^^ ray x (delay r+5) 87867) := by
  obtain ⟨a,b,c⟩ := commands h
  exact ⟨(operate a).trans ((show ∀u v : Bool,localRule u u v=((!u) && v) by decide) _ _),
    (operate b).trans ((show ∀u v : Bool,localRule true u v=((!u) && !v) by decide) _ _),
    operate c⟩

theorem far (h : Valid x true r) :
    ray x (delay r+7) 229338=(!ray x (delay r+6) 229338) := by
  have g : pair x (delay r+6) 229336=(true,false) :=
    receive (readAt h _ 6 (by decide) (by decide) (by decide))
      (readAt h _ 6 (by decide) (by decide) (by decide)) farther
  exact (operate g).trans ((show ∀u : Bool,localRule true false u=(!u) by decide) _)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin
