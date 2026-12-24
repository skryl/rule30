import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowWindow

/-! A permanent disagreement at an even-half-period
oscillator precludes a fixed mask over any sufficiently long
window of five consecutive higher sites. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow
open Carrier (ray)

structure Source (x y : Row) (h : Int) (s k : Nat) : Prop where
  different : ∀t : Nat,s≤t → ray x t h≠ray y t h
  flip : ∀t : Nat,s≤t → ray x (t+2*k) h=(!ray x t h)

def length (k d : Nat) := d+2*k+6

variable {x y : Row} {h : Int} {s k t : Nat}

theorem noisy (p : Source x y h s k) (l : s≤t) (d : Nat) :
    ¬steady x y (h+↑d) t (t+length k d) := by
  intro a
  let i := h+↑d
  have z : mask x y t i=true ∨ mask x y t (i+1)=true := by
    apply Classical.byContradiction
    intro b
    apply p.different t l
    apply lower d
    intro u f g
    have e (j : Int) (v : i≤j) (w : j≤i+4) (e : mask x y t j≠true) :
        ray x u j=ray y u j := by
      have q := a u f (by unfold length;omega) j v w
      apply (show ∀a b : Bool,(a ^^ b)≠true → a=b by decide) _ _
      exact fun bad => e (q.symm.trans bad)
    exact ⟨e i (by omega) (by omega) (fun r => b (Or.inl r)),
      e (i+1) (by omega) (by omega) (fun r => b (Or.inr r))⟩
  have same (u : Nat) (f : t≤u) (g : u≤t+2*k) : ray x (u+2) h=ray x u h := by
    apply lowerTwo (d+3)
    intro v b c
    have r := twice a z (u:=v) (by omega) (by unfold length;omega)
    rw [show h+↑(d+3:Nat)=h+↑d+3 by omega,show h+↑d+3+1=h+↑d+4 by omega]
    exact r
  have e (u : Nat) (r : u≤k) : ray x (t+2*u) h=ray x t h := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [show t+2*(u+1)=t+2*u+2 by omega,same _ (by omega) (by omega),ih (by omega)]
  have f := e k (Nat.le_refl _)
  rw [p.flip t l] at f
  exact (show ∀b : Bool,(!b)≠b by decide) _ f

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow
