import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowLoaded
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankPhaseTrail

/-! Each common old bit has two effective incoming controls.
The left bit always matters. The guard matters exactly when
the old bit is low. A fresh decision changes exactly one of
these effective inputs and has a trail from the single pin. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow
open Carrier (ray Agree)
open Rule30.WriteChain.Bank.Degree (Word)

def controls (x y : Row) (u : Nat) (j : Int) :=
  (ray x u (j-2)≠ray y u (j-2) ∧
    (ray x u j=true ∨ ray x u (j-1)=ray y u (j-1))) ∨
  (ray x u (j-2)=ray y u (j-2) ∧ ray x u j=false ∧ ray x u (j-1)≠ray y u (j-1))

def action (x y : Row) (u : Nat) (j : Int) :=
  (ray x (u+1) j=ray x u j ∧ ray y (u+1) j=(!ray y u j)) ∨
  (ray x (u+1) j=(!ray x u j) ∧ ray y (u+1) j=ray y u j)

structure Decision (x y : Row) (pin : Int) (u : Nat) (j : Int) : Prop where
  current : fresh x y u j
  incoming : controls x y u j
  result : action x y u j
  trail : Phase.Trail x y pin (u+1) j

variable {x y : Row} {j h pin : Int} {s k t : Nat}

theorem actual (e : fresh x y t j) : controls x y t j := by
  obtain ⟨f,g⟩ := e
  rw [Carrier.advance,Carrier.advance,←f] at g
  exact (show ∀a b c d e : Bool,localRule a b c≠localRule d e c →
    (a≠d ∧ (c=true ∨ b=e)) ∨ (a=d ∧ c=false ∧ b≠e) by decide) _ _ _ _ _ g

theorem hold (e : fresh x y t j) : action x y t j :=
  (show ∀a b c d : Bool,a=b → c≠d →
    (c=a ∧ d=(!b)) ∨ (c=(!a) ∧ d=b) by decide) _ _ _ _ e.1 e.2

theorem decision (b : ∀i : Int,i≠pin → x i=y i) (e : fresh x y t j) :
    Decision x y pin t j := ⟨e,actual e,hold e,Phase.trace b e.2⟩

theorem localize {v w : Row} (a : Agree j v x) (b : Agree j w y) (e : fresh x y t j) :
    fresh v w t j := by
  unfold fresh
  rw [a.after t _ (Int.le_refl _),b.after t _ (Int.le_refl _),
    a.after (t+1) _ (Int.le_refl _),b.after (t+1) _ (Int.le_refl _)]
  exact e

def every (x y : Row) (h pin : Int) (s k : Nat) :=
  ∀t : Nat,s≤t → ∀d : Nat,∃u : Nat,t≤u ∧ u<t+delay k d ∧
    ∃j : Int,h+↑d≤j ∧ j≤h+↑d+4 ∧ Decision x y pin u j

theorem guaranteed (p : Source x y h s k) (b : ∀i : Int,i≠pin → x i=y i) :
    every x y h pin s k := by
  intro t l d
  obtain ⟨u,a,g,j,v,r,e⟩ := frequent p l d
  exact ⟨u,a,g,j,v,r,decision b e⟩

theorem controller (o : Bool) (y : Row) :
    every (drive o y false) (drive o y true) 58287 (↑(upper o)-1) span span :=
  guaranteed (source o y) (input o y)

theorem register {m n : Nat} (w : Word) (l : n<m) :
    every (change m w n false) (change m w n true) (slot n) (slot n) 0 (width half n) :=
  guaranteed (direct w l) (isolated w m n)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow
