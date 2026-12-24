import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanChainSelect

/-! The resulting bit instructs a physical latch. A zero clears
it. A one complements its current value. The next step uses
that result, with no intervention. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Chain
open Carrier (ray)

def memory (n t w : Nat) := ray (deck w) t (↑(site n)+3)

def high (n t w : Nat) := ray (deck w) t (↑(site n)+1)

def start (n : Nat) := ready n+width n+1

theorem enter (n t w : Nat) (l : ready n≤t) : high n (t+1) w=(state n t w || high n t w) := by
  rw [high,Carrier.advance,show (↑(site n):Int)+1-2=↑(site n)-1 by omega,
    show (↑(site n):Int)+1-1=↑(site n) by omega,(active n t w l).zero,localRule,Bool.false_xor]
  rfl

theorem fixed (n t w : Nat) (l : start n≤t) : high n t w=true := by
  have y : ∃u : Nat,ready n≤u ∧ u<t ∧ state n u w=true := by
    cases g : state n (ready n) w with
    | true => exact ⟨ready n,by omega,by unfold start at l;omega,g⟩
    | false =>
      refine ⟨ready n+width n,by omega,by unfold start at l;omega,?_⟩
      rw [state,Trio.bit,(active _ _ _ (Nat.le_refl (ready n))).flip]
      rw [state,Trio.bit] at g
      rw [g]
      rfl
  obtain ⟨u,a,b,c⟩ := y
  clear l
  change u+1≤t at b
  induction b with
  | refl => rw [enter _ _ _ a,c,Bool.true_or]
  | step b ih =>
    have v := Nat.le_trans (Nat.le_trans a (Nat.le_succ _)) b
    rw [enter _ _ _ v,ih,Bool.or_true]

theorem latch (n t w : Nat) (l : start n≤t) :
    memory n (t+2) w=applyMode (state n t w) (memory n (t+1) w) := by
  rw [memory,show t+2=t+1+1 by omega,Carrier.advance,
    show (↑(site n):Int)+3-2=↑(site n)+1 by omega,
    show (↑(site n):Int)+3-1=↑(site n)+2 by omega]
  have f := fixed n t w l
  have g := fixed n (t+1) w (by omega)
  unfold high at f g
  rw [g,Carrier.advance _ t (↑(site n)+2),
    show (↑(site n):Int)+2-2=↑(site n) by omega,
    show (↑(site n):Int)+2-1=↑(site n)+1 by omega,f]
  exact (show ∀a b c : Bool,localRule true (localRule a true b) c=applyMode a c by decide) _ _ _

theorem followingStep (n t w : Nat) (l : start n≤t) :
    memory n (t+3) w=applyMode (state n (t+1) w) (memory n (t+2) w) ∧
    memory n (t+4) w=applyMode (state n (t+2) w) (memory n (t+3) w) :=
  ⟨latch n (t+1) w (by omega),latch n (t+2) w (by omega)⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Chain
