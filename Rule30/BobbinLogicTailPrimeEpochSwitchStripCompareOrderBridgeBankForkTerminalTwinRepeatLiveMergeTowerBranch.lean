import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerChain

/-! The first higher link operates in the same two-visit
interval which switches the address. Its comparison blocks
use opposite outgoing addresses and different physical updates.
Both are on the same original autonomous orbit. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower
open Carrier (ray)

def route (x : Row) (r : Nat) (q : Bool) :=
  selectAt x (2*r) (dest q) ∧ instruction (board x (2*r+1)) q

variable (a b c d : Bool) (e : Row)

theorem atPulse (r : Nat) :
    get (outlet a b c d e) half (half*r) 0=board (four a b c d e) (2*r+1) 58287 := by
  rw [get,outlet,rank,original,Int.natCast_zero,Int.add_zero,board,half,
    Nat.mul_assoc,Nat.mul_succ,Nat.add_comm]

theorem physicalRoute (r : Nat) (l : 0<r) :
    route (four a b c d e) r (get (outlet a b c d e) half (half*r) 0) := by
  rw [atPulse,read (Merge.ready a b c d e (2*r))]
  exact ⟨Merge.address _ _ _ _ _ _ (by omega),Merge.contact _ _ _ _ _ _ (by omega)
    (by rw [turn,decide_eq_true (by omega)])⟩

theorem twoRoutes (r : Nat) (l : 0<r) (g : age (outlet a b c d e) half 1≤half*r) :
    let x := four a b c d e
    let y := outlet a b c d e
    let q := get y half (half*r) 0
    route x r q ∧ ∃k u : Nat,(k=1 ∨ k=3) ∧
      route x (r+k) (!q) ∧ Write y half 0 (half*r) (half*(r+k)) u := by
  have h := base a b c d e
  obtain ⟨k,u,f,w⟩ := transfer (n:=0) h g
  rw [atBlock,width,Nat.pow_zero,Nat.mul_one,←Nat.mul_add] at w
  have v := w.high h 0
  simp only [Nat.add_zero] at v
  have z := physicalRoute a b c d e (r+k) (by omega)
  rw [(show ∀x y : Bool,x≠y → y=(!x) by decide) _ _ v] at z
  exact ⟨physicalRoute _ _ _ _ _ _ l,k,u,f,z,w⟩

theorem startsTogether (n r : Nat) (l : 0<r)
    (g : age (outlet a b c d e) half (n+1)≤half*(2*r)) :
    let x := four a b c d e
    let y := outlet a b c d e
    let q := ray x 2544 58287
    let t := half*(2*r)
    message y half t 0=q ∧ Chain y half t (n+1) ∧
    route x (2*r) q ∧ ∃k u : Nat,(k=1 ∨ k=3) ∧
      route x (2*r+k) (!q) ∧ Write y half 0 t (half*(2*r+k)) u := by
  obtain ⟨v,h⟩ := starts _ _ _ _ _ _ _ g
  have s := twoRoutes a b c d e (2*r) (by omega)
    (Nat.le_trans (mature (base _ _ _ _ _) (by omega)) g)
  dsimp only [message,moment] at v
  dsimp only at s
  rw [v] at s
  exact ⟨v,h,s⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower
