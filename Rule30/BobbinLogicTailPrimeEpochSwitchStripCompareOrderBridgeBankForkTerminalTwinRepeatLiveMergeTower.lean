import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeOscillator
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderRun

/-! An oscillating bit on any periodic lower prefix generates
arbitrarily high period-doubling registers. The argument needs
no blank exterior. This installment proves that no finite
period can hold on too many higher columns. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower
open Carrier (ray Agree)
open Clock (Returns bound)

structure Base (x : Row) (p : Nat) : Prop where
  pos : 0<p
  west : Returns x (-1) 0 p
  flip : ∀t : Nat,ray x (t+p) 0=(!ray x t 0)

def pair (x : Row) (i : Int) (t : Nat) := (ray x t (i-1),ray x t i)

theorem reversePair (x : Row) (i : Int) : reverse (pair x i)=pair x (i-1) := by
  funext t
  rw [reverse,pair,pair,pair,Carrier.advance x t i,show i-1-1=i-2 by omega]
  exact Prod.ext ((show ∀a b c : Bool,localRule (localRule a b c) b c=a by decide) _ _ _) rfl

theorem behind (x : Row) (i : Int) (k : Nat) : iter (pair x i) k=pair x (i-↑k) := by
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    rw [iter,ih,reversePair,show i-↑(k+1:Nat)=i-↑k-1 by omega]

variable {x : Row} {p q : Nat}

theorem later (h : Base x p) (s : Nat) : Base (ray x s) p := by
  refine ⟨h.pos,?_,?_⟩
  · intro i l
    rw [←Carrier.add,←Carrier.add,Nat.zero_add,Nat.add_zero]
    exact h.west.later (Nat.zero_le s) _ l
  intro t
  rw [←Carrier.add,←Carrier.add,←Nat.add_assoc,h.flip]

theorem apart (h : Base x p) {i j : Nat} (l : i<j) : pair x i≠pair x j := by
  intro e
  have z := congrArg (fun w => iter w j) e
  dsimp only at z
  rw [behind,behind,Int.sub_self] at z
  have eq (t : Nat) : ray x t (↑i-↑j)=ray x t 0 := congrArg Prod.snd (congrFun z t)
  have g := h.west (↑i-↑j) (by omega)
  rw [eq,eq,h.flip] at g
  exact (show ∀b : Bool,(!b)≠b by decide) _ g

theorem noReturn (h : Base x p) (l : 0<q) (s : Nat) :
    ¬Returns x (bound q) s q := by
  intro r
  have a (i : Nat) (u : i≤bound q) : Period (pair (ray x s) i) q := by
    intro t
    rw [pair,pair,←Carrier.add,←Carrier.add,←Nat.add_assoc]
    have g := r.later (Nat.le_add_right s t)
    exact Prod.ext (g _ (by omega)) (g _ (by omega))
  obtain ⟨i,j,w,u,e⟩ := Cascade.duplicate (bound q)
    (fun i => key (pair (ray x s) i) q) (fun _ => Plan.Packed.pack_lt _ _)
  exact apart (later h s) w (exactKey l (a i (by omega)) (a j u) e)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower
