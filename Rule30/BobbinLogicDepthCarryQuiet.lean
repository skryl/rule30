import Rule30.BobbinLogicDepthCarryTrace

/-! The generated gap opens a quiet interval next to the returned answer. The duration increases with marker depth. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Carry
open Carrier (ray)
open Range (Admits Pulse Inputs)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

variable {a b : Bool} {p d : Nat} {z : Row}

/-- The first d western cells are blank at the even epoch.
The moving ray at depth m can only see this initial gap while 2t<m. -/
theorem silent (r : Record (program a b) p d) (h : Admits a b d z)
    (n t m : Nat) (l : 2*t<m) (u : m≤d) :
    cell (epoch z p (2*n)) t m=false := by
  rw [Range.prefixAt h _ _ _ _ u]
  have g := carried (Depth.even r n) t (atDepth m) (by unfold atDepth;omega)
  rw [cell,g]
  exact (Range.diagonal (program a b) t m).trans (Depth.blank _ _ _ _ (by unfold atDepth;omega))

theorem nextEven (z : Row) (p n t d : Nat) :
    cell (epoch z p (2*n+1)) (p+t) d=cell (epoch z p (2*(n+1))) t d := by
  rw [cell,cell,epoch,epoch,Bridge.add,Bridge.add,show 2*(n+1)=2*n+1+1 by omega,
    Nat.mul_succ p (2*n+1),Nat.add_assoc]

def Blank (x : Row) (t d : Nat) :=
  0<d ∧ cell x t d=false ∧ cell x t (d-1)=false

theorem quiet (r : Record (program a b) p d) (h : Admits a b d z)
    (n t : Nat) (l : 2*t+1<d) :
    Blank (epoch z p (2*n+1)) (p+t) d := by
  refine ⟨by omega,?_,?_⟩
  · rw [nextEven,silent r h _ _ _ (by omega) (by omega)]
  rw [nextEven,silent r h _ _ _ (by omega) (by omega)]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Carry
