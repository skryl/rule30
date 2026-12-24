import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkSeries

/-! Store a finite control and its right exterior as a single
integer. Its westmost bit follows the fastest right-going
characteristic. Everything to its west is unrestricted. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return
open Carrier (ray)

def Frame (x : Row) (j : Int) (u : Nat) :=
  ∀i : Nat,x (j+↑i)=u.testBit i

def delta (u : Nat) := u ^^^ ((u >>> 1) ||| (u >>> 2))

def travel (u : Nat) : Nat → Nat
  | 0 => u
  | t+1 => delta (travel u t)

variable {x : Row} {j : Int} {u : Nat}

theorem flow (h : Frame x j u) (t : Nat) :
    Frame (Bridge.east x t) j (travel u t) := by
  induction t with
  | zero => rw [Bridge.zero];exact h
  | succ t ih =>
    intro i
    rw [Bridge.stepEast,show j+↑i+1=j+↑(i+1:Nat) by omega,
      show j+↑i+2=j+↑(i+2:Nat) by omega,ih,ih,ih,travel,delta,
      Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftRight]
    simp only [localRule,Nat.add_comm]

theorem here (h : Frame x j u) : x j=u.testBit 0 := by
  simpa using h 0

theorem atTime (h : Frame x j u) (t : Nat) :
    Rule30.run x t (↑t+j)=(travel u t).testBit 0 := by
  rw [← Bridge.site];exact here (flow h t)

theorem restart (x : Row) (s t : Nat) (i : Int) :
    ray (Bridge.east x s) t i=ray x (s+t) (2*↑s+i) := by
  rw [Bridge.east,Order.translate,← Carrier.add];rfl

def install (j : Int) (u : Nat) (y : Row) : Row :=
  fun i => if j≤i then u.testBit (i-j).toNat else y i

theorem load (j : Int) (u : Nat) (y : Row) : Frame (install j u y) j u := by
  intro i
  rw [install,if_pos (by omega),show (j+↑i-j).toNat=i by omega]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return
