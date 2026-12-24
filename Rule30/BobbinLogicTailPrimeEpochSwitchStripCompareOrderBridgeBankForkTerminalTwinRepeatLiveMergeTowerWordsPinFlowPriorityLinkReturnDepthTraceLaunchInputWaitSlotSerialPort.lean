import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPair

/-! A comparison ray runs immediately west of a stored
record point. The first low guard clocks an XOR on that
ray, with no change of site or external intervention. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port

def wire (x : Row) (t : Nat) (r : Int) := Bridge.east x t (r-1)

def guard (x : Row) (t : Nat) (r : Int) := Bridge.east x t (r+1)

def ready (x : Row) (t : Nat) (r : Int) :=
  if guard x t r then
    if guard x (t+1) r then 3 else 2
  else 1

def output (x : Row) (t : Nat) (r : Int) := wire x (t+ready x t r) r

def pair (x : Row) (t : Nat) (r : Int) :=
  wire x t r ^^ Bridge.east x t r

def Opens (x : Row) (t : Nat) (r : Int) :=
  guard x t r=false ∨ guard x (t+1) r=false ∨ guard x (t+2) r=false

variable {x : Row} {t : Nat} {r : Int}

theorem store (h : guard x t r=true) : pair x (t+1) r=pair x t r := by
  unfold guard at h
  unfold pair wire
  rw [Bridge.stepEast,Bridge.stepEast,show r-1+1=r by omega,
    show r-1+2=r+1 by omega,h]
  simp [localRule]

theorem emit (h : guard x t r=false) : wire x (t+1) r=pair x t r := by
  unfold guard at h
  unfold pair wire
  rw [Bridge.stepEast,show r-1+1=r by omega,show r-1+2=r+1 by omega,h]
  simp [localRule]

theorem clocked (h : Opens x t r) :
    1≤ready x t r ∧ ready x t r≤3 ∧ output x t r=pair x t r := by
  cases g : guard x t r with
  | false => simp only [output,ready,g,Bool.false_eq_true,if_false];exact ⟨by decide,by decide,emit g⟩
  | true =>
    cases f : guard x (t+1) r with
    | false =>
      simp only [output,ready,g,f,Bool.false_eq_true,if_true,if_false]
      exact ⟨by decide,by decide,(emit f).trans (store g)⟩
    | true =>
      have q : guard x (t+2) r=false := by simpa [Opens,g,f] using h
      simp only [output,ready,g,f,if_true]
      exact ⟨by decide,by decide,(emit q).trans ((store f).trans (store g))⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port
