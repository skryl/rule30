import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerial

/-! A record is represented by a single point moving
east. Comparing a new read to the record uses coincidence
with the two westbound cells and one flag for a past
coincidence. The positions here are relative to the launch. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial
open Carrier (ray)

def left (t : Nat) : Int := -26-↑t

def right (t : Nat) : Int := -25-↑t

def spot (x : Row) (t : Nat) : Int := if ray x t (-25) then left t else right t

def east (r : Int) (t : Nat) := r+↑t

def hit (r : Int) (t : Nat) := decide (east r t=left t ∨ east r t=right t)

def crossed (r : Int) : Nat → Bool
  | 0 => false
  | t+1 => crossed r t || hit r t

def farther (x : Row) (t : Nat) (r : Int) :=
  crossed r t || (decide (east r t=right t) && ray x t (-25))

def hold (x : Row) (t : Nat) (r : Int) :=
  if farther x t r then spot x t-↑t else r

def equal (x : Row) (t : Nat) (r : Int) := decide (east r t=spot x t)

variable {x : Row} {d e t : Nat}

theorem passed (d : Nat) (t : Nat) : crossed (atDepth d) t=true ↔ lag d<t := by
  induction t with
  | zero => simp [crossed]
  | succ t ih =>
    rw [crossed,Bool.or_eq_true,ih,hit,decide_eq_true_eq]
    unfold lag east atDepth left right
    omega

theorem physical (l : 0<t) (a : address x t=e) :
    spot x t=east (atDepth e) t := by
  unfold spot east left right atDepth
  unfold address at a
  split at a <;> split <;> first | contradiction | omega

theorem same (l : 0<t) (a : address x t=e) :
    equal x t (atDepth d)=true ↔ d=e := by
  rw [equal,decide_eq_true_eq,physical l a]
  unfold east atDepth;omega

theorem later (d : Nat) (v : 0<t) (a : address x t=e) :
    farther x t (atDepth d)=true ↔ d<e := by
  rw [farther,Bool.or_eq_true,passed d,Bool.and_eq_true,decide_eq_true_eq]
  unfold address at a
  unfold lag east atDepth right
  cases p : ray x t (-25) <;> simp [p] at a ⊢ <;> omega

theorem record (d : Nat) (v : 0<t) (a : address x t=e) :
    hold x t (atDepth d)=atDepth (max d e) := by
  rw [hold,physical v a]
  split
  · rename_i f
    have q := (later d v a).mp f
    unfold east atDepth;omega
  rename_i g
  have q : ¬d<e := fun u => g ((later d v a).mpr u)
  unfold atDepth;omega

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial
