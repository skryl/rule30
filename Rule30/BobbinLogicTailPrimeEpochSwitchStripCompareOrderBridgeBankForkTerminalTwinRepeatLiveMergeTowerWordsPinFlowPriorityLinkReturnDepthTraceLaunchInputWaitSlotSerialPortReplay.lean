import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortRank

/-! At a fixed maximum the whole four-bit action returns
in at most eight visits. This applies to the actual stored
values on the row without refreshing any inputs. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port
open Use.Carry (Has)

variable {x : Row} {d k : Nat} (h : Controller x) (m : Mark x d)
    (a : Next d k)
include h m a

theorem restoreFour : Orbit.Prefix (entry x (2^k*8)) x (d+4) := by
  have f : Transit.Stride.Repeat x (period k) (atDepth d) := by
    intro j l
    rw [frame]
    exact restore h m a.more _ (by unfold atDepth at *;omega)
  have g := (f.three (by unfold period;omega)).twice
  intro j l
  rw [entry,epoch,← Nat.mul_assoc,show 8192*2^k*8=4*period k+4*period k by
    unfold period;omega,← frame]
  exact g _ (by unfold atDepth at *;omega)

theorem offset (n i : Nat) :
    Orbit.Prefix (entry x (n+2^k*8*i)) (entry x n) (d+4) := by
  rw [Nat.add_comm,← Orbit.sum]
  refine Orbit.carry ?_ _
  rw [entry,epoch,← Nat.mul_assoc]
  exact scale (restoreFour h m a) i

theorem sameBits {u w y z : Bool} {n : Nat} (g : Has (entry x n) (lag d) d u w y z)
    (i : Nat) : Has (entry x (n+2^k*8*i)) (lag d) d u w y z := by
  have f := carried (offset h m a n i) (lag d)
  exact ⟨(f _ (by unfold atDepth;omega)).trans g.enable,
    (f _ (by unfold atDepth;omega)).trans g.drive,
    (f _ (by unfold atDepth;omega)).trans g.compare,
    (f _ (by unfold atDepth;omega)).trans g.old⟩

theorem returnAtCap (f : Ends x) (v : Missing d) {u w y z : Bool}
    (g : Has (entry x (2^(k+1))) (lag d) d u w y z) (i : Nat) :
    Writes x (2^(k+1)+2^k*8*i) d false u w y z := by
  let n := 2^(k+1)+2^k*8*i
  have p : 0<2^k := Nat.pow_pos (by decide)
  have l : 2^k<n := by unfold n;rw [Nat.pow_succ];omega
  have b : Mark (entry x n) d := by
    rw [show n=2^k*(2+8*i) by unfold n;rw [Nat.pow_succ,Nat.mul_add,Nat.mul_assoc]]
    exact returns h m a.more _
  have q := enough h b a v l
  simpa only [Nat.lt_irrefl,decide_false] using
    action h f q b (Nat.le_refl _) (sameBits h m a g i)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port
