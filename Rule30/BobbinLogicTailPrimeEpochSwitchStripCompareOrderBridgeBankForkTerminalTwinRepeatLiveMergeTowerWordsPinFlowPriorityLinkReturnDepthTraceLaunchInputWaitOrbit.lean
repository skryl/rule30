import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitFirst

/-! Every finite prefix of a controller with arbitrarily
long waits is a prefix of a launch of the blank seed.
Conversely, all controllers with that property have
arbitrarily long waits. No bound on input support is used. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Orbit

def Deep (z : Row) := ∀t : Nat,∃n : Nat,Long z n t

def Prefix (x y : Row) (d : Nat) := Match x y (atDepth (d+1))

def Closure (z : Row) := ∀d : Nat,∃n : Nat,Prefix z (entry seed n) d

variable {x y z : Row} {m t d : Nat}

theorem reduce (g : Prefix x y d) {i : Nat} (l : i≤d) : Prefix x y i :=
  fun j r => g _ (by unfold atDepth at *;omega)

theorem bound (s d : Nat) : s≤2^d*s := by
  have e := Nat.mul_le_mul_right s (show 1≤2^d from Nat.pow_pos (by decide))
  rwa [Nat.one_mul] at e

theorem back (h : Controller z) (s d : Nat) :
    Prefix (entry z (2^d*s)) z d := by
  rw [Prefix,show atDepth (d+1)= -27-↑d by unfold atDepth;omega]
  exact reset h s d

theorem carry (g : Prefix x y d) (n : Nat) :
    Prefix (entry x n) (entry y n) d := carried g (8192*n)

theorem sum (x : Row) (m n : Nat) : entry (entry x m) n=entry x (m+n) :=
  (joint x m n).symm

theorem rotate (h : Controller z) (g : Long z m t) :
    ∃n : Nat,Prefix z (entry seed n) (2*t) := by
  let p := 2^(2*t)*m
  have f := after h g (p-m)
  rw [Nat.add_sub_of_le (bound m (2*t))] at f
  exact ⟨_,fun i l => (back h m (2*t) i l).symm.trans (f i l)⟩

theorem reach (g : Prefix z (entry seed m) d) :
    ∃n : Nat,Prefix (entry z n) seed d := by
  let n := 2^d*m-m
  have f := carry g n
  rw [sum,Nat.add_sub_of_le (bound m d)] at f
  exact ⟨n,fun i l => (f i l).trans (back Launch.original m d i l)⟩

theorem criterion (h : Controller z) : Deep z ↔ Closure z := by
  constructor
  · intro f d
    obtain ⟨_,g⟩ := f d
    obtain ⟨n,u⟩ := rotate h g
    exact ⟨n,reduce u (by omega)⟩
  intro f t
  obtain ⟨_,g⟩ := f (2*t)
  obtain ⟨n,u⟩ := reach g
  exact ⟨n,(long h n).mpr u⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Orbit
