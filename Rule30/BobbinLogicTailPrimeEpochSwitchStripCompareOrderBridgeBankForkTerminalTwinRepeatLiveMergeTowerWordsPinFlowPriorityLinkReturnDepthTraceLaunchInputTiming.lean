import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputRead

/-! A permanent western-frame bit sharpens the return bound
so both local writes happen by the subsequent rank visit. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input
open Carrier (ray)

theorem low (t : Nat) : ray seed t (-24)=false := by
  cases t with
  | zero =>
    have h := (Launch.original 2).trans (by decide +kernel : key.testBit 2=false)
    simpa [ray,Rule30.run] using (show seed (-24)=false from h)
  | succ t =>
    rw [seed,Carrier.advance,show (-24:Int)-2= -26 by decide,show (-24:Int)-1= -25 by decide,
      (trace false false t).1,(trace false false t).2]
    simp [localRule]

theorem oscillate (t : Nat) : ray seed (t+1) (-23)=(!ray seed t (-23)) := by
  rw [Carrier.advance,show (-23:Int)-2= -25 by decide,show (-23:Int)-1= -24 by decide,
    low,seed,(trace false false t).2]
  simp [localRule]

theorem permanent (t : Nat) : ray seed (t+2) (-22)=true := by
  have h (u : Nat) : ray seed (u+1) (-22)=(ray seed u (-23) || ray seed u (-22)) := by
    rw [Carrier.advance,show (-22:Int)-2= -24 by decide,show (-22:Int)-1= -23 by decide,low]
    simp [localRule]
  rw [h (t+1),h t,oscillate]
  cases ray seed t (-23) <;> simp

theorem finish {p d : Nat} (r : Record seed p d) (g : 3≤p) : lag d+2≤p := by
  have f : Bridge.east seed p (atDepth (2*p-4))=true := by
    rw [Bridge.east,Order.shift,show 2*↑p+atDepth (2*p-4)= -22 by unfold atDepth;omega]
    have h := permanent (p-2)
    rwa [show p-2+2=p by omega] at h
  have e : d≤2*p-4 := by
    by_cases l : d≤2*p-4
    · exact l
    rw [r.still _ (by unfold atDepth;omega),seed,west _ _ _ (by unfold atDepth;omega)] at f
    contradiction
  unfold lag;omega

theorem early (k : Nat) : duration k+2≤period k := by
  have g : 0<2^k := Nat.pow_pos (by decide)
  exact finish (rank false false k).2.2 (by unfold period;omega)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input
