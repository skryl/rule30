import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthUseRoute

/-! A generated marker at any depth. All three data cells
beyond the marker and the entire western tail can change
without disturbing its arrival or the old comparison bit. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Range
open Carrier (ray)

def Admits (a b : Bool) (d : Nat) (z : Row) :=
  Match z (program a b) (atDepth d-1)

structure Pulse (z : Row) (d : Nat) : Prop where
  pos : 0<d
  high : ∀t : Nat,t<lag d → cell z t d=true
  low : cell z (lag d) d=false
  saved : cell z (lag d) (d-1)=(!value d)

theorem diagonal (z : Row) (t d : Nat) :
    cell z t d=ray z t (atDepth d+2*↑t) := by
  rw [cell,Bridge.east,Order.shift,Int.add_comm]

theorem near {d : Nat} (l : 0<d) :
    atDepth (d-1)+2*↑(lag d)=sensor d+1 := by
  rw [← aligned d]
  unfold atDepth;omega

variable {a b : Bool} {p d : Nat} {z : Row}

theorem prefixAt (h : Admits a b d z) (p n t m : Nat) (l : m≤d) :
    cell (epoch z p n) t m=cell (epoch (program a b) p n) t m :=
  carried (carried h (p*n)) t (atDepth m) (by unfold atDepth;omega)

theorem pulse (r : Record (program a b) p d) (h : Admits a b d z) (n : Nat) :
    Pulse (epoch z p (2*n+1)) d := by
  refine ⟨r.pos,?_,?_,?_⟩
  · intro t l
    rw [prefixAt h _ _ _ _ (by omega),diagonal,leading r n t,blank _ _ _ _ (earlier l).1]
    rfl
  · rw [prefixAt h _ _ _ _ (by omega),diagonal,aligned,drop r n]
  rw [prefixAt h _ _ _ _ (by omega),diagonal,near r.pos,saved r]

theorem original (r : Record (program a b) p d) (n : Nat) :
    Pulse (epoch (program a b) p (2*n+1)) d :=
  pulse r (fun _ _ => rfl) n

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Range
