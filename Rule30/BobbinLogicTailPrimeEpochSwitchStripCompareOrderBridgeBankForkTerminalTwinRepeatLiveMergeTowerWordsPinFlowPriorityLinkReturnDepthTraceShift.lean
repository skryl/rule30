import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTrace

/-! Compare two read windows of the same physical orbit
whose entry epochs differ by 2^k. At depth k's event the
first differing input is the left input to one gate. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace

def sample (a b : Bool) (n t : Nat) (j : Int) :=
  observe (program a b) 8192 n t j

def digit (a b : Bool) (n k : Nat) :=
  sample a b n (time a b k) (site a b k)

def previous (a b : Bool) (n k : Nat) (i : Int) :=
  sample a b n (time a b k-1) (site a b k-i)

def toggle (a b : Bool) (n k : Nat) :=
  previous a b n k 1 ^^ digit a b n k

theorem frame (a b : Bool) (n t : Nat) (j : Int) :
    sample a b n t j=
      Bridge.east (program a b) (8192*n+t) (j-2*↑t) := by
  rw [sample,observe,Bridge.site]
  congr 1;omega

theorem shifted (a b : Bool) (n k t : Nat) (j : Int) :
    sample a b (n+2^k) t j=
      Bridge.east (Bridge.east (program a b) (period k)) (8192*n+t) (j-2*↑t) := by
  rw [frame,Bridge.add,period,Nat.mul_add,Nat.add_comm (8192*n),Nat.add_assoc]

theorem common (a b : Bool) (n k t : Nat) (j : Int)
    (l : atDepth (depth a b k)+2*↑t<j) :
    sample a b (n+2^k) t j=sample a b n t j := by
  rw [shifted,frame]
  exact carried (rank a b k).2.2.still _ _ (by omega)

theorem opposite (a b : Bool) (n k t : Nat) (j : Int)
    (l : atDepth (depth a b k)+2*↑t=j) :
    sample a b (n+2^k) t j=(!sample a b n t j) := by
  have r := (rank a b k).2.2
  have v := r.pos
  rw [shifted,frame,show j-2*↑t=atDepth (depth a b k) by omega,
    edge r.still,r.change,west a b _ (by unfold atDepth;omega)]
  simp

theorem arrival (a b : Bool) (k : Nat) :
    atDepth (depth a b k)+2*↑(time a b k)=site a b k :=
  aligned _

theorem sameTrace (a b : Bool) (n k t : Nat) (j : Int)
    (l : t<time a b k) (g : -26≤j) :
    sample a b (n+2^k) t j=sample a b n t j :=
  common a b n k t j (Int.lt_of_lt_of_le (earlier (d:=depth a b k) l).1 g)

theorem flipDigit (a b : Bool) (n k : Nat) :
    digit a b (n+2^k) k=(!digit a b n k) :=
  opposite _ _ _ _ _ _ (arrival a b k)

theorem changed (a b : Bool) (n k : Nat) :
    previous a b (n+2^k) k 2=(!previous a b n k 2) ∧
    previous a b (n+2^k) k 1=previous a b n k 1 ∧
    previous a b (n+2^k) k 0=previous a b n k 0 := by
  have g := arrival a b k
  have l := positiveTime a b k
  exact ⟨opposite a b n k _ _ (by omega),common a b n k _ _ (by omega),
    common a b n k _ _ (by omega)⟩

theorem flipToggle (a b : Bool) (n k : Nat) :
    toggle a b (n+2^k) k=(!toggle a b n k) := by
  rw [toggle,toggle,flipDigit,(changed a b n k).2.1]
  simp

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace
