import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriority

/-! The leading one moves by two rays per tick inside
the blank gap. Its payload complements on each flight tick.
A spacing of eight sites restores the pair and the clock
simultaneously. Nothing farther west enters this calculation. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority
open Carrier (ray)

def front (k t : Nat) := upper k+2*↑t

variable {x y : Row} {v b : Bool} {k t : Nat}

theorem pilot (e : Waiting x v y k b) (l : t≤4*k) :
    ray x t (front k t)=true := by
  have h : x (upper k)=(idle v y (upper k) ^^ true) := by
    rw [e.marker,west v y _ (by unfold upper;omega),Fanout.blank _ _ (Or.inl
      (by unfold upper;omega)),Bool.false_xor]
  rw [front,carry e.clear h,negative _ _ _ _ (by unfold upper;omega),Bool.false_xor]

theorem swap (e : Waiting x v y k b) (l : t≤4*k) :
    ray x (t+1) (front k (t+1)-1)=(!ray x t (front k t-1)) := by
  rw [Carrier.advance,
    show front k (t+1)-1-2=front k t-1 by unfold front;omega,
    show front k (t+1)-1-1=front k t by unfold front;omega,pilot e l]
  simp [localRule]

theorem carried (e : Waiting x v y k b) (n : Nat) (l : 2*n≤4*k) :
    ray x (2*n) (front k (2*n)-1)=b := by
  induction n with
  | zero => simpa [ray,Rule30.run,front] using e.payload
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,swap e (by omega),swap e (by omega),
      Bool.not_not,ih (by omega)]

theorem arrived (e : Waiting x v y k b) :
    ray x (4*k) (-2)=b ∧ ray x (4*k) (-1)=true := by
  have f := carried e (2*k) (by omega)
  have g := pilot e (Nat.le_refl _)
  have h : front k (4*k) = -1 := by unfold front upper;omega
  rw [show 2*(2*k)=4*k by omega,h] at f
  rw [h] at g
  exact ⟨f,g⟩

theorem rest (e : Waiting x v y k b) (i : Int) (l : 0≤i) (r : i≤8) :
    ray x (4*k) i=Fanout.patch v i := by
  rw [ahead e.clear _ _ (by unfold upper;omega),clock _ _ _ _ (by omega),west _ _ _ r]

theorem held (e : Waiting x v y k b) (l : t≤arrival k) :
    ray x t 8=ray (Fanout.patch v) t 8 := by
  rw [ahead e.clear _ _ (by unfold upper;unfold arrival at l;omega),
    (west v y).after _ _ (Int.le_refl _)]

theorem silent (e : Waiting x v y k b) (l : t<arrival k) : ray x t 7=false := by
  rw [ahead e.clear _ _ (by unfold upper;unfold arrival at l;omega),quiet]

theorem waiting (e : Waiting x v y k b) (l : t≤arrival k) : ray x t 9=true := by
  rw [ahead e.clear _ _ (by unfold upper;unfold arrival at l;omega),high]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority
