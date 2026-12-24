import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapClock

/-! A fixed controller, four literal cells, then an arbitrary
western tail. The blank-tail family starts with C low. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap

def board (w k b c : Bool) (v : Nat → Bool) : Row :=
  Return.install (-45) key fun i =>
    if i=atDepth 20 then w else
    if i=atDepth 21 then k else
    if i=atDepth 22 then b else
    if i=atDepth 23 then c else v (atDepth 24-i).toNat

def blank (w k b : Bool) := board w k b false (fun _ => false)

def Stops (z : Row) := ∃n : Nat,Port.Stops z n

theorem prepared (w k b c : Bool) (v : Nat → Bool) : Active (board w k b c v) :=
  Return.load _ _ _

theorem literal (w k b c : Bool) (v : Nat → Bool) :
    regs (board w k b c v)=Nor.Mux.start w k b c := by
  simp [regs,board,Return.install,atDepth]

theorem tail (w k b c : Bool) (v : Nat → Bool) (i : Nat) :
    board w k b c v (atDepth (24+i))=v i := by
  rw [board,Return.install,if_neg (by unfold atDepth;omega),
    if_neg (by unfold atDepth;omega),if_neg (by unfold atDepth;omega),
    if_neg (by unfold atDepth;omega),if_neg (by unfold atDepth;omega)]
  congr 1;unfold atDepth;omega

theorem stops {n : Nat} {v : Nat → Bool} (g : ∀i,n<i → v i=false)
    (w k b c : Bool) : Stops (board w k b c v) := by
  refine ⟨24+n,?_⟩
  intro j a
  rw [board,Return.install,if_neg (by unfold atDepth at *;omega),
    if_neg (by unfold atDepth at *;omega),if_neg (by unfold atDepth at *;omega),
    if_neg (by unfold atDepth at *;omega),if_neg (by unfold atDepth at *;omega)]
  exact g _ (by unfold atDepth at *;omega)

theorem startBlank (w k b : Bool) : Active (blank w k b) := prepared _ _ _ _ _

theorem clear (w k b : Bool) : Port.Stops (blank w k b) 22 := by
  intro j l
  rw [blank,board,Return.install,if_neg (by unfold atDepth at *;omega),
    if_neg (by unfold atDepth at *;omega),if_neg (by unfold atDepth at *;omega),
    if_neg (by omega)]
  split <;> rfl

theorem high {z : Row} (h : Active z) : z (atDepth 19)=true :=
  (Return.here h).trans (by decide +kernel)

theorem last {z : Row} {d : Nat} (h : Active z) (q : Port.Stops z d) :
    ∃m : Nat,19≤m ∧ m≤d ∧ z (atDepth m)=true ∧ ∀j : Int,j<atDepth m → z j=false := by
  have f : ∀i : Nat,z (atDepth i)=true → i≤d := by
    intro i a
    by_cases l : i≤d
    · exact l
    rw [q _ (by unfold atDepth;omega)] at a;contradiction
  obtain ⟨m,v,r⟩ := maximum _ d ⟨19,high h⟩ f
  refine ⟨m,r _ (high h),f m v,v,?_⟩
  intro j l
  cases a : z j with
  | false => rfl
  | true =>
    have e := r (-26-j).toNat (by
      rw [show atDepth (-26-j).toNat=j by unfold atDepth at *;omega];exact a)
    unfold atDepth at l;omega

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap
