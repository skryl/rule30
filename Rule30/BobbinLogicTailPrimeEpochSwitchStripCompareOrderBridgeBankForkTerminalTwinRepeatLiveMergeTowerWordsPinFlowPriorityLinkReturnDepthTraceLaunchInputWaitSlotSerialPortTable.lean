import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortReplay

/-! The same launch number can give the two different
controls at different moving addresses. At either address
all sixteen choices of the four operand bits are realized
by finite patches. The held branch repeats autonomously. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port

theorem pinTable {d k : Nat} (l : 0<d) (v : Missing d) (a : Next d k)
    (u x y z : Bool) :
    ∃w : Row,Use.Range.RangeOf (pin d) w d 4 ∧ Controller w ∧ Ends w ∧
      ∀j : Nat,Writes w (2^(k+1)+2^k*8*j) d false u x y z := by
  obtain ⟨w,g,p⟩ := load (pin d) (2^(k+1)) d u x y z
  have h := valid g (controller l false)
  have s : Stops (pin d) d := by
    intro i f
    rw [one d i (by omega),seed,west _ _ _ (by unfold atDepth at f;omega)]
  have e := finite h (exterior g s)
  have b : Mark w d := by
    have r : Mark (entry (pin d) 0) d := by
      rw [entry,epoch,Nat.mul_zero,Bridge.zero];exact mark l false
    have t := sameMark g r (Nat.le_refl _)
    rwa [entry,epoch,Nat.mul_zero,Bridge.zero] at t
  exact ⟨w,g,h,e,returnAtCap h b a e v p⟩

theorem both (limit : Nat) :
    ∃d k : Nat,limit<d ∧ d<rankDepth k ∧ limit<2^k ∧
      ∀u x y z : Bool,
        (∃w : Row,Use.Range.RangeOf (pin d) w d 4 ∧ Controller w ∧ Ends w ∧
          ∀j : Nat,Writes w (2^(k+1)+2^k*8*j) d false u x y z) ∧
        (∃w : Row,Use.Range.RangeOf seed w (rankDepth k) 4 ∧ Controller w ∧ Ends w ∧
          Writes w (2^(k+1)) (rankDepth k) true u x y z) := by
  obtain ⟨d,k,b,l,a,v⟩ := unbounded limit
  have q : k<2^k := Nat.lt_two_pow_self
  exact ⟨d,k,b,a.more,by omega,fun u x y z =>
    ⟨pinTable (by omega) v a u x y z,seedTable k u x y z⟩⟩

theorem onePin {i : Nat} (a : rankDepth i+1<rankDepth (i+1)) :
    let d := rankDepth i+1
    let n := 2^(i+2)
    let y := pin d
    let k := rankDepth (i+1)
    Contact y n (lag d) (atDepth d) ∧
      output (entry y n) (lag d) (atDepth d)=wire (entry y n) (lag d) (atDepth d) ∧
      Contact seed n (lag k) (atDepth k) ∧
      output (entry seed n) (lag k) (atDepth k)=(!wire (entry seed n) (lag k) (atDepth k)) := by
  let d := rankDepth i+1
  have l : 0<d := by unfold d;omega
  have h : Controller (pin d) := controller l false
  have m : Mark (entry (pin d) (2^(i+2))) d := by
    rw [Nat.pow_succ]
    exact returns h (mark l false) a 2
  have g : 2^(i+1)<2^(i+2) := by
    have p : 0<2^(i+1) := Nat.pow_pos (by decide)
    rw [Nat.pow_succ _ (i+1)];omega
  have b := enough h m (beyond a) (notRank a) g
  obtain ⟨c,f⟩ := recordRead h (ends l false) b m (Nat.le_refl _)
  exact ⟨c,by simpa using f,each (i+1)⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port
