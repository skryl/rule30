import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingNorMux

/-! Complementing B on its complete ray accounts for the
free third operand. The fourth operand enters independently
through left permutivity. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Nor.Mux
open Plan.Packed (ones ones_bit)

theorem lowBit (v : Bool) (i : Nat) :
    v.toNat.testBit i=(if i=0 then v else false) := by
  cases i with
  | zero => cases v <;> rfl
  | succ i =>
    have l : v.toNat<2^(i+1) := by
      have g := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤i+1)
      cases v <;> simp <;> omega
    rw [Nat.testBit_lt_two_pow l,if_neg (by omega)]

theorem spread (v : Bool) (i r : Nat) (l : r<128) :
    (if v then ones 128 else 0).testBit (128*i+r)=v.toNat.testBit i := by
  cases v
  · simp
  rw [if_pos rfl,ones_bit,lowBit]
  by_cases a : i=0
  · rw [if_pos a,decide_eq_true (by omega)]
  rw [if_neg a,decide_eq_false (by omega)]

theorem widen {a r : Nat} (g : LaneAt r Nor.start a) (l : r<128) (v : Bool) :
    LaneAt r (extend v) ((a ^^^ v.toNat) <<< 1) := by
  intro i
  rw [extend,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft]
  cases i with
  | zero => simp [Nat.not_le_of_lt l]
  | succ i =>
    rw [decide_eq_true (show 128≤128*(i+1)+r by omega),
      decide_eq_true (show 1≤i+1 by omega),Bool.true_and,Bool.true_and,
      show 128*(i+1)+r-128=128*i+r by omega,Nat.add_sub_cancel,
      Nat.testBit_xor,Nat.testBit_xor,g,spread _ _ _ l]

variable {z : Row}

theorem locate (h : Loaded z false) (m : Nat) :
    ∃a : Nat,Frame (entry z (2*m)) (-48) a ∧
      LaneAt ((32*phase z+m)%128) (extend (change z)) (a <<< 1) := by
  obtain ⟨a,b,c⟩ := states (32*phase z+m)
  rw [Nat.mul_add,←Orbit.sum] at b
  refine ⟨a ^^^ (change z).toNat,?_,widen c (by omega) _⟩
  intro i
  rw [Nat.testBit_xor,lowBit]
  by_cases u : i=0
  · subst i
    rw [if_pos rfl,←b]
    exact edge (aligned h) _
  rw [if_neg u,Bool.xor_false,←b]
  exact carried (aligned h) _ _ (by unfold atDepth;omega)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Nor.Mux
