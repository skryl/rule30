import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingCounter

/-! Follow the stored W through a controlled NOR write to
K, then use the current K in a second controlled NOR write
to B. The certificate contains 128 lanes, one for each
even epoch of a complete eight-hit cycle. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Nor
set_option exponentiation.threshold 9000

def roll (u : Nat) : Nat → Nat
  | 0 => u
  | t+1 =>
    let v := roll u t
    v ^^^ ((v >>> 128) ||| (v >>> 256))

def LaneAt (r u a : Nat) := ∀i : Nat,u.testBit (128*i+r)=a.testBit i

theorem project {r u a : Nat} (h : LaneAt r u a) (t : Nat) :
    LaneAt r (roll u t) (travel a t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    intro i
    rw [roll,travel,Return.delta,Nat.testBit_xor,Nat.testBit_xor,
      Nat.testBit_or,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftRight,
      Nat.testBit_shiftRight,Nat.testBit_shiftRight,ih,
      show 128+(128*i+r)=128*(1+i)+r by omega,
      show 256+(128*i+r)=128*(2+i)+r by omega,ih,ih]

def full (i : Nat) := 0xffffffffffffffffffffffffffffffff <<< (128*i)

def upper :=
  full 22 ||| full 23 ||| full 31 ||| full 39 ||| full 46 ||| full 47 ||| full 50 |||
  full 52 ||| full 53 ||| full 56 ||| full 57 ||| full 58 ||| full 59 ||| full 60

def start := upper |||
  0x555555555555555555555555555555555555555555555555555555555555555533333333333333333333333333333333eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee696969696969696969696969696969699c9c9c9c9c9c9c9c9c9c9c9c9c9c9c9c8d728d728d728d728d728d728d728d72594c594c594c594c594c594c594c594cd57ed57ed57ed57ed57ed57ed57ed57e3f9e3f9e3f9e3f9e3f9e3f9e3f9e3f9e74698b9674698b9674698b9674698b962f7abd492f7abd492f7abd492f7abd49be97a8c14168573ebe97a8c14168573e7c42551b7940bab983bdaae486bf4546e660c0a992b05e7fa4e67ec52fc91fec

def finish := upper |||
  0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa9999999999999999999999999999999977777777777777777777777777777777b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b44e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e46b946b946b946b946b946b946b946b92ca62ca62ca62ca62ca62ca62ca62ca66abf6abf6abf6abf6abf6abf6abf6abf1fcf1fcf1fcf1fcf1fcf1fcf1fcf1fcf3a34c5cb3a34c5cb3a34c5cb3a34c5cb97bd5ea497bd5ea497bd5ea497bd5ea45f4bd460a0b42b9f5f4bd460a0b42b9f3e212a8dbca05d5cc1ded572435fa2a373306054c9582f3fd2733f6297e48ff6

theorem fits : start<2^(128*61) ∧ finish<2^(128*61) := by decide +kernel

set_option maxHeartbeats 50000000 in
theorem check : roll start 16384=finish := by decide +kernel

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Nor
