import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineGenerated

/-! Finite check from the 61-cell seed through tick 2^24.
Lane r is the frame beginning at depth 30 after 16384*r
ticks. Bits at the same site form a 1024-bit column. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Gap

def roll (u : Nat) : Nat → Nat
  | 0 => u
  | t+1 =>
    let v := roll u t
    v ^^^ ((v >>> 1024) ||| (v >>> 2048))

def lane (r u a : Nat) := ∀i : Nat,u.testBit (1024*i+r)=a.testBit i

theorem project {r u a : Nat} (h : lane r u a) (t : Nat) :
    lane r (roll u t) (travel a t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    intro i
    rw [roll,travel,Return.delta,Nat.testBit_xor,Nat.testBit_xor,
      Nat.testBit_or,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftRight,
      Nat.testBit_shiftRight,Nat.testBit_shiftRight,ih,
      show 1024+(1024*i+r)=1024*(1+i)+r by omega,
      show 2048+(1024*i+r)=1024*(2+i)+r by omega,ih,ih]

def tile (w x : Nat) := x*((2^1024-1)/(2^w-1))

def stack : List Nat → Nat
  | [] => 0
  | x::xs => x ||| (stack xs <<< 1024)

def marks : List Nat → Nat
  | [] => 0
  | j::js => (1 <<< (1024*j+1023)) ||| marks js

theorem absent (js : List Nat) (i r : Nat) (l : r+1<1024) :
    (marks js).testBit (1024*i+r)=false := by
  induction js with
  | nil => simp [marks]
  | cons j js ih =>
    rw [marks,Nat.testBit_or,ih,Bool.or_false,Nat.testBit_shiftLeft]
    apply Bool.eq_false_iff.mpr
    intro f
    rw [Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_one_eq_true_iff_self_eq_zero] at f
    omega

set_option exponentiation.threshold 80000

def matrix := stack [
  tile 1024 0xe4fa4ca60a42149467c22e76b40d2d18496cf1eef29598960154328fa31c92b07cddcc983fc26df897e4939efef76a1c1c2ce834b8922ee68c6e59471d8c8dc76414f072c37dbbb968bff2222afe349eb5fc050ac77821f380fc48eb90458653ebef16c958c4d942bee0ff9e7edae6faadeea096e50a1be7ca3cf20a81a7e122,
  tile 1024 0x4438ef7fd5b2424cc8442140e8426e671816860ea0576cf80e41fc3131c5441ff02698f098b1bfa49bd5b698ee1afbeeedee7d45418c3aa37302bda9e1fd3cb0424e5aca695502a43feaf84cedf1db51d369c186d459f1111cd117fa2c1ecc8ff6502d452456ff4c6c7b6f94eba94ed826913acd3582a74a61925662fc26b420,
  tile 1024 0x2f7cd1a8c7a49d6dad30ffd51de419e81a81878995aab3317dacad5c6c555bc0b0a545225d9dc018f93c28c4482b093f74d16b077d3c7de9e73a2bf881cc87ddd0832e57385b629252cf002ae21be617e57e78766a554cce825352a393aaa43f4f5abadda2623fe706c3d73bb7d4f6c08b2e94f882c3821618c5d4077e337822,
  tile 512 0x2542f7741f99f653b78f27746df87821b4ee219ddac71c15779e2e259b794e0ddabd088be06609ac4870d88b920787de4b11de622538e3ea8861d1da6486b1f2,
  tile 256 0xa3e2a0013dbdc928f9645d7b18e0caf0d60510e55058f4271b83bd2b38dc73f4,
  tile 256 0x136a24c7cdb3bf2246866d3e9267ead3763ee467cacb942b3d7bbf64cae1d41e,
  tile 256 0xe6d277f1661fb4055a1994d7556e1ffa8aff8ec8b346142369991deadf9acfd8,
  tile 256 0x550f9cc5e3bfbe5964243a656bd41e5daaf0633a1c4041a69bdbc59a942be1a2,
  tile 128 0x5cbb249871541e97caf7ce9f18e70b6f,
  tile 128 0x843639a0ad7624e97bc9c65f5289db16,
  tile 64 0xbebfd2df41402d20,
  tile 32 0xff3193d3,
  tile 32 0xf2940d6b,
  tile 16 0x8330,
  tile 16 0xcdce,
  tile 16 0x6fd7,
  tile 16 0x629d,
  tile 8 0xb1,
  tile 8 0xb4,
  0,
  tile 4 0x6,
  tile 2 0x1,
  tile 2 0x1,
  0, tile 1 0x1, 0, tile 1 0x1, tile 1 0x1, tile 1 0x1, 0, tile 1 0x1, 0, 0, tile 1 0x1, tile 1 0x1, tile 1 0x1, 0, 0, 0, 0, tile 1 0x1, 0, 0, tile 1 0x1, tile 1 0x1, 0,
  tile 1 0x1, tile 1 0x1, 0, 0, tile 1 0x1, 0, 0, 0, 0, tile 1 0x1, tile 1 0x1, tile 1 0x1, tile 1 0x1, 0, tile 1 0x1, tile 1 0x1, 0, 0, tile 1 0x1, 0, tile 1 0x1, tile 1 0x1, tile 1 0x1]

def correction : List Nat := [0, 7, 8, 10, 12, 14, 17, 20, 22, 23, 24, 25, 28, 29, 30, 32, 35, 39, 40, 42, 44, 45, 47, 49, 50, 54, 58, 59, 61, 63, 64, 65, 68]

def finish := (matrix >>> 1) ^^^ marks correction

set_option maxHeartbeats 300000000 in
theorem checked : roll matrix 16384=finish := by decide +kernel

theorem link (r i : Nat) (l : r+1<1024) :
    finish.testBit (1024*i+r)=matrix.testBit (1024*i+(r+1)) := by
  rw [finish,Nat.testBit_xor,absent _ _ _ l,Bool.xor_false,Nat.testBit_shiftRight,
    show 1+(1024*i+r)=1024*i+(r+1) by omega]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Gap
