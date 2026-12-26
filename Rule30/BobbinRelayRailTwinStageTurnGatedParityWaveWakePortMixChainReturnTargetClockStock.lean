import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetClockRun

/-!
A common period-32 controller tail. Only the first 384 western sites encode the operation and operand.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option exponentiation.threshold 1024
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def patch : Bool → Bool → Bool → Bool → Bool → Nat
  | false,false,false,false,false => 0xda6f5914dcb9a68a930bf13ae8547f8c4e18b48aded58d65c7e3208d8886a5279865222cb2cb2cb2cb2cb2cb2cb2f840
  | false,false,false,false,true => 0xda6f5914dcb9a68a930bf13ae8547f8c4e18b48aded58d65c7e3208d8886a52790f9c5a28a28a28a28a28a28a28a33e4
  | true,false,false,false,false => 0xda6f5914dcb9a68a930c7ef5d745fc4a1e05862517131397b1c49cbe9fdb9fafb39db677b2cb2cb2cb2cb2cb2cb2f840
  | true,false,false,false,true => 0xda6f5914dcb9a68a930c7ef5d745fc4a1e05862517131397b1c49cbe9fdb44d35bb8cdf78a28a28a28a28a28a28a33e4
  | false,true,false,false,false => 0xda6f54cfb5489ac154ab9556b06dc5b6015d211a90f69e28b31286090af7df02a08bcf2cb2cb2cb2cb2cb2cb2cb2f840
  | false,true,false,false,true => 0xda6f54cfb5489ac154ab9556b06dc5b6015d211a90f69e28b31286090af7df031d3d7ca28a28a28a28a28a28a28a33e4
  | true,true,false,false,false => 0xdcb9a68a930bf13ae863121979d3be8388105da2335d75341ba2e173038f0349144c562cb2cb2cb2cb2cb2cb2cb2f840
  | true,true,false,false,true => 0xdcb9a68a930bf13ae863121979d3be8388105da2335d75341ba2e173038ef424cf4dd1a28a28a28a28a28a28a28a33e4
  | false,false,true,false,false => 0xda6f5914da6f5914da6f54cfb62521d7a7c7e77f203f83d5aaabc500f4953c8e6b4b5e01f2cb2cb2cb2cb2cb2cb2f840
  | false,false,true,false,true => 0xda6f5914da6f5914da6f54cfb62521d7a7c7e77f203f83d5aaabc500f4953c8e6c270690ca28a28a28a28a28a28a33e4
  | true,false,true,false,false => 0xda6f5914da6f54cfb62521b8609ea378d47347a9a5d4f612d48c540f47045df3aa6d8df78a28a28a28a28a28a28a33e4
  | true,false,true,false,true => 0xda6f5914da6f54cfb62521b8609ea378d47347a9a5d4f612d48c540f47045df3aa6df677b2cb2cb2cb2cb2cb2cb2f840
  | false,true,true,false,false => 0xda6f5914dcb9a68a930a09edb6e465962c6ddfe0d304c6d8207ffa317f4c958160f16cf2c9cb2cb2cb2cb2cb2cb2f840
  | false,true,true,false,true => 0xda6f5914dcb9a68a930a09edb6e465962c6ddfe0d304c6d8207ffa317f4c957cebc88dc0c128a28a28a28a28a28a33e4
  | true,true,true,false,false => 0xda6f5914dcb9a68a930aa19451075016f3f5e54f66a705648d5fb487c2db87a7939d5e00b2cb2cb2cb2cb2cb2cb2f840
  | true,true,true,false,true => 0xda6f5914dcb9a68a930aa19451075016f3f5e54f66a705648d5fb487c2db87cafe81aebe8a28a28a28a28a28a28a33e4
  | false,false,false,true,false => 0xda6f54cfb62521d7a73647c7af0fbca0289bda91cf034a908382408e6309dc91c83cf4d3b2cb2cb2cb2cb2cb2cb2f840
  | false,false,false,true,true => 0xda6f54cfb62521d7a73647c7af0fbca0289bda91cf034a908382408e6309dc91c83a2c738a28a28a28a28a28a28a33e4
  | true,false,false,true,false => 0xdcb9a68a930aa42ebc6e8d5a519e64158dfe96126505457e4df8d1f93e6ddc32668487ff5f0b2cb2cb2cb2cb2cb2f840
  | true,false,false,true,true => 0xdcb9a68a930aa42ebc6e8d5a519e64158dfe96126505457e4df8d1f93e6ddc32668487ff54e8a28a28a28a28a28a33e4
  | false,true,false,true,false => 0xda6f5914da6f54cfb62521b8609ea378d47347a9a5d4f612d48c540f47045df3aa6df677b2cb2cb2cb2cb2cb2cb2f840
  | false,true,false,true,true => 0xda6f5914da6f54cfb62521b8609ea378d47347a9a5d4f612d48c540f47045df3aa6d8df78a28a28a28a28a28a28a33e4
  | true,true,false,true,false => 0xdcb9a68a930c740a28bbb2ca102b71d85006b494936689bdda0cbaa55107687b30514bd3b2cb2cb2cb2cb2cb2cb2f840
  | true,true,false,true,true => 0xdcb9a68a930c740a28bbb2ca102b71d85006b494936689bdda0cbaa551078681f54673738a28a28a28a28a28a28a33e4
  | false,false,true,true,false => 0xda6f54cfb62521d7a73647c7af0fbcb3103fa37a7f497c1a0b228530fa12706466c0222cb2cb2cb2cb2cb2cb2cb2f840
  | false,false,true,true,true => 0xda6f54cfb62521d7a73647c7af0fbcb3103fa37a7f497c1a0b228530fa1270533dd2c5a28a28a28a28a28a28a28a33e4
  | true,false,true,true,false => 0xda6f5914dcb9a68a930a09edb6e4659065cf5798b0ccccc76521d99b92e738563c65d345f2cb2cb2cb2cb2cb2cb2f840
  | true,false,true,true,true => 0xda6f5914dcb9a68a930a09edb6e4659065cf5798b0ccccc76521d99b92e738563b3eac8cca28a28a28a28a28a28a33e4
  | false,true,true,true,false => 0xda6f54cfb5489ac154ab9556b06dc5b5fceae9573062a4f4139c0c9dcb9e8df41428da13b2cb2cb2cb2cb2cb2cb2f840
  | false,true,true,true,true => 0xda6f54cfb5489ac154ab9556b06dc5b5fceae9573062a4f4139c0c9dcb9e8e03cf19aa338a28a28a28a28a28a28a33e4
  | true,true,true,true,false => 0xda6f54cfb5489ac154ab98f25e00ab0a68a9555a106988bcec89ae04c8f4fd0b3bda622cb2cb2cb2cb2cb2cb2cb2f840
  | true,true,true,true,true => 0xda6f54cfb5489ac154ab98f25e00ab0a68a9555a106988bcec89ae04c8f4fd0c50b805a28a28a28a28a28a28a28a33e4

def tail := 0xda6f5914
def repeated := 0xda6f5914da6f5914da6f5914da6f5914da6f5914da6f5914da6f5914da6f5914

def control (f : Op) (w : Bool) :=
  (patch (f false false) (f false true) (f true false) (f true true) w % 2^384) |||
  (repeated <<< 384)

def supply (f : Op) (w : Bool) : Tape := fun i =>
  if i<640 then (control f w).testBit i else tail.testBit (i%32)

theorem uniform (f : Op) (w : Bool) (i : Nat) (l : 384≤i) :
    supply f w i=tail.testBit (i%32) := by
  have e : ∀j : Fin 256,repeated.testBit j.val=tail.testBit (j.val%32) := by
    decide +kernel
  rw [supply]
  split
  · rw [control,Nat.testBit_or,Nat.testBit_mod_two_pow,
      decide_eq_false (by omega),Bool.false_and,Bool.false_or,Nat.testBit_shiftLeft,
      decide_eq_true (by omega),Bool.true_and]
    have z := e ⟨i-384,by omega⟩
    dsimp only at z
    rw [show (i-384)%32=i%32 by omega] at z
    exact z
  rfl

def roll (z : Nat) := (z >>> 2) ^^^ ((z >>> 1) ||| z)

def sweep (z : Nat) : Nat → Nat
  | 0 => z
  | t+1 => roll (sweep z t)

def command (z : Nat) (t : Nat) : Pair :=
  ((sweep z t).testBit 1,(sweep z t).testBit 0)

/-- One truth table uses the opposite encoding of its operand. -/
def encode (f : Op) (w : Bool) :=
  if f false false && !f false true && f true false && !f true true then !w else w

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown
