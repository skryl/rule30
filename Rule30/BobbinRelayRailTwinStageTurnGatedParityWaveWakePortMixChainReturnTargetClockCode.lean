import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetClockSeed

/-!
Thirteen pair instructions choose the new high digit. Five ticks then form one physical decrement.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def controls : Bool → Bool → Bool → Bool → Nat
  | false,false,false,false => 180224
  | true,false,false,false => 36880384
  | false,true,false,false => 2883584
  | true,true,false,false => 34340864
  | false,false,true,false => 12107776
  | true,false,true,false => 11534336
  | false,true,true,false => 37421056
  | true,true,true,false => 46280704
  | false,false,false,true => 9309184
  | true,false,false,true => 9220611
  | false,true,false,true => 33762304
  | true,true,false,true => 720896
  | false,false,true,true => 48431104
  | true,false,true,true => 12116016
  | false,true,true,true => 11715264
  | true,true,true,true => 46137344

def selectGate (f : Op) : Feed :=
  let a := controls (f false false) (f false true) (f true false) (f true true)
  fun i => (a.testBit (2*i),a.testBit (2*i+1))

def clock : Feed := fun i => (i%5==0,i%5==0 || i%5==4)

def silence : Feed := fun _ => (false,false)

def prepare (b w : Bool) := deliver (initial b w) silence 32

def record (b h : Bool) : Mask :=
  let a := (if b then 33484251 else 1651507) + if h then 67108864 else 0
  ⟨a,134217727 - a⟩

theorem decrement : ∀b h,deliver (record b h) clock 5=record (!b) ((!b) ^^ h) := by
  decide +kernel

private def truth (a b c d : Bool) : Op :=
  fun x y => if x then if y then d else c else if y then b else a

private theorem table : ∀a c e g b w,
    let f := truth a c e g
    deliver (deliver (prepare b w) (selectGate f) 13) clock 40=record b (f b w) := by
  decide +kernel

theorem change (f : Op) (b w : Bool) :
    deliver (deliver (prepare b w) (selectGate f) 13) clock 40=record b (f b w) := by
  have a : truth (f false false) (f false true) (f true false) (f true true)=f := by
    funext x y
    cases x <;> cases y <;> rfl
  have t := table (f false false) (f false true) (f true false) (f true true) b w
  rw [a] at t
  exact t

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown
