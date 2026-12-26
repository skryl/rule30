import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetBinaryCode

/-!
The intermediate XOR write controls the next accumulator independently of the two eastern cells.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def travel : Nat → List Bool → List Bool × List Bool
  | 0,l => ([],l)
  | n+1,l =>
    let v := travel n (front l)
    (l.take 2 ++ v.1,v.2)

def reference (f : Op) := (travel 9 (signal f false false false false)).1

private def truth (a c e g : Bool) : Op :=
  fun b w => if b then if w then g else e else if w then c else a

private theorem table : ∀a c e g b k u v,
    let f := truth a c e g
    travel 9 (signal f b k u v)=(reference f,[true,true,false,f b (b ^^ k)]) := by
  decide +kernel

/-- The new operand is k at the literal first write. The other two
    data cells may vary independently of k and the accumulator b. -/
theorem route (f : Op) (b k u v : Bool) :
    travel 9 (signal f b k u v)=(reference f,[true,true,false,f b (b ^^ k)]) := by
  have a : truth (f false false) (f false true) (f true false) (f true true)=f := by
    funext x y
    cases x <;> cases y <;> rfl
  have t := table (f false false) (f false true) (f true false) (f true true) b k u v
  rw [a] at t
  exact t

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary
