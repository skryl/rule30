import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionCheck

/-!
For any two Boolean functions of the live pair, independently choose the address and the value written there.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Packed

def signature (f : Op) :=
  (f false false).toNat+2*(f false true).toNat+
    4*(f true false).toNat+8*(f true true).toNat

def script (g h : Op) := word (signature g) (signature h)

def index (u v : Bool) := 2*u.toNat+v.toNat

theorem small (f : Op) : signature f<16 := by
  unfold signature
  cases f false false <;> cases f false true <;> cases f true false <;> cases f true true <;> decide

theorem read (f : Op) (u v : Bool) : (signature f).testBit (index u v)=f u v := by
  have z : ∀a b c d u v : Bool,
      (a.toNat+2*b.toNat+4*c.toNat+8*d.toNat).testBit (index u v)=
      (if u then if v then d else c else if v then b else a) := by decide +kernel
  unfold signature
  rw [z]
  cases u <;> cases v <;> rfl

private theorem lookup (g h : Op) (u v : Bool) :
    let j := 4*signature g+index u v
    j<64 ∧ first j=u ∧ second j=v ∧
    column (signature h) j=script g h ∧ flag j=g u v ∧ high (signature h) j=h u v := by
  intro j
  have q := small g
  have p : index u v<4 := by cases u <;> cases v <;> decide
  have d : j/4=signature g := by unfold j;omega
  have r : j%4=index u v := by unfold j;omega
  have z : ∀k : Fin 16,∀a b : Bool,
      first (4*k.val+index a b)=a ∧ second (4*k.val+index a b)=b := by decide +kernel
  obtain ⟨m,n⟩ := z ⟨signature g,q⟩ u v
  refine ⟨by unfold j;omega,m,n,?_,?_,?_⟩
  · rw [column,d,script]
  · rw [flag,d,r,read]
  rw [high,r,read]

theorem choices (g h : Op) : Routes (script g h) 44 g h := by
  intro u v
  obtain ⟨j,a,b,c,d,e⟩ := lookup g h u v
  have s := inspect j (all ⟨signature h,small h⟩)
  dsimp only at s
  rw [a,b,c,d,e] at s
  exact s

end Packed

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
