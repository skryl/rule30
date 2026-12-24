import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainOrbitSlab
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainDivideTable

/-! Literal, pulse-preserving records for any rear preset. Their lengths and step times depend on the preset alone. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {n d i j B m : Nat} {x : Tape}

def size (d : Nat) := span (d+1)
def rate (d : Nat) := 990+76*d
def block (d : Nat) (b : Bool) := Rec.concat (Bundle.plate b).testBit 1120
  (Rec.concat (Race.Guard.bits false).testBit 195
    (Rec.concat Choice.bits.testBit 635 (Choice.copies (3+(d+1)) bridge)))

theorem rate_eq (d : Nat) : gain d=phase d+rate d := by
  unfold gain phase rate;omega

theorem blockLock (d : Nat) (b : Bool) : Locked (size d) (block d b) := by
  have t : Locked 1687 Twin.selector := locked Stream.stable
  have a := t.many bridgeLock (3+(d+1))
  have v := (locked Choice.stable).concat a
  have g := (locked (Race.Guard.Stable.guard false)).concat v
  rw [show size d=1120+(195+(635+(1687*(3+(d+1))+13098))) by unfold size span;omega]
  exact (locked (Bundle.steadyBits b)).concat g

theorem origin (h : Reread.Ready x n i j false (seed (d+1))) :
    drop (steps x 28) n=block d (j != 0) := by
  obtain ⟨a,t⟩ := Double.ready (Double.runs h.ends.back h.fixed) h.supply
  have b : drop (steps x 28) (n+407)=Rec.concat Race.plus 713
      (Rec.concat (Race.Guard.bits false).testBit 195
        (Rec.concat Choice.bits.testBit 635 (Choice.copies (3+(d+1)) bridge))) := t
  obtain ⟨c,e⟩ := Stage.unpack b
  unfold block
  exact Orbit.glue (Bundle.joinPlate h.fixed a c) e

theorem interval (h : Reread.Ready x n (B+i) j false (seed (d+1))) :
    Window (steps x (28+15*B)) n (size d) (block d (j != 0)) := by
  have a : Window (steps x 28) n (size d) (block d (j != 0)) :=
    fun z _ => congrFun (origin h) z
  have k : At (steps (steps x 28) (15*B)) n (train pulse [] B) := by
    rw [At,train_len,show pulse.length=15 from rfl]
    exact Renew.prefixTrain h.ends.front (by omega)
  rw [steps_add]
  exact ((blockLock _ _) a k).1

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
