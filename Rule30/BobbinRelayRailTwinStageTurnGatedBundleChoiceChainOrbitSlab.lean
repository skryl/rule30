import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainOrbitBlock

/-! At the local entrance only the rear sign chooses between the two records. The common front train lasts long enough to put any stage in the new initial row without changing its record. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Orbit
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 12000000

variable {x : Tape} {n i j B m : Nat} {f : Tape → Tape}

theorem installed (h : Reread.Ready x n i j false (seed 1)) :
    drop (steps x 28) n=slab (j != 0) := by
  obtain ⟨a,t⟩ := Double.ready (Double.runs h.ends.back h.fixed) h.supply
  have b : drop (steps x 28) (n+407)=Rec.concat Race.plus 713
      (Rec.concat (Race.Guard.bits false).testBit 195
        (Rec.concat Choice.bits.testBit 635 (Choice.copies 4 bridge))) := t
  obtain ⟨c,d⟩ := Stage.unpack b
  unfold slab
  exact glue (Bundle.joinPlate h.fixed a c) d

theorem waits (h : Reread.Ready x n i j false (seed 1)) (l : m≤i) :
    Window (steps x (28+15*m)) n 21796 (slab (j != 0)) := by
  have a : Window (steps x 28) n 21796 (slab (j != 0)) :=
    fun z _ => congrFun (installed h) z
  have k : At (steps (steps x 28) (15*m)) n (train pulse [] m) := by
    rw [At,train_len,show pulse.length=15 from rfl]
    exact Renew.prefixTrain h.ends.front l
  rw [steps_add]
  exact ((slabLock _) a k).1

def start (f : Tape → Tape) (n B : Nat) := steps (tape f n) (15*B)

theorem record (p : Supports f n B i j) (r : Nat) :
    Window (start f n B) (stop n r) 21796 (slab (j-r != 0)) := by
  have h := funded p r (seed 1)
  have v : B+181*r≤level B r+value i j r := by unfold level;omega
  intro q l
  rw [start,visible _ _ _ _ _ (by omega),
      show age r+15*B=28+15*(B+181*r) by unfold age;omega]
  exact waits h v q l

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Orbit
