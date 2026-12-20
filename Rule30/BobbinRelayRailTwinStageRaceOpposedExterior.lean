import Rule30.BobbinRelayRailTwinStageRaceOpposedPhysical

/-!
All initial configurations use the same 713 bits at and west
of site zero, followed by one common 908-bit repeating word.
Only a finite patch strictly to the east may vary.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


def western := supply down
def cycle := Repeat.unscan (pulse.take 2) down

theorem quiet (a b : Bool) (k m r : Nat) (p : Int) (e : ↑(cut k m)<p) :
    setup a b k m r p=false := by
  rw [setup,shift,RingScan.row,if_pos (by omega)]

theorem identical (a b : Bool) (k m r i : Nat) :
    setup a b k m r (-↑i)=western i := by
  rw [setup,shift,RingScan.row,if_neg (by omega),
    show (-(-↑i-↑(cut k m):Int)).toNat=cut k m+i by omega]
  exact congrFun (material a b k m r down) i

theorem literal : western=Rec.concat
    (Repeat.unscan (pulse.take 2) minusBits.testBit) 713 cycle := by
  rw [western,supply,←ready,Guard.pad,Guard.Stable.repeatable
    (show Repeat.unscan pulse down=down from Guard.Stable.stable _ _)]
  exact Guard.Stable.unpack (Guard.Stable.part Guard.Stable.base 2) down

theorem tail : drop cycle 908=cycle := by
  have s : down=Guard.Stable.segment false down := Guard.Stable.expose (fun _ => false) 0
  change drop (Repeat.unscan (pulse.take 2) down) 908=cycle
  rw [s,Guard.Stable.segment,minus,Guard.Stable.unpack
    (Guard.Stable.part (Guard.Stable.guard false) 2),Guard.Stable.unpack
    (Guard.Stable.part Guard.Stable.base 2),show 908=195+713 by rfl,Rec.split,Rec.tail,Rec.tail]
  rfl

theorem periodic (a b : Bool) (k m r i : Nat) :
    setup a b k m r (-↑(713+908+i))=setup a b k m r (-↑(713+i)) := by
  rw [identical,identical,literal,Nat.add_assoc]
  rw [Rec.concat,Rec.concat,if_neg (by omega),if_neg (by omega), Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
  exact congrFun tail i

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed
