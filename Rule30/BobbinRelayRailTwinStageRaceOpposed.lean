import Rule30.BobbinRelayRailTwinStageRaceGuardProgram
import Rule30.BobbinRelayRailTwinStageTurnRun

/-!
Use the rear endpoint of the two-ended training line to reset or
retain the opposite count. A single phase of fixed MINUS stock
covers both outcomes.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 100000000
set_option maxRecDepth 16000


def raw : Nat :=
  0x7a8188be15171ff29da588d37f4b1026b696234dfd2c03bc4f5767949eaecf280f5767926c22e3fe53b4b11a6b696234dfd319df8ff5c3e501eb87ca4f5767926c22e3c18517911a6fe9628d35b4b11a6fe9628d3532899f29
def early := train pulse [] 34 ++ [cold]
def launch := hot :: (train pulse [] 3).reverse

def plate (s : Tape) := Rec.concat raw.testBit 713 (Repeat.unscan early s)
def supply (s : Tape) := Repeat.unscan [hot] (plate s)

theorem check :
    examine 711 raw [] launch (early.reverse ++ Turn.lead true)=true := by decide +kernel

theorem mask :
    Repeat.nextBits cold raw % 2^713=minusBits % 2^713 := by decide +kernel

theorem ready (s : Tape) :
    Repeat.unscan [cold] (Guard.pad minusBits 713 34 s)=plate s := by
  rw [Guard.pad,Guard.Stable.unpack (u:=[cold]) (Guard.Stable.part Guard.Stable.base 1)]
  have e (u : Trace) (s : Tape) :
      Repeat.unscan (u++[cold]) s=Repeat.unscan [cold] (Repeat.unscan u s) := by
    induction u generalizing s with
    | nil => rfl
    | cons a u ih => rw [List.cons_append,Repeat.unscan,ih,Repeat.unscan];rfl
  have h : ∀i<713,minusBits.testBit i=fillTrace [cold] raw.testBit i := by
    intro i hi
    have g := congrArg (fun m : Nat => m.testBit i) mask.symm
    change _=fill cold raw.testBit i
    simpa only [Repeat.next_ok,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and] using g
  rw [plate,early,e]
  funext i
  rw [Rec.concat,Rec.concat]
  split
  · have g := Zero.Cycle.undo h [cold] i (by assumption)
    rw [Repeat.unpacked] at g
    exact g
  rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed
