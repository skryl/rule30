import Rule30.BobbinRelayRailTwinStageRaceGuardStable

/-!
A rear zero changes exactly the first trit of a thirteen-tick launch.
The same PLUS word then resets an arbitrary front to zero. Otherwise
it transmits every pulse and performs the ordinary marker-dependent
arithmetic update. These are local transfer certificates.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Double
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 100000000
set_option maxRecDepth 16000


def regular := pulse.take 13
def early := train pulse [] 33 ++ regular
def launch := Stage.before.reverse ++ (train pulse [] 2).reverse
def raw : Nat :=
  0x1e5eedf70efe161aed09ada5807789eaecf203d5c3e527abb3c80f503117c2a2e3bf8545c760c2a2e3fe53b4b00ef13d5d9e527abb3c80f5b882c02930ec185261dfc2a2e3fe53b4b11a6da3dd9e407ab6cf293d5d9e407ab6c

def supply (s : Tape) := Rec.concat raw.testBit 713 (Repeat.unscan early s)

theorem check :
    examine 711 raw [] launch (early.reverse ++ Turn.lead true)=true := by
  decide +kernel

theorem mask :
    Repeat.manyBits regular raw % 2^713=plusBits % 2^713 := by decide +kernel

theorem stable : Steady pulse pulse plusBits 713 := by
  apply steady <;> decide +kernel

theorem ready (s : Tape) :
    Repeat.unscan regular (Guard.pad plusBits 713 33 s)=supply s := by
  rw [Guard.pad,Guard.Stable.unpack (u:=regular) (Guard.Stable.part stable 13)]
  have e (u v : Trace) (s : Tape) :
      Repeat.unscan (u++v) s=Repeat.unscan v (Repeat.unscan u s) := by
    induction u generalizing s with
    | nil => rfl
    | cons a u ih => rw [List.cons_append,Repeat.unscan,ih,Repeat.unscan]
  have h : ∀i<713,plusBits.testBit i=fillTrace regular raw.testBit i := by
    intro i hi
    have g := congrArg (fun m : Nat => m.testBit i) mask.symm
    simpa only [Repeat.many_ok,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and] using g
  rw [supply,early,e]
  funext i
  rw [Rec.concat,Rec.concat]
  split
  · have g := Zero.Cycle.undo h regular i (by assumption)
    rw [Repeat.unpacked] at g
    exact g
  rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Double
