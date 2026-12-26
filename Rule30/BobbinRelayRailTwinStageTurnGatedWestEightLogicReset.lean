import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicStore

/-!
A reusable NOR register. In the convention B=1 and C=0, three
successive toggles implement NOT. Commands 1,2 first force the
logical pin low and 3,8,3,6 finish the reset into C. At either
choice the pin after two commands already gives the answer.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def one : Op := ⟨0,true⟩
def two : Op := ⟨1,false⟩
def eight : Op := ⟨4,false⟩

def on1 : Band := ⟨85,0x8000822220000020000002002000200280008002202000000020802020000002802002200000200000008000200000228000a002002000000020802000000000⟩
def off1 : Band := ⟨205,0x4000000040000000400040000000004000000000400000004000400000000000400000004000000000004000400000400000000040000000400040004⟩
def on2 : Band := ⟨70,0x8000800080000000000080008000000080008000000080000000800080008000800080008000000000008000000000000000800000008000000080008000800⟩
def off2 : Band := ⟨38,0x222002000220200020002000022000002020020020000000200022000200000022200000022000000000220000000000002002002000000000000200020000⟩
def both3 : Band := ⟨87,0x4800401000004010100008100000480008005000000008101000081000004810000048100000400050000000000008100000500000000810500008100000481⟩
def both4 : Band := ⟨234,0x8808800888000028280080008000a0088000800808008020200880008000a008880080088800202820088000000080008008800808008020000880008000a008⟩
def both5 : Band := ⟨87,0x2020022000202228002802222020000a0000000020200220002882220020020a002002220020022820088000202002000000200020200222002882220020000a⟩

def stage1 (x : Bool) := if x then on1 else off1
def stage2 (x : Bool) := if x then on2 else off2

theorem send1 (x : Bool) : (state x).test one (stage1 x)=ones side := by
  cases x <;> decide +kernel
theorem send2 (x : Bool) : (stage1 x).test two (stage2 x)=ones side := by
  cases x <;> decide +kernel
theorem send3 (x : Bool) : (stage2 x).test three both3=ones side := by
  cases x <;> decide +kernel
theorem send4 : both3.test eight both4=ones side := by decide +kernel
theorem send5 : both4.test three both5=ones side := by decide +kernel
theorem send6 : both5.test six c=ones side := by decide +kernel

def nor (x d : Bool) := !(x || d)
def head (d : Bool) := if d then [one,two] else [three,six]
def tail (d : Bool) := if d then [three,eight,three,six] else [three,six,three,six]
def block (d : Bool) := head d ++ tail d

variable {w : Nat} {x : Bool}

theorem forced (h : (state x).Holds w) :
    (stage2 x).Holds (transfer two (transfer one w)) :=
  Band.drive (send2 x) (Band.drive (send1 x) h)

theorem reset (h : (state x).Holds w) : c.Holds (compute (block true) w) :=
  Band.drive send6 (Band.drive send5 (Band.drive send4 (Band.drive (send3 x) (forced h))))

theorem early (h : (state x).Holds w) (d : Bool) :
    (compute (head d) w).testBit 3=nor x d := by
  cases d
  · rw [nor,Bool.or_false]
    exact visible (invert h)
  change (transfer two (transfer one w)).testBit 3=_
  rw [Band.lowBit (forced h) _ (by decide)]
  cases x <;> decide +kernel

theorem update (h : (state x).Holds w) (d : Bool) :
    (state (nor x d)).Holds (compute (block d) w) := by
  cases d
  · have u := invert (invert (invert h))
    rw [Bool.not_not] at u
    rw [nor,Bool.or_false]
    exact u
  simpa only [nor,Bool.or_true,Bool.not_true] using reset h

theorem gate (h : (state x).Holds w) (d : Bool) :
    (compute (head d) w).testBit 3=nor (w.testBit 3) d ∧
    (compute (block d) w).testBit 3=(compute (head d) w).testBit 3 ∧
    (state ((compute (block d) w).testBit 3)).Holds (compute (block d) w) := by
  have e := update h d
  rw [early h d,visible e,visible h]
  exact ⟨rfl,rfl,e⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio
