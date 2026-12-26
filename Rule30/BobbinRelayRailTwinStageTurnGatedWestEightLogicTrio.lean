import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicBand

/-!
Three closed sets of physical prefixes for the two-command controller
3 then 6. A register in A stays in A, whereas B and C exchange.
The high eastern word remains unrestricted on every transition.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def a : Band := ⟨243,0x1011001100010010100100010001001100010010000100001011000000000010100000110000001000110000000100000001001000010000101100000000001⟩
def a1 : Band := ⟨177,0x410004000500440000000500010041044104000001000404400405000100000001000400010044004000010001000104410000000500040040040500010001⟩
def b : Band := ⟨190,0x480840004008080008000800400800000808400008000000080048004000000048080000400800000000480000000000000840000800000000004000400000⟩
def b1 : Band := ⟨87,0x8000822220000020000002002000200280008002202000000020802020000002802002200000200000008000200000228000a002002000000020802000000000⟩
def c : Band := ⟨22,0x80008000800000000000800080000000800080000000800000008000800080008000800080000000000080000000000000008000000080000000800080008000⟩
def c1 : Band := ⟨207,0x4000000040000000400040000000004000000000400000004000400000000000400000004000000000004000400000400000000040000000400040004⟩

theorem launchA : a.test three a1=ones side := by decide +kernel
theorem launchB : b.test three b1=ones side := by decide +kernel
theorem launchC : c.test three c1=ones side := by decide +kernel
theorem finishA : a1.test six a=ones side := by decide +kernel
theorem finishB : b1.test six c=ones side := by decide +kernel
theorem finishC : c1.test six b=ones side := by decide +kernel

inductive Mark where
  | steady
  | first
  | second
deriving DecidableEq, Repr

def band : Mark → Band
  | .steady => a
  | .first => b
  | .second => c

def mid : Mark → Band
  | .steady => a1
  | .first => b1
  | .second => c1

def flip : Mark → Mark
  | .steady => .steady
  | .first => .second
  | .second => .first

theorem flip_twice (m : Mark) : flip (flip m)=m := by cases m <;> rfl

variable {w : Nat} {m : Mark}

theorem half (h : (band m).Holds w) : (mid m).Holds (transfer three w) := by
  apply Band.drive _ h
  cases m
  · exact launchA
  · exact launchB
  · exact launchC

theorem restore (h : (mid m).Holds w) : (band (flip m)).Holds (transfer six w) := by
  apply Band.drive _ h
  cases m
  · exact finishA
  · exact finishB
  · exact finishC

def round (w : Nat) := transfer six (transfer three w)

theorem exchange (h : (band m).Holds w) : (band (flip m)).Holds (round w) :=
  restore (half h)

theorem double (h : (band m).Holds w) : (band m).Holds (round (round w)) := by
  simpa only [flip_twice] using exchange (exchange h)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio
