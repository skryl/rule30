import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightGrowth

/-!
Finite descending ranks bound gaps between sensitivity events and forced highs.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def uses (w : Nat) := gate w != gate (w ^^^ 1)

def sets (w : Nat) := gate w && gate (w ^^^ 1)

/-- Rank while the first input is ignored. One nibble per six-bit word. -/
def useRank (w : Nat) :=
  ((0x3100110031420032210011001142000021001100311200313142110011520000 : Nat) >>> (4*(w%64))) %16

/-- Rank while a forced high is absent. One nibble per nine-bit word. -/
def setRank (w : Nat) :=
  ((0x943582421400141874178263540034144425873114009417840054228200152314b85741840024185417822354004224841534228400a417140054528700222184383443140012187415828354003314441587311400341284005242340017364425554114009415841784235400342454178223840024158400626357004393943884431400141874158283540033144425873114009417840054428400173614485741840024185417822354003224841784238400a417140054525500221114b85741840024185417822354004224442587411400941584005442840017364425873114009417841782235400b424741782831400941714008423840034a4 : Nat) >>> (4*(w%512))) %16

theorem bounds : ∀i : Fin 512, useRank i.val<6 ∧ setRank i.val<12 := by
  decide +kernel

def certificate (w : Nat) :=
  (uses w || decide (useRank (advance w)<useRank w)) &&
  (sets w || decide (setRank (advance w)<setRank w))

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
