import Rule30.WatchHeadCanalSoloEdgeStep

/-! The input and the regenerated contact are both at an eastern
edge. Nothing beyond either word is prescribed. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Edge
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)
open Plan.Packed (join pack pack_bit pack_lt ones)
open Packet (evolve)
open Wait (rawStep roll socket bridge Waiting Miss Returns visit)
open Packet (agree)

def source (b : Bool) :=
  join 1 342 0x1a581adf6428f6a9bad765d56cea5af7613e79a3a2cc158b641cec084df9bd2e042ff139c3f7ff2a9c7f2a b.toNat
def gate (signal : Bool) :=
  join 1 152 0x639cc20a9955792e042ff139c3f7ff2a9c7f2a signal.toNat
def widths (b : Bool) := if b then
  [336,331,327,322,316,311,306,302,298,297,291,283,
   276,268,263,256,251,249,241,237,232,229,225,223,
   216,210,204,200,196,189,185,177,174,170,164,153]
  else
  [339,334,327,321,317,312,306,301,298,295,292,283,
   280,274,266,260,252,248,242,238,232,226,220,216,
   209,201,198,194,189,184,179,173,170,166,162,153]
def sendWidths :=
  [148,143,140,133,127,123,120,116,111,106,98,94,88,82,76,68,65,59,56,51,35]
def lockWidths :=
  [148,144,139,134,128,123,116,109,104,99,94,88,84,77,70,66,61,56,32]

theorem toGate (b : Bool) : path 124 343 (source b) (widths b)=true := by
  cases b <;> decide +kernel

theorem toSend : path 32 153 (gate true) sendWidths=true := by decide +kernel
theorem toLock : path 32 153 (gate false) lockWidths=true := by decide +kernel

theorem edgeBit (b : Bool) :
    (source b).testBit 342=b ∧ (gate b).testBit 152=b := by
  cases b <;> decide +kernel

theorem complete (b : Bool) : agree 153 (roll (source b) 36) (gate (!b))=true := by
  cases b <;> decide +kernel

theorem reached : agree 35 (roll (gate true) 21) (Retry.slot true)=true := by
  decide +kernel

theorem shut : agree 32 (roll (gate false) 19) closed=true := by decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Edge
