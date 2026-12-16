import Rule30.CopperGuardHarborPortSingleResult
import Rule30.CopperGuardHarborPortTwin
/-! An internal seven-bit word marks the first failed trial
on both autonomous starts. Diagnostic times here are relative
to the separate continuations at tick 2560. -/
namespace Rule30.Copper.GuardHarbor
open Coupler.Beat (Pair FirstPair)
open Center.Reverse (word short)
open Center (word_bit)
open Center.Masks (pre pre_step)
open Quick.Decade (ground packed clock)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option Elab.async false

variable {x : Row} {a : Int} {d p t s : Nat}

open Quick.Decade (row round)
namespace Port
variable {y : Row} {v k i : Nat}

namespace Single

variable {b : Bool}

theorem initial (b : Bool) : Ready (Twin.start b) := by
  apply Port.begin (load (Twin.survived b).1).1
  rw [pack]
  cases b <;> decide +kernel

theorem prepared (b c : Bool) : Ready (Twin.branch b c) := by
  have p : Passes (Twin.start b) 128 := by
    cases b
    · exact fun j l => Port.low.1.1 j (by omega)
    · exact fun j l => Port.high.1.1 j (by omega)
  intro i l
  rw [Twin.written, if_neg (by omega)]
  exact p.restored (initial b) i l

theorem low : first (Twin.start false) 16388 :=
  follow (initial _) Port.low.1 (by decide) Port.low.2

theorem high : first (Twin.start true) 16288 :=
  follow (initial _) Port.high.1 (by decide) Port.high.2

theorem raised : first (Twin.branch false true) 13920 :=
  follow (prepared _ _) Port.raised.1 (by decide) Port.raised.2

theorem lowered : first (Twin.branch true false) 15488 :=
  follow (prepared _ _) Port.lowered.1 (by decide) Port.lowered.2

end Single

end Port

end Rule30.Copper.GuardHarbor
