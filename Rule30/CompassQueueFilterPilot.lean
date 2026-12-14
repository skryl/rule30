import Rule30.CompassQueueFilterSight
import Rule30.CompassQueueAlarmCode

/-!
A direct check on the original Queue encoding of the three-entry
marked pilot, and a delayed pair for one-rule empty-tape halting.
The finite words are too short to contain all 64 words of length
six. The simultaneous check of the transition tables still succeeds.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Filter
open Plan (pilot)
open Plan.Packed (update)
open Quad.Compact (Suffix)
open Packet (evolve)
open CTS (initial next halted)

private def payload (p : CTS.Program) (n : Nat) :=
  List.ofFn fun z : Fin (n*p.size) =>
    let i : Fin p.size := ⟨z.val/n%p.size,Nat.mod_lt _ p.positive⟩
    (signals (p.rules i)).testBit (z.val%n)

private theorem pilot_data : data pilot.prog = payload pilot.prog 5 := by
  have e : width pilot.prog=5 := by
    change max (Nat.log2 19) (max (Nat.log2 26) (max (Nat.log2 0) 0)) + 1 = 5
    simp [Nat.log2]
  change payload pilot.prog (width pilot.prog) = _
  rw [e]

theorem pilot_clock : (panel pilot.prog).P=524288 := by
  rw [panel,pilot_data]
  decide +kernel

theorem pilot_raw (d : Nat) : Suffix (panel pilot.prog).e.seed (-↑d) (67239<<<d) := by
  intro i
  change _ = HeadSplit.header (data pilot.prog).length (Watched.pack (data pilot.prog)) _
  rw [pilot_data,show (payload pilot.prog 5).length=15 by decide +kernel,
    show Watched.pack (payload pilot.prog 5)=851 by decide +kernel,Nat.testBit_shiftLeft]
  by_cases lo : i≥d
  · rw [decide_eq_true lo,Bool.true_and,show -↑d+(i:Int)=↑(i-d) by omega]
    by_cases z : i-d<17
    · have bit : ∀ r : Fin 17, (67239:Nat).testBit r.val = HeadSplit.header 15 851 r.val :=
        by decide +kernel
      exact bit ⟨_,z⟩
    rw [HeadSplit.above _ _ _ (by omega)]
    exact Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le (by decide : 67239<2^17) (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [decide_eq_false lo,Bool.false_and,HeadSplit.header,if_neg (by omega),if_neg (by omega)]

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private theorem pilot_return : evolve (67239<<<14) (2^14)=67239<<<14 := by decide +kernel

/-- The 28 raw bits seen at site 14 start with 1100011. All inputs
give the same word, and every three-state table must leave its live
states while reading it. -/
theorem pilot_fourteen (m : Three.M) :
    ¬m.Exact (Mark pilot) (fun z => column ((code pilot.prog).row z) 14) :=
  blocked (p:=pilot) (pilot_raw 14) pilot_return
    (by rw [pilot_clock]; decide) 28 28 (by decide) (by decide +kernel) m

theorem pilot_thirteen (m : Three.M) :
    ¬m.Exact (Mark pilot) (fun z => column ((code pilot.prog).row z) 13) :=
  blocked (p:=pilot) (pilot_raw 14) pilot_return
    (by rw [pilot_clock]; decide) 27 28 (by decide) (by decide +kernel) m

theorem pilot_twenty (m : Three.M) :
    ¬m.Exact (Mark pilot) (fun z => column ((code pilot.prog).row z) 20) :=
  blocked (p:=pilot) (pilot_raw 14) pilot_return
    (by rw [pilot_clock]; decide) 34 34 (by decide) (by decide +kernel) m

private theorem one_raw : Suffix (panel repeatOne).e.seed (-25) (15<<<25) := by
  intro i
  change _ = Alarm.seed _
  rw [Nat.testBit_shiftLeft,show 15=Plan.Packed.ones 4 by decide,Plan.Packed.ones_bit,
    Alarm.seed_bit]
  by_cases e : i≥25
  · simp [e,show i-25<4 ↔ 0≤(-25:Int)+i ∧ (-25:Int)+i≤3 by omega]
  simp [e,show ¬(0≤(-25:Int)+i ∧ (-25:Int)+i≤3) by omega]

private theorem one_return : evolve (15<<<25) (2^14)=15<<<25 := by decide +kernel

/-- The halting tape 00 and nonhalting 0001 agree at site 0 for
these first 26 ticks. No three-state filter can keep both outcomes
possible through this particular word. -/
theorem one_zero (m : Three.M) :
    ¬m.Exact (fun w => Halts next halted (initial repeatOne w))
      (fun w => column ((code repeatOne).row w) 0) :=
  pair (P:=fun w => Halts next halted (initial repeatOne w))
    finishes (Alarm.nonempty (w:=[false,false,false,true]) (by simp))
    (aligned (n:=2369) one_raw one_return ⟨0,by rw [Alarm.stamped]; decide +kernel⟩)
    (aligned one_raw one_return ⟨13,by rw [Alarm.stamped]; decide +kernel⟩)
    25 26 (by decide) (by decide +kernel) m

end Rule30.Rotor.Front.Pair.Compass.Queue.Filter
