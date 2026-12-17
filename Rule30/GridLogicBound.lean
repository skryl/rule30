import Rule30.GridLogicLiteral

/-! The unmasked literal XOR also has a direct physical link
on at least half of each program's sixteen possible inputs. -/
namespace Rule30.Grid.Logic
open Wire (Digits)
open Plan.Packed (ones)

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 20000000

theorem direct_check : threshold (low literalCode) 16 8=ones lanes := by
  decide +kernel

/-- Flipping only site 1 at tick 48 changes the bit at tick 49 on
each input counted here. See switch for the two-tick alternative. -/
theorem direct (k : Key) (w : Digits) :
    8≤count (fun i => !run (lit k (inputAt i) w) 48 2) 16 :=
  active_count direct_check k w

end Rule30.Grid.Logic
