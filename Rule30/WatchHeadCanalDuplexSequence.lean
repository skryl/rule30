import Rule30.WatchHeadCanalDuplexResult

/-! Every promised positive uses a genuine generated mark and
at least two strictly later physical checks. Any of the three
interventions suffices for permanent silence and exact rhythm. -/
namespace Rule30.SparseTag.Tide.Duplex
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry renaming flip → flipCell
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Rotor.Front.Pair.Compass.Queue.Flare.Column.Heartbeat (breaks)
open Cable.Dual.Guard (Silent)
set_option maxRecDepth 4500

variable (B : Nat) (xs : Bits) (n : Nat) (a : size xs.length n≤B)
include a

theorem twoLater :
    let t := time xs n
    let q := clock B xs n true
    let x := q.x
    breaks x (missTime B) ∧
    Silent (Fork.cut q (address xs.length n+1) t) t ∧
    ∀j : Bool,
      Silent (flipCell (run x (t+9)) (operand B xs n 1 j)) (t+9) ∧
      Silent (flipCell (run x (t+18)) (operand B xs n 2 j)) (t+18) := by
  have l := plenty B xs n a
  have e : 2<count B xs n := by unfold size Ratio.size at a;omega
  exact ⟨(veto B xs n a).2.2.2.2.1,(intervention B xs n true a).2.2 rfl,
    fun j => ⟨essential B xs n true a 1 (by omega) j,essential B xs n true a 2 e j⟩⟩

end Rule30.SparseTag.Tide.Duplex
