import Rule30.PentaTollSwiftWakePulseFirst

/-!
One fixed alarm along the same date-only path for all inputs.
The existence of a report is A OR B. Its first date records
which of two launch columns was enabled. Both positive branches
contain arbitrarily long controlled pulse sequences. The
three-bit arithmetic runs support this detector as well.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Pulse
open ZeroReturn.GrowingGate Carrier
set_option Elab.async false
set_option maxHeartbeats 1800000

theorem earlyReport (n : Nat) :
    First (patch false true) (8*n) (2^(8*n+8)+1) ∧ Works (patch false true) (8*n) := by
  have h := original false true
  have g : Launch (patch false true) 8 10 :=
    ⟨patchWest false true,by decide,by decide,h.1,h.2.trans (by decide)⟩
  exact ⟨first g (by omega) (by decide) (by decide),launch g basic.2 _⟩

theorem lateReport (n : Nat) (b : Bool) :
    First (patch true b) (8*n) (2^(8*n+16)+1) ∧ Works (patch true b) (8*n) := by
  have a : Input (patch true b) true b := fun _ _ => rfl
  have g : Launch (patch true b) 16 20 := ⟨patchWest true b,by decide,by decide,bypass a⟩
  exact ⟨first g (by omega) (by decide) (by decide),launch g basic.1 _⟩

theorem inactive (n t : Nat) : ¬visible (patch false false) (8*n) t :=
  source false false _ t

theorem sameOrbit {x : Row} {b c : Bool} (a : Third.Initial x b c) (n : Nat) :
    let y := run (Third.board x n)
    let s := Third.value b c (Third.mode (Third.beginAt x b c))
    (∀ m,Third.Turn (Third.raw n x) (Third.time m)) ∧
    Third.First y (Third.hit n s) ∧ Works x (Third.offset n) ∧
    ∀ bound,∃ t,bound≤t ∧ beat (y t) t := by
  have g := counter a (Third.offset n)
  exact ⟨fun m => (a.count n m).1,a.alarm _,g,fun t => (g.1 t).1⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Pulse
