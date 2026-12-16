import Rule30.CouplerCopyChain
import Rule30.CopperPath
import Rule30.CopperDartGate

/-! The complete packet theorem for a two-input sender. Earlier
frames from a possible packet trajectory differ on a fixed gate bit. -/
namespace Rule30.Coupler.Copy
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Copper
variable {x : Row} {d e : Int} {u t g : Nat} {a b : Bool}

theorem distinctGate (h : Dart.Ready x d g a b) (p : 0<g)
    (y : Row) (r : Pulse y (d+41)) : run y (129-Dart.latency g)≠x := by
  intro eq
  subst x
  by_cases z : g=1
  · subst g
    have w := Copper.atStage (T:=42) r.1.west r.ready (Or.inr crossed) (by rw [width];decide)
    rw [show d+41-41=d by omega] at w
    let s := Copper.stage start crossing 42
    have c : s.bits<2^s.fixed ∧ 5<s.fixed ∧
        ∀ a b : Bool,s.bits.testBit 5≠(Adjacent.key a b).testBit 5 := by decide +kernel
    exact c.2.2 a b ((Copper.forcedBit w c.1 c.2.1).trans
      ((Dart.adjacent h).2 5 (by decide)).symm)
  have w := Copper.atStage (T:=55) r.1.west r.ready (Or.inr crossed) (by rw [width];decide)
  rw [show d+41-41=d by omega] at w
  rw [Dart.latency,if_neg z] at h
  let s := Copper.stage start crossing 55
  have c : s.bits<2^s.fixed ∧ 2<s.fixed ∧
      ∀ a b e : Bool,s.bits.testBit 2≠(Nand.key e a b).testBit 2 := by decide +kernel
  exact c.2.2 a b _ ((Copper.forcedBit w c.1 c.2.1).trans
    ((Dart.longer h p z).2 2 (by decide)).symm)

theorem dart (h : Dart.Ready (run x u) d g a b) (p : 0<g) :
    Pulse (run x t) e ↔ Duo.active a b ∧
      ∃ m : Nat,t=u+Dart.latency g+129*m ∧ e=d-41*↑m := by
  by_cases v : Duo.active a b
  · have z := (Dart.send h p v).2
    rw [←run_add] at z
    rw [and_iff_right v]
    exact fresh z (by unfold Dart.latency;split <;> decide) (distinctGate h p)
  obtain ⟨rfl,rfl⟩ := Duo.negative v
  exact iff_of_false (quietHalf (Dart.station h p) (Dart.locked h p)) (fun z => v z.1)

end Rule30.Coupler.Copy
