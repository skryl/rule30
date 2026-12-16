import Rule30.DoubleRelayBobbinTrackPostFlashAlarm
import Rule30.FlareInverterChainCommon

/-! A raw appointment and any number of inverters. A single contact
edit reverses the response even with an arbitrarily late start. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Flash
open Rotor.Front.Pair.Compass.Queue.Flare
open Inverter.Chain (plate changed swap)
set_option Elab.async false

theorem armed (x : Row) (t : Nat) (i : Int) (d : Nat) :
    Armed (plate x t i d) (site 0) := by
  rw [←Inverter.Chain.reference]
  exact Inverter.Chain.armed ..

theorem responds (x : Row) (t : Nat) (i : Int) (d u : Nat) :
    begins (plate x t i d) u ↔
      swap (run x t i) d=true ∧ Inverter.Chain.due t d=u := by
  rw [exact (armed ..),Inverter.Chain.heard]

theorem hears (x : Row) (t : Nat) (i : Int) (d cut : Nat) :
    (∃r,cut≤r ∧ alarm (run (plate x t i d) r)=true) ↔ swap (run x t i) d=true := by
  rw [recurring (armed ..),←Column.equivalence (armed ..),Inverter.Chain.detects]

theorem relay (x : Row) (t : Nat) (i : Int) (d : Nat) :
    Pin.Port (run (changed x t i d) d) (Pin.place (t+d)) := by
  have g := Pin.cover (Inverter.Chain.prepare x t i d) (t+d) (i-↑d)
  rw [←plate] at g
  constructor
  · intro j l
    rw [Inverter.Chain.untouched _ _ _ _ _ (by unfold Inverter.Chain.place; omega)]
    exact g.1 _ l
  rw [←g.2]
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases z : j<9
  · rw [Center.word_bit _ _ z,Center.word_bit _ _ z,
        Inverter.Chain.untouched _ _ _ _ _ (by unfold Inverter.Chain.place; omega)]
  have r := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt z)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) r),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) r)]

theorem reverses (x : Row) (t : Nat) (i : Int) (d cut : Nat) :
    (∃r,cut≤r ∧ alarm (run (changed x t i d) (d+r))=true) ↔
      swap (run x t i) d=false := by
  obtain ⟨m,h⟩ := Pin.lower (relay x t i d) (Pin.ready (t+d)) (by unfold Pin.place; omega)
  simp only [run_add (changed x t i d) d,recurring h,←Column.equivalence h,
    Inverter.Chain.flipped,Inverter.Chain.detects,Bool.not_eq_true]

end Rule30.DoubleRelay.Bobbin.Track.Post.Flash
