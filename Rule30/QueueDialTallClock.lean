import Rule30.QueueDialTallFilm
import Rule30.QueueDialRollSound

/-! The thirteen cells immediately west of the original mark
separate all sixteen copies. Their values are computed directly
on the shared physical board. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tall
open Vote (Bits)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk Ray.hop_bit)

def base := Common.pin-13

private theorem high (t i : Nat) (l : 71≤i) :
    (Ray.walk seed t).testBit i=false := by
  induction t generalizing i with
  | zero => exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : seed<2^71)
      (Nat.pow_le_pow_right (by decide) l))
  | succ t ih =>
    rw [Ray.walk,Ray.hop_bit,ih i l,ih _ (by omega),ih _ (by omega)]
    rfl

private theorem restored :
    Ray.walk seed (112*Tri.duration Common.anchor)=Tri.code Common.anchor>>>10 := by
  rw [show 112*Tri.duration Common.anchor=53104464 by decide]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i<71
  · let x : Row := fun j => seed.testBit j.toNat
    have g : Fast.Top x 0 seed := by intro j;simp [x]
    have q := Roll.read g (by decide : seed<2^71) tested.1 53104464 i h
    rw [g.run] at q
    exact q.trans (tested.2.1 ⟨i,h⟩)
  rw [high _ _ (by omega)]
  exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (by decide : Tri.code Common.anchor>>>10<2^71)
    (Nat.pow_le_pow_right (by decide) (by omega)))).symm

theorem top : Fast.Top Common.core.x base seed := by
  have g : Tower.Sentry.Canal.Edge.Finite Common.core.x := by
    rw [Common.basis]
    exact (Tower.Sentry.Canal.Edge.bounded (Tri.header Common.anchor)).run _
  apply Tower.Sentry.Canal.Edge.recoverTop (t:=112*Tri.duration Common.anchor) g
  intro i
  rw [frame,Common.atAnchor,show base+↑i+↑(112*Tri.duration Common.anchor:Nat)=
    Tri.d+1+↑(10:Nat)+↑i by unfold base Common.pin;omega,restored]
  exact ((Tri.installed Common.anchor).higher 10) i

theorem lower (t i : Nat) (l : i<13) :
    frame Common.core.x t (base+↑i)=inspect (t%Common.cycle) i := by
  have q := Roll.read top (by decide : seed<2^71) tested.1 t i (by omega)
  rw [q,inspect,Roll.atTime,Roll.atTime]
  rw [Nat.mod_mod_of_dvd _ (show (Roll.build seed 71 (71-i)).P∣Common.cycle from
    tested.2.2.1 ⟨i,l⟩)]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tall
