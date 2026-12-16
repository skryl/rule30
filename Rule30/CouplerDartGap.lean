import Rule30.CouplerRankNear
import Rule30.CopperDartRank

/-! The spacing bound of two is sharp even on the zero lanes used
for the two-rank gate. Here both inputs share the eastern ray. -/
namespace Rule30.Coupler.FixedPair
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age parse Move)
open Queue.Tower.Sentry.Canal
open Copper
open Copper.Dart (Ray distance lane)
open Duo (active negative)
open Ruler (frame)
open Repetition

variable (c : Ray)

theorem commonNear (a b : Bool) (t : c.period%2=0) (h : distance c a≤2) :
    distance c a=distance c b := by
  have f : ∀i>0, lane c b i=lane c a i := by
    intro i e
    rw [lane,lane,if_pos e,if_pos e]
  have z := Rank.nearby (Dart.firstRay c a) (Dart.nextRay c a).2.2 (by omega) t f
  have := z.unique (Dart.nextRay c b).2.2
  omega

private def isolated : Ray where
  x := lay (-11) 0 0x81800
  period := 32
  flip := by
    have h : Top (lay (-11) 0 0x81800) (-10) 0x81800 :=
      Queue.Tower.Sentry.Canal.upper (-11) 0 _
    exact (h.higher 10).changed (by decide +kernel)

private theorem test (a : Bool) :
    Top (lane isolated a) (-10) (if a then 0x81c00 else 0x81800) := by
  intro i
  have v : Top isolated.x (-10) 0x81800 := Queue.Tower.Sentry.Canal.upper (-11) 0 _
  by_cases p : 10<i
  · rw [lane,if_pos (by omega),v]
    obtain ⟨j,rfl⟩ : ∃j,i=11+j := ⟨i-11,by omega⟩
    rw [←Nat.testBit_shiftRight,←Nat.testBit_shiftRight]
    cases a <;> rfl
  rw [lane,if_neg (by omega)]
  have e : ∀b : Bool, ∀k : Fin 11,
      (if (-10:Int)+↑k.val=0 then b else false)=
        (if b then (0x81c00:Nat) else 0x81800).testBit k.val := by decide +kernel
  exact e a ⟨i,by omega⟩

theorem unequal : ∃z : Ray, z.period=32 ∧ distance z false=3 ∧ distance z true=7 := by
  have a : Rightmost (frame (lane isolated false) 64) (lane isolated false) (-3) :=
    ((test false).higher 7).changed (by decide +kernel)
  have b : Rightmost (frame (lane isolated true) 64) (lane isolated true) (-7) :=
    ((test true).higher 3).changed (by decide +kernel)
  have r := a.unique (Dart.nextRay isolated false).2.2
  have l := b.unique (Dart.nextRay isolated true).2.2
  exact ⟨isolated,rfl,by omega,by omega⟩

end Rule30.Coupler.FixedPair
