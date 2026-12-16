import Rule30.ForwardLoomTandemRhythm

namespace Rule30.ForwardLoom.Tandem
open Seam

theorem pulse {b c : Bool} {w : Word} {i : Nat} (h : verdict b c w=some i) :
    Missing (input b c w) (dateAt i/2) := by
  rw [verdict] at h
  by_cases a : (b && c)=true
  · rw [if_pos a,Option.some.injEq] at h
    rw [Bool.and_eq_true] at a
    rw [a.1,a.2,←h];exact immediate w
  rw [if_neg a] at h
  have g := Bool.eq_false_iff.mpr a
  have e : (trial b c).hit=false := by cases b <;> cases c <;> exact g
  rcases u : Seam.first (b || c) w with _|j
  · rw [u] at h;contradiction
  rw [u] at h
  change some (4+j)=some i at h
  have k : Seam.first (trial b c).phase w=some j := by
    rw [show (trial b c).phase=(b || c) by cases b <;> cases c <;> rfl,u]
  have m := (clock w g).broken (later e k).2.1
  rw [←Option.some.inj h,show dateAt (4+j)/2=320+(10*j+10) by
    rw [dateAt,delay,if_neg (by omega),date,shift];omega]
  exact m

theorem arbitraryDelay (d n : Nat) :
    let w := Rejoin.series d n
    firstGap (input true true w) 526 ∧
    firstGap (input false false w) (660+40*d) ∧
    (∀j,beat (input true false w) j=true) ∧
    (∀j,beat (input false true w) j=true) := by
  have a : verdict false false (Rejoin.series d n)=some (4+2*d) := by
    have e : Seam.first false (Rejoin.series d n)=some (2*d) := Rejoin.named true d n
    rw [verdict,if_neg (by decide),Bool.false_or,e];rfl
  have f : Seam.first true (Rejoin.series d n)=none := Rejoin.named false d n
  have y : verdict true false (Rejoin.series d n)=none := by rw [verdict];simp [f]
  have z : verdict false true (Rejoin.series d n)=none := by rw [verdict];simp [f]
  have t := (hit a).2.1
  rw [show dateAt (4+2*d)=660+40*d by
    rw [dateAt,delay,if_neg (by omega),date,shift];omega] at t
  exact ⟨atContact _,t,intact y,intact z⟩

end Rule30.ForwardLoom.Tandem
