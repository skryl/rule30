import Rule30.CouplerRankReference

/-! Two honest Fast clocks with identical material above the same
head disagree about a gap of three. Both have an even period and
the same fixed background. -/
namespace Rule30.Coupler.Rank
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Binary (parse age body bits capacity)
open Pulse (Word)
open Copper
open Fuse (sender count epoch payload travel setup start)
open Flag (span)
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

open Queue.Fast (Clock Top)
open Queue.Tower.Sentry.Canal (lay upper lower)
open Watched.Control.Motion.Vault (Ray.walk)

private def data (v : Bool) := if v then 0x80200 else 0x80000
private def row (v : Bool) := lay (-1) 0 (data v)

private theorem bitsAt (v : Bool) : Top (row v) 0 (data v) := upper (-1) 0 _

private def exampleClock (v : Bool) : Clock where
  x := row v
  d := 19
  P := 16
  E := 0
  B j := Copper.locate (row v) 19 (-1) (16*2^j)
  H := (bitsAt v).returns (k:=19) (by cases v <;> decide +kernel)
  L j := Copper.found (lower (-1) 0 (data v)) (by decide) (by
    rw [show (16:Nat)=2^4 by decide,←Nat.pow_add]
    exact QueueVeto.Generated.nonzero _)

private theorem measured (v : Bool) (j k : Nat)
    (h : Ray.walk (data v >>> k) (16*2^j)=(data v >>> k) ^^^ 1) :
    (exampleClock v).tap j=↑k := by
  rw [←Int.zero_add (↑k)]
  exact ((exampleClock v).change j).unique (((bitsAt v).higher k).changed h)

theorem sharp :
    ∃ c d : Clock, c.P=16 ∧ d.P=16 ∧
      (∀i>10, c.x i=d.x i) ∧ c.tap 1=10 ∧ d.tap 1=10 ∧ c.tap 2=4 ∧ d.tap 2=7 := by
  refine ⟨exampleClock false,exampleClock true,rfl,rfl,?_,measured false 1 10 (by decide +kernel),
    measured true 1 10 (by decide +kernel),measured false 2 4 (by decide +kernel),
    measured true 2 7 (by decide +kernel)⟩
  intro i h
  obtain ⟨j,rfl⟩ : ∃j : Nat,i=0+↑(11:Nat)+↑j := ⟨(i-11).toNat,by omega⟩
  exact (((bitsAt false).higher 11) j).trans (((bitsAt true).higher 11) j).symm

end Rule30.Coupler.Rank
