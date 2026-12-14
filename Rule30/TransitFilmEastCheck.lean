import Rule30.TransitFilmQuiet
import Rule30.TransitFilmEast

/-!
A 17-ray cut at the right edge of each installation. Every phase of
every incoming walk is considered for both spatial and temporal tests.
-/
namespace Rule30.Transit.Film
open Rotor.Front.Pair.Compass
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

namespace Binary
open Queue.Alarm (seed seed_bit)
open Drift.Binary (off)

def east : East := ⟨16,5,0,0,fun i => decide (i<4)⟩

theorem fits : east.Fits seed 39 := by
  constructor
  · intro i hi t
    have a : ∀ j>(3:Int),seed j=false := by
      intro j g
      rw [seed_bit,decide_eq_false (by omega)]
    have f : east.top=5 := rfl
    rw [(Pulse.dark a t).2 _ (by omega)]
    rcases show i=0 ∨ i=1 by omega with rfl|rfl <;> simp [east,East.col]
  · intro i _
    rw [seed_bit]
    change _=decide (i<4)
    have f : east.top=5 := rfl
    rw [Bool.eq_iff_iff,decide_eq_true_iff,decide_eq_true_iff]
    omega
  decide +kernel

private theorem verifiedEast (m : Mark) : (east.stop m 23 5 times).shut 15=true := by
  rcases m with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem high (m : Mark) {r : Nat → Int} (p : Drift.Inside r) (h : -19≤r 0) :
    m.seen r off :=
  East.crossing p (by decide) fits (verifiedEast m) quiet h

end Binary

namespace Hex
open HeadPilot (flat)
open Drift.Hex (off ribbon ribbon_bit)

def east : East := ⟨12,1,ribbon 11 <<< 1,ribbon 11,fun _ => false⟩

theorem fits : east.Fits flat 32 := by
  constructor
  · intro i hi t
    have f : east.top=1 := rfl
    rw [HeadPilot.alternating _ _ (by omega)]
    rcases show i=0 ∨ i=1 by omega with rfl|rfl
    · change decide (((1:Int)-0+t)%2=0)=(ribbon 11 <<< 1).testBit (t%4096)
      rw [Nat.testBit_shiftLeft,ribbon_bit,Bool.eq_iff_iff,Bool.and_eq_true]
      simp only [decide_eq_true_iff]
      omega
    change decide (((1:Int)-1+t)%2=0)=(ribbon 11).testBit (t%4096)
    rw [ribbon_bit,Bool.eq_iff_iff,decide_eq_true_iff,decide_eq_true_iff]
    omega
  · intro i _
    have f : east.top=1 := rfl
    rw [flat,decide_eq_false (by omega)]
    rfl
  decide +kernel

private theorem verifiedEast (m : Mark) : (east.stop m 16 2 times).shut 15=true := by
  rcases m with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem high (m : Mark) {r : Nat → Int} (p : Drift.Inside r) (h : -16≤r 0) :
    m.seen r off :=
  East.crossing p (by decide) fits (verifiedEast m) quiet h

end Hex
end Rule30.Transit.Film
