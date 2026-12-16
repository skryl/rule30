import Rule30.ForwardLoomTandemCells

/-! Exact finite certificates for the four initial admissions,
the first-contact tests and the second-contact tests. -/
namespace Rule30.ForwardLoom.Tandem
open Seam Watched Watched.Control
open Rejoin (fits)

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

theorem incoming (b c : Bool) :
    stock b c%2^15=10922 ∧ fits front (stock b c)=true ∧
      fits [(false,true)] (gate b c)=true ∧
      (offer b c)%16=1+2*b.toNat := by
  cases b <;> cases c <;> decide +kernel

theorem parked (s : Trial) :
    older s%16=1+2*s.older.toNat ∧ written s%8=(if s.older then 4 else 2) ∧
    fits gap (written s)=true ∧ away s%2048=(if s.older || s.early then 610 else 1634) := by
  cases s <;> decide +kernel

theorem backAgain (s : Trial) :
    fits back (away s)=true ∧ join s%4=(!s.older).toNat+2*(!s.rightIn).toNat ∧
    inputs s%4=(!s.b).toNat+2*(!s.c).toNat ∧ (answer s).testBit 0=s.hit := by
  cases s <;> decide +kernel

theorem complete (s : Trial) (a : s.hit=false) :
    fits tail (answer s)=true ∧ Holds (state s) (!s.phase) := by
  cases s <;> first | contradiction | unfold Holds inside;decide +kernel

end Rule30.ForwardLoom.Tandem
