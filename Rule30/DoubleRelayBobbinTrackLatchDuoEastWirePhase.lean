import Rule30.DoubleRelayBobbinTrackLatchDuoEastWireOrder

/-! A dense choice of receiver phases, including a larger common
retry stride for packets destined for different distances. No tap
distances enter the selection. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.East.Blank
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable (P v : Word)

def padded (i d q n : Nat) := 2^(q-width P v i d)*n
def phaseAt (i d n : Nat) : Int :=
  (38+post P v i d n+39*↑(launch P v i d n+d))%143
def aim (i d q N : Nat) (x : Int) :=
  solve (exponent P v i+q) (-25*(x-phaseAt P v i d (padded P v i d q N)))

variable {P v} {i d q : Nat}
theorem padded_index (a : width P v i d≤q) (n : Nat) :
    index P v i d (padded P v i d q n) =
      wait (width P v i d) (amount P v i)+2^q*n := by
  rw [index,retry,padded,←Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le a]

theorem padded_bound (a : width P v i d≤q) (n : Nat) :
    2^q*n ≤ index P v i d (padded P v i d q n) ∧
      index P v i d (padded P v i d q n)<2^q*(n+1) := by
  rw [padded_index a,Nat.mul_succ]
  have u := Nat.lt_of_lt_of_le (bound (width P v i d) (amount P v i))
    (Nat.pow_le_pow_right (by decide : 0<2) a)
  omega

theorem rise (t : Tuned P) (a : width P v i d≤q) (N s : Nat) :
    launch P v i d (padded P v i d q (N+s))=
    launch P v i d (padded P v i d q N)+28*2^(exponent P v i+q)*s := by
  rw [spend,spend,padded_index a,padded_index a,Nat.mul_add (2^q) N,
    ←Nat.add_assoc _ (2^q*N),Nat.mul_add (stepSize P v i),
    Nat.mul_add 28,Nat.add_assoc,Nat.pow_add,←power v t]
  ac_rfl

theorem phases (t : Tuned P) (a : width P v i d≤q) (N : Nat) (x : Int)
    (s : Slot) : phaseAt P v i d (padded P v i d q (N+s.val))=x%143 ↔
      s=aim P v i d q N x := by
  rw [aim,←solves,phaseAt,phaseAt,post,post,anchor,anchor,rise t a]
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow,
    show ((28:Nat):Int)=28 from rfl,show ((2:Nat):Int)=2 from rfl]
  omega

theorem selected (t : Tuned P) (a : width P v i d≤q) (N : Nat) (x : Int) :
    phaseAt P v i d (padded P v i d q (N+(aim P v i d q N x).val))=x%143 :=
  (phases t a _ _ _).mpr rfl

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.East.Blank
