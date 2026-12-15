import Rule30.WatchHeadCanalPivotCode

/-! Every missing-terminator variant still has no nonempty
parsed tape at the shared date. An earlier U deletion, if any,
supplies the lowest changed digit. -/
namespace Rule30.SparseTag.Octet.Pivot
open Rotor.Front.Pair.Compass.Queue (launch aligned)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
set_option maxRecDepth 4500

variable (n i : Nat)

theorem markedGap (l : i<n) :
    Strike.Bad (level i+3) (launch 0 (missing n i)+age n) := by
  have d : 2^(level i+3+6)∣jump n :=
    Nat.pow_dvd_pow 2 (by unfold level bit;omega)
  have u := endGap n i
  rw [closedEq,if_pos l] at u
  have z : rank n=launch 0 (missing n i)+age n+2^(level i+3)+jump n := by
    have h := corrected n i false (Nat.le_of_lt l)
    rw [u,show factor false=8 from rfl,stepSize] at h
    rw [Nat.pow_add 2 (level i) 3,show 2^3=8 from rfl]
    omega
  apply Strike.bad (alignedRank n i (Nat.le_of_lt l))
  right
  rw [Strike.Gap,z,←Nat.add_mod_mod _ (jump n),Nat.mod_eq_zero_of_dvd d,Nat.add_zero]

theorem plainGap (l : n≤i) :
    Strike.Bad (bit n) (launch 0 (missing n i)+age n) := by
  have d : 2^(bit n+6)∣rank n :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (by unfold bit address index size;omega :
      bit n+6≤address n)) (aligned _ _)
  have u := endGap n i
  rw [closedEq,if_neg (by omega)] at u
  have e := arrival n
  rw [u,jump,Nat.add_right_comm] at e
  exact Strike.bad d (.inr (by rw [Strike.Gap,e]))

theorem noOpen (j : Nat) (b : Bool) (v : Bits) :
    let q := clock n (missing n i)
    q.parse (q.row (age n)) j (b::v)=false := by
  by_cases h : i<n
  · exact Strike.Bad.excludes (c:=clock n _) (n:=age n) (markedGap n i h) j b v
  exact Strike.Bad.excludes (c:=clock n _) (n:=age n) (plainGap n i (by omega)) j b v

end Rule30.SparseTag.Octet.Pivot
