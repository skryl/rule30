import Rule30.WatchHeadCanalSquareCode

/-! Every missing-terminator variant still has no nonempty
parsed tape at the shared date. An earlier U deletion, if any,
supplies the lowest changed digit. -/
namespace Rule30.SparseTag.Square.Pivot
open Rotor.Front.Pair.Compass.Queue (launch aligned)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
set_option maxRecDepth 4500

variable (n i : Nat)

theorem markedGap (l : i<n) :
    Strike.Bad (level n i+3) (launch 0 (missing n i)+age n) := by
  have e := earlierBound n i (Nat.le_of_lt l)
  have d : 2^(level n i+3+6)∣jump n :=
    Nat.pow_dvd_pow 2 (by unfold level bit;omega)
  have u := endGap n i
  rw [closedEq,if_pos l] at u
  have g := lowerRank n i false (Nat.le_of_lt l)
  rw [u,show Octet.factor false=8 from rfl,Nat.mul_comm 8,
    show 8=2^3 from rfl,←Nat.pow_add,Nat.add_right_comm _ (jump n),
    Nat.add_right_comm _ (jump n)] at g
  have v := (Nat.dvd_add_iff_left d).mpr g
  exact Strike.bad v (.inr (by rw [Strike.Gap]))

theorem plainGap (l : n≤i) :
    Strike.Bad (bit n) (launch 0 (missing n i)+age n) := by
  have d : 2^(bit n+6)∣rank n :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (enough n)) (aligned _ _)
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

end Rule30.SparseTag.Square.Pivot
