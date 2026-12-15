import Rule30.WatchHeadCanalOffsetVeto

/-! All flag choices produce exactly the same scanner collision
as the base family. The machine may even be chosen after seeing
the flags. -/
namespace Rule30.SparseTag.Square.Offset
open Rotor.Front.Pair.Compass.Ring.Peak.Color (Count)
open Tide.Duplex.Challenge (batch)
open Pivot (monotone scale)

variable {S : Type} {op : S → Bool → S} {n : Nat}

theorem suffix (xs x : Bits) (l : x.length=294*volume n) :
    put n xs (x++tail n)=x++(frame (some false)++(blocks xs++frame none)) := by
  change put n xs (x++(frame (some false)++(batch (armSize n)++frame none)))=_
  rw [←List.append_assoc,split n xs (lengthBefore n l),List.append_assoc]

theorem same (w : Stable op (side n)) (xs : Bits) (i : Nat) (z : Bool) (l : i≤n) :
    Same op (put n xs (defect n i z)) (put n xs (intact n)) := by
  rw [defect,intact,suffix xs _ (loweredLength n i z l),suffix xs _ (raisedLength n)]
  have a : grid n (side n)=grid n i++(full n++grid n (n-i)) := by
    unfold grid
    rw [←show copies (full n) (n-i+1)=full n++copies (full n) (n-i) from rfl,←join,
      show i+(n-i+1)=side n by unfold side;omega]
  apply Same.cat _ (Same.still _)
  refine Same.via ?_ (w.endOfGrid z)
  rw [a,List.append_assoc,List.append_assoc,lowered]
  exact (Same.still _).cat ((w.restore z).cat (Same.still _))

theorem uniform (B r M : Nat) (xs : Bits) (s : Count S) (step : S → Bool → S) (l : s.size≤M) :
    let k := scale B r M
    ∀i≤k,∀z,Same step (put k xs (defect k i z)) (put k xs (intact k)) := by
  let k := multiple M*2^r*(8*B+M+1)
  let n := scale B r M
  have a : 8*B+M+1≤k := Nat.le_mul_of_pos_left _ (Nat.mul_pos (Square.positive _) (Nat.two_pow_pos _))
  have c : side n=k := Nat.sub_add_cancel (by omega)
  have w : Stable step (side n) := by
    rw [c]
    exact stabilize s step k (by omega) (Nat.dvd_trans (monotone l)
      (Nat.dvd_trans (Nat.dvd_mul_right _ (2^r)) (Nat.dvd_mul_right _ _)))
  exact fun i h z => same w xs i z h

end Rule30.SparseTag.Square.Offset
