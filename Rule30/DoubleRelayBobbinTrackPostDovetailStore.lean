import Rule30.DoubleRelayBobbinTrackPostDovetailSend

/-! Every dispatch preserves the preceding tape and a long blank interval west of the previous fresh pulse, simultaneously for every eastern continuation. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Dovetail
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open Resume (Record)
open ForwardLoom.Spur (heads)
set_option Elab.async false

namespace Tile
variable {α : Type} (t : Tile) (s : Service α) (a : α) (n : Nat)
local notation "C" => t.clock s a
local notation "D" => t.order s a n
local notation "J" => t.issue s a n

def limit := t.edge-2*↑t.stop

theorem deep : (C).tap (3*(D).rank+1)≤t.limit := by
  have h := t.boundary s a n
  have v := Resume.depth C (3*(D).rank+1)
  have b : (C).d=38 := rfl
  unfold limit edge
  omega

theorem preserve (j : Int) (l : (C).tap (3*(D).rank+1)≤j) :
    t.output s a n j=t.cord (s.east a) j := by
  rw [output,Mask.row,t.cut,if_neg (by omega)]
  rfl

theorem image (j : Int) (l : (D).west≤j) :
    t.output s a n j=(J).cord (s.east a) j := by
  by_cases r : 38≤j
  · have m := t.room s a n
    have g := t.deep s a n
    rw [t.preserve s a n _ (by unfold limit edge at g;omega),
        header _ _ _ r,header _ _ _ r]
  have g : (J).edge<j := by
    change -885-(↑(D).stop:Int)<j
    unfold Record.west at l;omega
  rw [inside _ _ _ g (by omega)]
  rfl

theorem keep (east : Row) (j : Int) (l : (C).tap (3*(D).rank+1)≤j) :
    t.cord east j=(J).cord east j := by
  by_cases r : 38≤j
  · rw [header _ _ _ r,header _ _ _ r]
  have q := t.room s a n
  exact (t.west (y:=s.east a) (by omega)).trans
    ((t.preserve s a n j l).symm.trans ((t.image s a n j
      (Int.le_trans q.1 l)).trans ((J).west (by omega))))

theorem store (east : Row) (j : Int) (l : t.limit≤j) :
    t.cord east j=(J).cord east j :=
  t.keep s a n east j (Int.le_trans (t.deep s a n) l)

theorem length :
    2*t.stop+1≤(J).stop ∧ (J).edge<t.limit := by
  have q := t.deep s a n
  have v := (t.room s a n).1
  change 2*t.stop+1≤(D).stop ∧ -885-(↑(D).stop:Int)<t.limit
  unfold Record.west at v
  unfold limit edge at *
  omega

end Tile

end Rule30.DoubleRelay.Bobbin.Track.Post.Dovetail
