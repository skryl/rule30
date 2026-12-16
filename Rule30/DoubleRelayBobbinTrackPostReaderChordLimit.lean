import Rule30.DoubleRelayBobbinTrackPostReaderChordPlan

/-! Assemble a common western tape while preserving all earlier standard probes, every earlier launch edit and every finite history east of the station. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Reader
open Rotor.Front.Pair.Compass.Queue hiding pause
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Ivy hiding gap
open ForwardLoom.Spur
open Walker (Hands)
set_option Elab.async false
set_option maxHeartbeats 1600000

namespace Chord
open Dovetail (Tile Service)
open Resume (Record)
open Jobs (Job payload service accepts)
namespace Cast
variable (c : Cast)

theorem expansion (n : Nat) :
    2*(c.tile n).stop+1≤(c.tile (n+1)).stop ∧
    (c.tile (n+1)).edge<(c.tile n).limit ∧
    Bell.west (round n) ≤
      ((c.tile n).clock service (c.choose n)).tap (3*command n+1) := by
  have h := expands service (c.choose n) (c.tile n) (c.offset n) (round n) rfl (c.bound n)
  rw [←c.rank n];exact h

theorem preserved (n : Nat) (x : Row) (j : Int) (l : (c.tile n).limit≤j) :
    (c.tile n).cord x j=(c.tile (n+1)).cord x j :=
  keep service (c.choose n) (c.tile n) (c.offset n) (round n) rfl (c.bound n) x j
    (Int.le_trans ((c.tile n).deep service (c.choose n) (c.offset n)) l)

theorem frozen {n m : Nat} (l : n≤m) (x : Row) :
    (c.tile m).limit≤(c.tile n).limit ∧
    ∀j≥(c.tile n).limit,(c.tile n).cord x j=(c.tile m).cord x j := by
  induction m with
  | zero =>
    have e : n=0 := by omega
    subst n
    exact ⟨Int.le_refl _,fun _ _=>rfl⟩
  | succ m ih =>
    by_cases e : n=m+1
    · subst n
      exact ⟨Int.le_refl _,fun _ _=>rfl⟩
    obtain ⟨k,q⟩ := ih (by omega)
    have v := (c.expansion m).2.1
    exact ⟨by unfold Tile.limit at *;omega,fun j g =>
      (q j g).trans (c.preserved m x j (by omega))⟩

def sheet (x : Row) : Row := fun j => (c.tile (-j).toNat).cord x j
def row (a : Job) := c.sheet (service.east a)

theorem fixed (n : Nat) (x : Row) (j : Int) (l : (c.tile n).limit≤j) :
    (c.tile n).cord x j=c.sheet x j := by
  rcases Nat.le_total n (-j).toNat with a|a
  · exact (c.frozen a x).2 _ l
  have e := far (-j).toNat
  rw [←c.size] at e
  exact ((c.frozen a x).2 j (by unfold Tile.limit Tile.edge;omega)).symm

theorem shared (a b : Job) (j : Int) (l : j<38) : c.row a j=c.row b j :=
  (c.tile (-j).toNat).west (x:=service.east a) (y:=service.east b) l

theorem literal (a : Job) (j : Int) (l : 38≤j) :
    c.row a j=Reader.literal Penta.Pulse.source (payload a) (j-38) :=
  (c.tile (-j).toNat).header (service.east a) j l

theorem histories (n : Nat) (a : Job) (t : Nat) (l : t≤horizon n)
    (j : Int) (m : -884≤j) :
    run ((c.tile n).cord (service.east a)) t j=run (c.row a) t j := by
  rw [←c.size] at l
  exact light_cone (fun i q _ => c.fixed n _ i (by unfold Tile.limit Tile.edge;omega))

theorem through (n : Nat) (j : Int) (l : Bell.west (round n)≤j) :
    output service (c.choose n) (c.tile n) (c.offset n) j=c.row (c.choose n) j := by
  have q := image service (c.choose n) (c.tile n) (c.offset n) (round n) j l
  refine q.trans (c.fixed (n+1) _ j ?_)
  unfold Tile.limit Tile.edge
  rw [c.size,endAt]
  unfold Bell.west at l
  omega

theorem delivered (n : Nat) :
    Bell.Report (c.stamp n) (c.row (c.choose n)) (round n) true
      (heads Penta.Pulse.source (payload (c.choose n)) (command n)) := by
  have h := report service (c.choose n) (c.tile n) (c.offset n) rfl (c.bound n)
  rw [←c.rank n]
  exact h.survives (c.through n)

end Cast

end Chord

end Rule30.DoubleRelay.Bobbin.Track.Post.Reader
