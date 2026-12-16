import Rule30.DoubleRelayBobbinTrackPostRailDuo
import Rule30.TransitSync

/-! At every sufficiently late dyadic delay the synchronized strip
near the leftmost cell puts a second high at least 6141 sites past
that edge. This improves the reach bound even at pure dyadic ages. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Rail
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Latch (Emitter)
open Latch.Duo (samples Tuned)
open Latch.Duo.East (gate row)
open Latch.Duo.East.Blank (early launch anchor)
set_option Elab.async false
set_option maxHeartbeats 700000

theorem lit (p : Nat) :
    ∃j,6141≤j ∧ j<6144 ∧ (Transit.Sync.wall p).testBit j=true := by
  have h : ∀i : Fin 16,(Transit.Sync.wall i.val).testBit 6141=true ∨
      (Transit.Sync.wall i.val).testBit 6142=true ∨
      (Transit.Sync.wall i.val).testBit 6143=true := by decide +kernel
  have a := h ⟨p%16,by omega⟩
  dsimp only at a
  rw [Transit.Sync.wall_mod] at a
  rcases a with h|h|h
  · exact ⟨6141,by decide,by decide,h⟩
  · exact ⟨6142,by decide,by decide,h⟩
  exact ⟨6143,by decide,by decide,h⟩

theorem edge (q : Queue.Panel) (r : Nat) (l : 98304≤span q r) :
    q.e.site-q.tap r+6139≤2*↑(span q r) := by
  let t := span q r+1
  obtain ⟨p,h⟩ := Transit.Sync.synchronized (t:=t) q.e.start (by unfold t;omega)
  obtain ⟨j,b,v,g⟩ := lit p
  have f := h j v
  rw [g] at f
  let i := q.e.site-↑t+↑j-↑t
  have a : i≤q.tap r := by
    apply Int.le_of_not_gt
    intro z
    have y := (q.cell 0 r).2 i z
    rw [Nat.zero_add,low (u:=0) q _ (by unfold firstAt clock i t;rw [Nat.mul_zero];omega),
      voltage] at y
    have m : clock q (2^r)=t := rfl
    rw [m,show i+↑t=q.e.site-↑t+↑j by unfold i;omega,f] at y
    contradiction
  unfold i t at a
  omega

theorem sharpen {P v : Word} {i : Nat} {H : Prop} (h : Emitter P v H)
    (t : Tuned P) (d n j : Nat) (hi : samples P v true i=true)
    (p : Clear (run (row P v) (launch P v i d n)) (anchor P v i d n) j) :
    3070≤anchor P v i d n-↑j := by
  obtain ⟨r,m,e,s,_,_⟩ := slot h d n hi
  have budget : 98304≤span (gate P v) r := by
    rw [span,Latch.Duo.East.period t,←Nat.pow_add]
    exact Nat.le_trans (by decide : 98304≤2^17)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have w := edge (gate P v) r budget
  rw [show (gate P v).e.site=0 from rfl] at w
  have f := (s j).mp p
  have z := Latch.Duo.East.Blank.phase P v i
  rw [hi,if_pos rfl] at z
  rw [anchor,Latch.Duo.East.Blank.lag,e,Nat.mul_add,Nat.mul_one]
  omega

end Rule30.DoubleRelay.Bobbin.Track.Post.Rail
