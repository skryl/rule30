import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestStream

/-!
A 36-cell western carrier. It advances twelve rays every tick,
returning after three. Its inverse synchronizes from every pair.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Three
open Carrier (ray)
open Commands (Op)
set_option maxRecDepth 6800
set_option maxHeartbeats 2800000

def wall (j : Int) := (0xd1b2b8b53:Nat).testBit (j%36).toNat

theorem period (i j : Int) (l : i%36=j%36) : wall i=wall j := by
  rw [wall,wall,l]

theorem shiftWall (j : Int) : localRule (wall (j-2)) (wall (j-1)) (wall j)=wall (j+12) := by
  have a : ∀i:Fin 36,
      localRule (wall (↑i.val-2)) (wall (↑i.val-1)) (wall i.val)=wall (↑i.val+12) := by
    decide +kernel
  let i : Fin 36 := ⟨(j%36).toNat,by omega⟩
  have f : (↑i.val:Int)=j%36 := by unfold i;simp;omega
  rw [period _ (↑i.val-2) (by omega),period (j-1) (↑i.val-1) (by omega),
    period j i.val (by omega),period (j+12) (↑i.val+12) (by omega),a]

theorem move (t : Nat) (j : Int) : ray wall t j=wall (j+12*↑t) := by
  induction t generalizing j with
  | zero => simp [ray,Rule30.run]
  | succ t ih =>
    rw [Carrier.advance,ih,ih,ih,show j-2+12*↑t=j+12*↑t-2 by omega,
      show j-1+12*↑t=j+12*↑t-1 by omega,shiftWall,show j+12*↑t+12=j+12*↑(t+1:Nat) by omega]

theorem fixed {t : Nat} (l : 3∣t) : ray wall t=wall := by
  funext i
  rw [move,period _ i (by omega)]

def edge (t k : Nat) := ray wall t (-↑k)

theorem sync (t : Nat) (u v : Op) (m : Nat) (hm : 36≤m) :
    Commands.back (edge t) u m=Commands.back (edge t) v m := by
  have p : ∀s:Fin 3,∀a b,Commands.back (edge s.val) (a,b) 36=
      Commands.back (edge s.val) (false,false) 36 := by decide +kernel
  have z : edge t=edge (t%3) := by
    funext k;rw [edge,edge,move,move,period _ (-↑k+12*↑(t%3:Nat)) (by omega)]
  rw [z]
  induction hm with
  | refl =>
    let s : Fin 3 := ⟨t%3,by omega⟩
    exact (p s u.1 u.2).trans (p s v.1 v.2).symm
  | step _ ih => rw [Commands.back,Commands.back,ih]

def Tail (x : Row) (n t : Nat) := ∀k:Nat,36*n≤k → x (-↑k)=edge t k

theorem rewindOne {x : Row} {n t : Nat} (h : Tail (ray x 1) n (t+1)) : Tail x (n+1) t := by
  intro k l
  let b := 36*n
  have bg (i : Nat) : edge (t+1) (b+i)=edge (t+1) i := by
    rw [edge,edge,move,move,period _ (-↑i+12*↑(t+1:Nat)) (by unfold b;omega)]
  have u (i : Nat) : ray x 1 (-↑(b+i))=edge (t+1) i :=
    (h _ (Nat.le_add_right _ _)).trans (bg i)
  have v (i : Nat) : ray (ray wall t) 1 (-↑(b+i))=edge (t+1) i := by
    rw [←Carrier.add]; exact bg i
  have f : b+36≤k := by unfold b;omega
  have r := (Commands.back_at x b _ u (k-b)).trans
    ((sync _ _ _ _ (by omega)).trans (Commands.back_at _ b _ v (k-b)).symm)
  rw [Nat.add_sub_of_le (show b≤k by omega)] at r
  exact congrArg Prod.snd r

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Three
