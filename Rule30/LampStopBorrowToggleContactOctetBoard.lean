import Rule30.LampStopBorrowToggleContactOctetPairLive
import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatDualPads

/-!
A fixed checkerboard to the west and blanks to the east suffice.
The 175-cell western patch depends on the two initial registers.
The remaining count uses a train of identical 20-cell pads and
one q2 pulse. No instructions are stored in these pads.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Pair
open Ruler (frame)
open Packet (Has)
open Zero (Pending)
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7100

def target (j : Int) (q : Data) (s : Acc) : Row :=
  fun i => (code q s).testBit (i-(j-199)).toNat

def prep (j : Int) (q : Data) (s : Acc) := Drive.target (target j q s) j

def load (x : Row) (j : Int) (q : Data) (s : Acc) : Row := fun i =>
  if i<j-199 then decide (i%2=0)
  else if i<j-24 then prep j q s i else x i

def board (n : Nat) (v : Bool) (q : Data) (s : Acc) :=
  load (Dual.train 56 (1024*n+v.toNat)) 56 q s

def site (k : Nat) : Int := 1+↑(12288*k:Nat)

variable {x : Row} {j : Int} {q : Data} {s : Acc} {n k : Nat} {v : Bool}

theorem prepared (h : Pending x j (0+wait (128*n) v) true) (q : Data) (s : Acc) :
    At (load x j q s) j (128*n) v ∧
    Has (frame (load x j q s) 102) (j-199) 55 (code q s) := by
  let z := Drive.board x (target j q s) j 0
  obtain ⟨u,g⟩ := launched h (by decide) (target j q s)
  rw [Ruler.origin] at u g
  have east : ∀i,j-199≤i → load x j q s i=z i := by
    intro i r
    rw [load,if_neg (by omega)]
    split
    · rename_i f
      exact (g i f).symm
    next f => rw [show z=Drive.board x (target j q s) j 0 from rfl,Drive.board,if_neg f]
  have a : Below (frame z 102) (target j q s) (j-144) := by
    apply Zero.restored (c:=clock)
    · intro i l
      rw [show z=Drive.board x (target j q s) j 0 from rfl,g _ (by omega),Drive.target,if_pos l]
    exact fun i l => u.drive (by unfold poll;omega)
  refine ⟨⟨?_,u.2.east (fun _ _ => east _ (by omega))⟩,?_⟩
  · intro i l
    rw [east _ (by omega)]
    exact u.1 i l
  intro i l
  rw [Ruler.same east _ _ (by omega),a _ (by omega),target,
    show (j-199+↑i-(j-199)).toNat=i by omega]

theorem ready (n : Nat) (v : Bool) (q : Data) (s : Acc) :
    At (board n v q s) 56 (128*n) v ∧
    Has (frame (board n v q s) 102) (-143) 55 (code q s) := by
  rw [board,show 1024*n=8*(128*n) by omega]
  exact prepared (Dual.input 56 (128*n) v) _ _

theorem observed (n : Nat) (v : Bool) (q : Data) (s : Acc) (l : k≤n) :
    Has (Rule30.run (board n v q s) (observation k)) (site k) 7
      (output (Stride.output true (decide (k=n)) v) (go q s k).1 (go q s k).2) := by
  obtain ⟨a,p⟩ := ready n v q s
  intro i f
  have b := seen a p l i f
  rw [frame,show 56-199+(↑i:Int)+↑(144+12288*k:Nat)=site k+↑i by unfold site;omega] at b
  exact b

theorem left (n : Nat) (v : Bool) (q : Data) (s : Acc) (i : Int) (l : i < -143) :
    board n v q s i=decide (i%2=0) := by
  rw [board,load,if_pos (by omega)]

theorem right (n : Nat) (v : Bool) (q : Data) (s : Acc) (i : Int)
    (l : 72+20*↑(1024*n+v.toNat:Nat)≤i) : board n v q s i=false := by
  rw [board,load,if_neg (by omega),if_neg (by omega)]
  exact Dual.empty 56 _ (by unfold Dual.tap;omega)

theorem same (n m : Nat) (v w : Bool) (q : Data) (s : Acc) (i : Int) (l : i<32) :
    board n v q s i=board m w q s i := by
  by_cases a : i < -143
  · rw [left _ _ _ _ _ a,left _ _ _ _ _ a]
  simp only [board,load,if_neg (show ¬i<56-199 by omega),if_pos (show i<56-24 by omega)]

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Pair
