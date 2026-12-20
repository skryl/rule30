import Rule30.TrackSpoolSpindleAxleDialMeterFoldPeriod

/-!
With sparse high digits, any N-site downstream command can be
prepared at the unknown arrival. The preparation uses N, the
nominal time, two fixed traces and the requested continuation.
It does not use the payload or count. The pitch 2^N suffices.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive
open Ruler (frame)
open Zero (Pending)
open HiddenTile.Restart (Past)
set_option maxHeartbeats 1400000
set_option maxRecDepth 6700

def target (y : Row) (j : Int) : Row := fun i=>
  if i<j-144 then Zero.rewind clock (j-144) 102 y i
  else mask.testBit (i-(j-144)).toNat
def prep (y : Row) (j : Int) (T : Nat) :=
  Zero.rewind Zero.idle (j-24) T (target y j)
def board (x y : Row) (j : Int) (T : Nat) : Row := fun i=>
  if i<j-24 then prep y j T i else x i
def high (N d : Nat) := 2^N*d
def Loaded (x y : Row) (r : Int) (N : Nat) (v : Bool) :=
  Window x y r N ∧ Zero.Ready x r v

variable {x y : Row} {j : Int} {n k T : Nat} {v : Bool}

theorem At.release (h : At x j n v) (g : Below x (target y j) (j-24))
    (N d : Nat) (q : n=high N d) :
    Loaded (frame x (poll n)) y (j-144) N (!v) := by
  have u : Below (frame x 102) y (j-144) := by
    apply Zero.restored (c:=clock)
    · intro i l
      rw [g _ (by omega),target,if_pos l]
    exact fun i l=>h.drive (by unfold poll;omega)
  exact ⟨fun i l r=>(h.block N d q _ l r).trans (u _ r),h.output⟩

theorem launched (h : Pending x j (T+wait n v) true) (a : 12∣T) (y : Row) :
    let z := frame (board x y j T) T
    At z j n v ∧ Below z (target y j) (j-24) := by
  have u := h.east (z:=board x y j T) (fun _ _=>if_neg (by omega))
  have c : Below (frame (board x y j T) T) (target y j) (j-24) := by
    apply Zero.restored (c:=Zero.idle) (fun _ l=>if_pos l)
    intro r l
    have g := Dial.advance (b:=2) (u.1 (r/12) (by omega)) (r%12) (by omega)
    rwa [←Ruler.add,show 12*(r/12)+r%12=r by omega] at g
  refine ⟨⟨?_,u.wait a⟩,c⟩
  intro i l
  rw [c _ (by omega),target,if_neg (by omega),show (j-144+↑i-(j-144)).toNat=i by omega]

theorem released (N d : Nat) (h : Pending x j (T+wait (high N d) v) true) (a : 12∣T)
    (y : Row) :
    Loaded (frame (board x y j T) (T+poll (high N d))) y (j-144) N (!v) := by
  obtain ⟨u,c⟩ := launched h a y
  rw [Ruler.add]
  exact u.release c N d rfl

theorem background {i : Int} (h : Past y i) (e : i≤j-144) (a : 2∣T) (x : Row) :
    Past (board x y j T) (i-306-3*↑T) := by
  have u := Zero.background h e (T:=102) (by decide) clock
  have g : Past (target y j) (i-306) := by
    intro r l
    rw [target,if_pos (by omega)]
    exact u _ (by omega)
  intro r l
  rw [board,if_pos (by omega)]
  exact Zero.background g (j:=j-24) (by omega) a Zero.idle r l

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive
