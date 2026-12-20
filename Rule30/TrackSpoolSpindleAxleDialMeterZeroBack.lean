import Rule30.TrackSpoolSpindleAxleDialMeterZero
import Rule30.HiddenTileRestartInverse

/-!
Place an arbitrary continuation under the receiver by inverting a
finite number of ticks. The two boundary traces used in the inverse
depend only on the standard seam, the receiver mask and nominal time.
They never use either payload, counter or any positive arrival date.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Zero
open Ruler (frame)
open Packet (Has evolve)
open HiddenTile.Restart (under realized Past)
set_option maxHeartbeats 1200000
set_option maxRecDepth 6300

def rewind (c : Nat → Nat) (j : Int) (t : Nat) (y : Row) :=
  under c (j+↑t) t (fun i=>y (i-↑t))
def idle (t : Nat) := evolve (Weighted.seam 0) (t%12)
def post (t : Nat) := evolve base t
def target (y : Row) (j : Int) : Row := fun i =>
  if i<j-50 then rewind post (j-50) 24 y i else cap.testBit (i-(j-50)).toNat
def prepare (y : Row) (j : Int) (T : Nat) :=
  rewind idle (j-24) T (target y j)
def board (x y : Row) (j : Int) (T : Nat) : Row := fun i =>
  if i<j-24 then prepare y j T i else x i

variable {x y : Row} {j : Int} {T t : Nat} {c : Nat → Nat}

theorem restored (h : Below x (rewind c j T y) j)
    (g : ∀r,r<T → Has (frame x r) j 2 (c r)) :
    Below (frame x T) y j := by
  have a := realized (x:=x) (y:=fun i=>y (i-↑T)) (t:=0) (j:=j+↑T) (d:=T) (c:=c)
    (by rw [Int.add_sub_cancel];exact h)
    (by
      rw [Int.add_sub_cancel,Int.natCast_zero,Int.sub_zero]
      intro r l i e
      rw [Nat.zero_add]
      exact (g r l i e).symm)
  rw [Nat.zero_add] at a
  intro i l
  rw [frame,a _ (by omega)]
  simp

theorem frozen (f : ∀k,12*k<T → Border (frame x (12*k)) j)
    (h : Below x (prepare y j T) (j-24)) :
    Below (frame x T) (target y j) (j-24) := by
  apply restored h
  intro r l
  have p := Dial.advance (b:=2) (f (r/12) (by omega)) (r%12) (by omega)
  rwa [←Ruler.add,show 12*(r/12)+r%12=r by omega] at p

theorem release (h : Below x (target y j) (j-24)) (s : Border x j) :
    Has x (j-50) 50 base ∧ Below (frame x 24) y (j-50) := by
  have a : Has x (j-50) 26 cap := by
    intro i l
    rw [h _ (by omega),target,if_neg (by omega),show (j-50+↑i-(j-50)).toNat=i by omega]
  have u := attach a s
  refine ⟨u,restored (c:=post) ?_ ?_⟩
  · intro i l
    rw [h _ (by omega),target,if_pos l]
  intro r l
  exact Dial.advance u r (by omega)

theorem east (x y : Row) (j : Int) (T t : Nat) :
    ∀i,j-24≤i → frame (board x y j T) t i=frame x t i :=
  Ruler.same (fun _ l=>if_neg (by omega)) t

theorem background {k : Int} (p : Past y k) (e : k≤j) (d : 2∣T) (c : Nat→Nat) :
    Past (rewind c j T y) (k-3*↑T) := by
  have z : Past (fun i=>y (i-↑T)) (k+↑T) := by
    intro i l
    dsimp
    rw [p _ (by omega),show (i-↑T)%2=i%2 by omega]
  have u := z.underneath (j:=j+↑T) (by omega) c T
  rwa [show k+↑T-4*↑T=k-3*↑T by omega] at u

theorem exterior {k : Int} (p : Past y k) (e : k≤j-50) (d : 2∣T) (x : Row) :
    Past (board x y j T) (k-72-3*↑T) := by
  have r := background p e (T:=24) (by decide) post
  have a : Past (target y j) (k-72) := by
    intro i l
    rw [target,if_pos (by omega)]
    exact r i (by omega)
  intro i l
  rw [board,if_pos (by omega)]
  exact background a (j:=j-24) (by omega) d idle i l

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Zero
