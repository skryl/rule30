import Rule30.TrackSpoolSpindleAxleDialMeterCycle

/-!
At every visit the same 30 rays are used. The residual count is a
pulse still approaching the original seam, with no external update.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Cycle
open Ruler (frame)
open Packet (Has trit)
open Zero (Pending bit)
set_option maxHeartbeats 1400000
set_option maxRecDepth 6700

def Visit (x : Row) (j : Int) (b e : Bool) (p : Pair) (n : Nat) :=
  Has x (j-54) 30 (seed e p) ∧ Pending x j (192*n) b
def Show (x : Row) (j : Int) (e : Bool) (p : Pair) (b : Bool) :=
  Has x (j-54) 18 (gate e p b)
def state (e : Bool) (p : Pair) : Nat → Pair
  | 0 => p
  | i+1 => transition e (state e p i)

variable {x : Row} {j : Int} {b e : Bool} {p : Pair} {n k : Nat}

theorem padded {a : Nat} (h : Has x (j-54) 30 a) (f : Border x j) :
    Has x (j-54) 54 (pad a) :=
  h.append (by rw [show j-54+↑(30:Nat)=j-24 by omega];exact f)

theorem Visit.advance (h : Visit x j b e p n) (l : k≤16*n) :
    Has (frame x (12*k)) (j-54) 54 (pad (pass (seed e p) k)) := by
  apply padded _ (h.2.1 k (by omega))
  induction k with
  | zero => rw [Nat.mul_zero,Ruler.origin,pass]; exact h.1
  | succ k ih =>
    have a := padded (ih (by omega)) (h.2.1 k (by omega))
    have u := Dial.advance (b:=30) a 12 (by decide)
    rw [Nat.mul_succ,Ruler.add,pass]
    intro i r
    rw [Nat.testBit_mod_two_pow]
    simp only [r,decide_true,Bool.true_and]
    exact u i r

theorem Visit.again (h : Visit x j b e p (n+1)) :
    Visit (frame x 192) j b e (transition e p) n := by
  have a := h.advance (k:=16) (by omega)
  rw [returned e p] at a
  have u := h.2
  rw [show 192*(n+1)=192+192*n by omega] at u
  refine ⟨?_,u.wait (by decide)⟩
  exact (Has.split (n:=30) (m:=24) a).1

theorem Visit.expose (h : Visit x j b e p n) :
    Show (frame x 29) j e p (bit n b) := by
  cases n with
  | zero =>
    have u := h.2.2
    rw [Nat.mul_zero,Ruler.origin] at u
    have v := h.advance (k:=0) (by omega)
    rw [Nat.mul_zero,Ruler.origin,pass] at v
    have g : Has x (j-54) 70 (early e p b) :=
      v.append (by rw [show j-54+↑(54:Nat)=j by omega];exact u)
    obtain ⟨l,a⟩ := first e p b
    have z := Dial.advance (b:=18) (clip g 9 (by omega)) 2 (by omega)
    rw [←Ruler.add,show 3*9+2=29 by rfl] at z
    exact z.replace (Nat.le_refl _) a
  | succ n =>
    have a := Dial.advance (b:=18) (h.advance (k:=2) (by omega)) 5 (by decide)
    rw [←Ruler.add,show 12*2+5=29 by rfl] at a
    exact a.replace (Nat.le_refl _) (idle e p)

theorem Visit.epochs (h : Visit x j b e p n) (l : k≤n) :
    Visit (frame x (192*k)) j b e (state e p k) (n-k) := by
  induction k with
  | zero => rw [Nat.mul_zero,Ruler.origin,state,Nat.sub_zero];exact h
  | succ k ih =>
    have a := ih (by omega)
    rw [show n-k=n-(k+1)+1 by omega] at a
    rw [Nat.mul_succ,Ruler.add,state]
    exact a.again

theorem Visit.result (h : Visit x j b e p n) (l : k≤n) :
    Show (frame x (192*k+29)) j e (state e p k) (bit (n-k) b) := by
  rw [Ruler.add]
  exact (h.epochs l).expose

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Cycle
