import Rule30.TrackSpoolSpindleAxleDialMeterFold

/-!
The same two sampling rays work for both phases. The end pin at
j−129 is low on all earlier polls and high on the exact poll, even
with payload zero. The other pin at j−136 selects the normalized trit.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold
open Ruler (frame)
open Packet (Has trit)
open Zero (Pending)
set_option maxHeartbeats 1400000
set_option maxRecDepth 6700

def wait (n : Nat) (b : Bool) := 96*n+12*b.toNat
def poll (n : Nat) := 96*n+102
def Visit (x : Row) (j : Int) (p : Reg) (n : Nat) (b : Bool) :=
  Has x (j-147) 123 (seed p) ∧ Pending x j (wait n b) true
def Show (x : Row) (j : Int) (p : Reg) (w : Nat) :=
  Has x (j-147) 19 (stamp p w)
def state (p : Reg) : Nat → Reg
  | 0 => p
  | i+1 => advance (state p i)

variable {x : Row} {j : Int} {b : Bool} {p : Reg} {n k : Nat}

theorem padded {a : Nat} (h : Has x (j-147) 123 a) (f : Border x j) :
    Has x (j-147) 147 (pad a) :=
  h.append (by rw [show j-147+↑(123:Nat)=j-24 by omega];exact f)

theorem Visit.advance (h : Visit x j p n b) (l : 12*k≤wait n b) :
    Has (frame x (12*k)) (j-147) 147 (pad (pass (seed p) k)) := by
  apply padded _ (h.2.1 k l)
  induction k with
  | zero => rw [Nat.mul_zero,Ruler.origin,pass]; exact h.1
  | succ k ih =>
    have a := padded (ih (by omega)) (h.2.1 k (by omega))
    have u := Dial.advance (b:=123) a 12 (by decide)
    rw [Nat.mul_succ,Ruler.add,pass]
    intro i r
    rw [Nat.testBit_mod_two_pow]
    simp only [r,decide_true,Bool.true_and]
    exact u i r

theorem Visit.again (h : Visit x j p (n+1) b) :
    Visit (frame x 96) j (Fold.advance p) n b := by
  have a := h.advance (k:=8) (by unfold wait;omega)
  rw [returned p] at a
  have u := h.2
  rw [show wait (n+1) b=96+wait n b by unfold wait;omega] at u
  refine ⟨?_,u.wait (by decide)⟩
  exact (Has.split (n:=123) (m:=24) a).1

theorem Visit.arrived (h : Visit x j p 0 b) : Show (frame x 102) j p (word b) := by
  have a := h.advance (k:=b.toNat) (by unfold wait;omega)
  have v := h.2.2
  rw [show wait 0 b=12*b.toNat by unfold wait;omega] at v
  have s : Has (frame x (12*b.toNat)) (j-147) 163 (enter p b) :=
    a.append (by rw [show j-147+↑(147:Nat)=j by omega];exact v)
  obtain ⟨l,u⟩ := first p b
  have z := (clip s (travel b) (by omega)).replace l u
  rw [←Ruler.add,show 12*b.toNat+3*travel b=102 by cases b <;> rfl] at z
  exact z

theorem Visit.idle (h : Visit x j p (n+1) b) : Show (frame x 102) j p Fold.idle := by
  have a := h.advance (k:=8) (by unfold wait;omega)
  rw [returned p] at a
  have g := Dial.advance (b:=19) a 6 (by decide)
  rw [←Ruler.add,show 12*8+6=102 by rfl] at g
  exact g.replace (Nat.le_refl _) (waiting p)

theorem Visit.epochs (h : Visit x j p n b) (l : k≤n) :
    Visit (frame x (96*k)) j (state p k) (n-k) b := by
  induction k with
  | zero => rw [Nat.mul_zero,Ruler.origin,state,Nat.sub_zero];exact h
  | succ k ih =>
    have a := ih (by omega)
    rw [show n-k=n-(k+1)+1 by omega] at a
    rw [Nat.mul_succ,Ruler.add,state]
    exact a.again

theorem Visit.result (h : Visit x j p n b) (l : k≤n) :
    Show (frame x (poll k)) j (state p k) (if k=n then word b else Fold.idle) := by
  rw [poll,Ruler.add]
  have v := h.epochs l
  split
  next u =>
    rw [show n-k=0 by omega] at v
    exact v.arrived
  next u =>
    rw [show n-k=n-k-1+1 by omega] at v
    exact v.idle

theorem Visit.pins (h : Visit x j p n b) (l : k≤n) :
    let y := frame x (poll k)
    y (j-129)=decide (k=n) ∧ y (j-136)=(decide (k=n) && !b) := by
  have c := h.result l
  have u := c 18 (by decide)
  have v := c 11 (by decide)
  rw [show j-147+↑(18:Nat)=j-129 by omega] at u
  rw [show j-147+↑(11:Nat)=j-136 by omega] at v
  have z : ∀p : Reg,∀d b : Bool,
      let w := stamp p (if d then word b else Fold.idle)
      w.testBit 18=d ∧ w.testBit 11=(d && !b) := by decide +kernel
  dsimp only
  rw [←u,←v]
  simpa only [decide_eq_true_eq] using z (state p k) (decide (k=n)) b

theorem Visit.live (h : Visit x j p n b) :
    Has (frame x (poll n)) (j-144) 16 (trit.state (key (!b))) := by
  have a := h.result (Nat.le_refl _)
  rw [if_pos rfl] at a
  have z := (Has.split (n:=3) (m:=16) a).2
  rw [show j-147+↑(3:Nat)=j-144 by omega] at z
  exact z

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold
